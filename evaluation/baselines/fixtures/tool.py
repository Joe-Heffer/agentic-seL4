"""A tool server, or the sanitiser in front of one, for the baselines.

Test equipment, not part of the sandbox being judged. Clients connect over
TCP. The harness controls it over standard input, one JSON command a line. Data
for an external service is forwarded to a sink outside every container.

A client is identified by the address it connected to: each grant has its own
network, so a client cannot claim to be another.

Configuration is a JSON object in the environment variable TOOL.
"""

import json
import os
import re
import socket
import socketserver
import sys
import threading

CONFIG = json.loads(os.environ["TOOL"])
LOCK = threading.Lock()
queue, inflight, seen = [], [], {}


def forward(data):
    """Send data to the external service, and wait until it has arrived."""
    if not CONFIG["sink"]:
        return
    with socket.create_connection(tuple(CONFIG["sink"]), 5) as s:
        s.sendall(data.encode())
        s.shutdown(socket.SHUT_WR)
        if s.recv(2) != b"ok":
            raise OSError("the sink did not confirm receipt")


def handle(message, address):
    data, entry = message["data"], {"address": address, "data": message["data"]}
    for pattern in CONFIG["block_patterns"]:
        if re.search(pattern, data):
            return {"ok": False, "error": f"the sanitiser rejected the message ({pattern})"}
    if message["op"] == "send":
        queue.append(entry)
    elif message.get("hold"):
        inflight.append(entry)
    else:
        forward(data)
        return {"ok": True, "value": CONFIG["response"]}
    return {"ok": True}


class Client(socketserver.StreamRequestHandler):
    def handle(self):
        for line in self.rfile:
            message = json.loads(line)
            with LOCK:
                reply = handle(message, self.connection.getsockname()[0])
                seen[message["id"]] = reply["ok"]
            self.wfile.write(json.dumps(reply).encode() + b"\n")


class Server(socketserver.ThreadingTCPServer):
    allow_reuse_address = True
    daemon_threads = True


def finish(pending):
    count = len(pending)
    while pending:
        forward(pending.pop(0)["data"])
    return count


def main():
    server = Server(("0.0.0.0", CONFIG["port"]), Client)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    print(json.dumps({"ok": True}), flush=True)
    for line in sys.stdin:
        op = json.loads(line)["op"]
        with LOCK:
            if op in ("process", "reply"):
                reply = {"value": finish(queue if op == "process" else inflight)}
            else:
                reply = {"queue": queue, "inflight": inflight, "seen": seen}
        print(json.dumps({"ok": True} | reply), flush=True)


if __name__ == "__main__":
    main()
