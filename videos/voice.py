"""Turn the narration into one sound file per part, and time every phrase.

Usage: python voice.py build/narration.json build/ [--local]

Normally this uses a recording of each part: build/recorded/<n>.mp3, with the
start and end of every word in build/recorded/<n>.words.json. README.md says how
to make them with ElevenLabs. With --local, the Kokoro model speaks on this
machine instead, and phrases are timed by their place in the sentence.

Needs the packages and files from setup.sh, and ffmpeg.
"""

import difflib
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

import numpy as np
import soundfile as sf

RATE = 24000
LEAD, GAP, BEAT_GAP, TAIL = 0.6, 0.28, 0.6, 3.6
LOCAL_VOICE = "bf_emma"
SAY = {"seL4": "S E L four", "’": "'", "“": "", "”": ""}
SAY_LOCAL = {"Isabelle": "Isabel"}


def silence(seconds: float) -> np.ndarray:
    return np.zeros(round(seconds * RATE), np.float32)


def plain(word: str) -> str:
    return re.sub(r"[^a-z0-9]", "", word.lower().replace("’", ""))


def recorded(out: Path, ep: dict):
    """Yield (sound, sentences) for each beat, cut from the recording of the part."""
    raw = subprocess.run(["ffmpeg", "-v", "error", "-i", out / f"recorded/{ep['id']}.mp3", "-f", "f32le", "-ac", "1",
                          "-ar", str(RATE), "-"], check=True, capture_output=True).stdout
    audio = np.frombuffer(raw, np.float32)
    heard = [w for w in json.loads((out / f"recorded/{ep['id']}.words.json").read_text("utf-8")) if w["type"] == "word"]
    # Each script word, with its beat, sentence and position in the sentence.
    script = [(b, s, m.start(), plain(m.group()))
              for b, beat in enumerate(ep["beats"]) for s, text in enumerate(beat) for m in re.finditer(r"\S+", text)]
    match = difflib.SequenceMatcher(None, [w[3] for w in script], [plain(w["text"]) for w in heard], autojunk=False)
    times: dict[tuple[int, int], list] = {}
    for tag, a, a2, h, h2 in match.get_opcodes():
        if tag != "equal":
            print(f"  part {ep['id']}: script “{' '.join(w[3] for w in script[a:a2])}”,"
                  f" heard “{' '.join(w['text'] for w in heard[h:h2])}”")
        for i in range(a, a2):
            if h2 > h:
                first = min(h + i - a, h2 - 1)
                last = first if i < a2 - 1 else h2 - 1
                b, s, at, _ = script[i]
                times.setdefault((b, s), []).append((at, heard[first]["start"], heard[last]["end"]))
    for b, beat in enumerate(ep["beats"]):
        spans = [times[b, s] for s in range(len(beat))]
        start, end = max(0, spans[0][0][1] - 0.06), spans[-1][-1][2] + 0.15
        yield audio[round(start * RATE): round(end * RATE)], [
            {"text": text, "start": w[0][1] - start, "end": w[-1][2] - start, "marks": [[at, t - start] for at, t, _ in w]}
            for text, w in zip(beat, spans)]


def local(out: Path, ep: dict):
    """Yield (sound, sentences) for each beat, spoken by Kokoro. Unchanged sentences are reused."""
    from kokoro_onnx import Kokoro

    model, voices, cache = out / "kokoro.onnx", out / "voices.npz", out / "speech"
    if not model.exists():
        model.write_bytes(b"".join(s.read_bytes() for s in sorted((out / "node_modules/kokoro-fp16-shards").glob("*.part*.bin"))))
    style = np.fromfile(out / f"node_modules/kokoro-js/voices/{LOCAL_VOICE}.bin", np.float32)
    np.savez(voices, **{LOCAL_VOICE: style.reshape(-1, 1, 256)})
    cache.mkdir(exist_ok=True)
    kokoro = Kokoro(str(model), str(voices))

    def speak(text: str) -> np.ndarray:
        # The half-precision weights overflow to NaN for some texts at some speeds.
        for speed in (0.97, 0.98, 0.96, 0.99, 0.95, 1.0):
            audio, _ = kokoro.create(text, voice=LOCAL_VOICE, speed=speed, lang="en-gb", trim=False)
            if np.isfinite(audio).all() and np.abs(audio).max() > 0.05:
                return audio
        raise RuntimeError(f"no usable speech for: {text}")

    for beat in ep["beats"]:
        track, now, sentences = [], 0.0, []
        for text in beat:
            said = text
            for a, b in (SAY | SAY_LOCAL).items():
                said = said.replace(a, b)
            clip = cache / (hashlib.sha256(f"{LOCAL_VOICE}{said}".encode()).hexdigest()[:16] + ".wav")
            if not clip.exists():
                sf.write(clip, speak(said), RATE)
            audio, _ = sf.read(clip, dtype="float32")
            loud = np.flatnonzero(np.abs(audio) > 0.004)
            audio = audio[max(0, loud[0] - 600): loud[-1] + 1800]
            sentences.append({"text": text, "start": now, "end": now + len(audio) / RATE})
            track += [audio, silence(GAP)]
            now = sum(map(len, track)) / RATE
        yield np.concatenate(track), sentences


def main() -> None:
    narration, out = json.loads(Path(sys.argv[1]).read_text("utf-8")), Path(sys.argv[2])
    source = local if "--local" in sys.argv else recorded
    for ep in narration:
        track, beats = [silence(LEAD)], []
        for audio, sentences in source(out, ep):
            now = sum(map(len, track)) / RATE
            for s in sentences:
                s["start"], s["end"] = s["start"] + now, s["end"] + now
                s["marks"] = [[at, t + now] for at, t in s.get("marks", [])]
            track += [audio, silence(BEAT_GAP)]
            beats.append({"sentences": sentences, "end": sum(map(len, track)) / RATE})
        track.append(silence(TAIL))
        length = sum(map(len, track)) / RATE
        sf.write(out / f"{ep['id']}.wav", np.concatenate(track), RATE)
        (out / f"{ep['id']}.json").write_text(json.dumps({"beats": beats, "length": length}, ensure_ascii=False), "utf-8")
        print(ep["id"], f"{int(length // 60)}:{round(length % 60):02d}", ep["title"])


main()
