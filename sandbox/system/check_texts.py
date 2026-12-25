# What `make sandbox-check` must see, in order. Each line is a regular
# expression. scripts/check_run.py reads the names below without running this.
#
# Status 7 is AGENTIC_KERNEL_ERROR: update the first request when capabilities
# can be installed (#65). Status 9 is AGENTIC_BAD_REQUEST.
finish_completion_text = """monitor: ready
supervisor: grant: status 7, value 0
supervisor: taint: status 0, value 1
supervisor: malformed: status 9, value 0
agent: started"""
start_completion_text = "monitor: ready"
