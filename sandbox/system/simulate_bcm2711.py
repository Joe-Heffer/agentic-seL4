#!/usr/bin/env python3
"""Boot the image on QEMU's Raspberry Pi 4 (quit: Ctrl-a x). seL4 uses its second UART.

A seL4 kernel with hypervisor support expects an interrupt controller with security
extensions, as the board has. QEMU leaves them out, and then no interrupt arrives, not
even the timer's.
"""

import os

os.execvp("qemu-system-aarch64", [
    "qemu-system-aarch64", "-machine", "raspi4b", "-m", "2G", "-display", "none", "-no-reboot",
    "-global", "arm_gic.has-security-extensions=on",
    "-serial", "null", "-serial", "mon:stdio",
    "-kernel", "images/monitor-image-arm-bcm2711"])
