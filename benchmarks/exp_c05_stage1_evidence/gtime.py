#!/usr/bin/env python3
"""EXP-C05 stand-in for GNU /usr/bin/time (absent on this VM, no root). Supports -o FILE, -v, -f %M.
Uses os.wait4 rusage of the direct child tree (ru_maxrss = max of waited descendants, as GNU time)."""
import os, sys, time
a = sys.argv[1:]; out = None; verbose = False; fmt = None
while a and a[0].startswith("-"):
    o = a.pop(0)
    if o == "-o": out = a.pop(0)
    elif o == "-v": verbose = True
    elif o == "-f": fmt = a.pop(0)
    elif o == "--": break
t0 = time.time()
pid = os.fork()
if pid == 0:
    try: os.execvp(a[0], a)
    except OSError: os._exit(127)
_, st, ru = os.wait4(pid, 0)
wall = time.time() - t0
rc = os.waitstatus_to_exitcode(st); rc = rc if rc >= 0 else 128 - rc
if fmt is not None:
    txt = fmt.replace("%M", str(ru.ru_maxrss)).replace("%e", f"{wall:.2f}") + "\n"
else:
    m, s = divmod(wall, 60)
    txt = (f'\tCommand being timed: "{" ".join(a)}"\n\tUser time (seconds): {ru.ru_utime:.2f}\n\tSystem time (seconds): {ru.ru_stime:.2f}\n'
           f"\tElapsed (wall clock) time (h:mm:ss or m:ss): {int(m)}:{s:05.2f}\n\tMaximum resident set size (kbytes): {ru.ru_maxrss}\n"
           f"\tMajor (requiring I/O) page faults: {ru.ru_majflt}\n\tMinor (reclaiming a frame) page faults: {ru.ru_minflt}\n"
           f"\tVoluntary context switches: {ru.ru_nvcsw}\n\tInvoluntary context switches: {ru.ru_nivcsw}\n"
           f"\tFile system inputs: {ru.ru_inblock}\n\tFile system outputs: {ru.ru_oublock}\n\tExit status: {rc}\n")
(open(out, "w") if out else sys.stderr).write(txt)
sys.exit(rc)
