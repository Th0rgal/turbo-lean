# EXP-C05 partial evidence from persisted worker events

Worker 5cbce1b4-990c-4133-92fc-32b5f00f6174 ran 7fc24dd8 on lean.ci 784437f5. The provider reports the machine reaped and the ledger closed at $0.54. No final archive was recovered.

- Event 30 rewrote the attached harness paths. Event 31 printed the actual writer target `$W/results.json`.
- `partial.json` contains reported inputs to the JSON writer from events 253, 336, 401 and 646. The sequence map identifies each source. These inputs establish what the worker attempted to record. The original JSON bytes and digest are unavailable.
- `observations.json` contains selected independent output lines. Event 299 confirms 72 unit tests and 15 pool tests passed. Event 620 records 15,866 replay authority rows and zero audit authority rows at 11:20:28 UTC. The gate selected 819 for audit. No successful full cold attach, warm restart or scaling result is established.
- `dlog.c` and `compile.txt` reproduce the source and build command from event 221. `gtime.py` reproduces the timing script from event 336. Both sources passed syntax checks. No compiled shim hash was recovered.
- SHA256SUMS covers this local reconstruction. It cannot authenticate files formerly on the VM.
