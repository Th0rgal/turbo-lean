# EXP-C05 Stage 1 partial evidence (sanitized)

These files were reconstructed by the Director from the worker's persisted mission events: worker `5cbce1b4`, VM `784437f5` (lean.ci `xlarge`). The provider reaped the VM at about 11:25Z, and the ledger closed at $0.54. Provider harvest was unavailable for the whole run.

**What is and is not verified.** The hashes cover the reconstructed files only. The original `results.json`, `libdlog.so` and `logs.tar.gz` were never retrieved and are **unverified**.

**Sanitization.** Host-specific strings were replaced with a fixed table (nothing else changed; the JSON files still parse):

| Original | Replacement |
| --- | --- |
| VM work directory `/var/lib/<agent>/work/progc5` | `$W` |
| `<provider>_slice` (parent cgroup slice name) | `parent_slice` |
| VM user name | `vmuser` |

`SHA256SUMS` in this directory hashes the sanitized files. These are the Director's original hashes and the sanitized ones:

| File | Original sha256 (Director `SHA256SUMS`) | Sanitized sha256 | Changed |
| --- | --- | --- | --- |
| `README.md` | `c740e669fc38039bd07b7df9eb439cc61fbaea692efc040f15b9311f2a7b103b` | `affd28d372c65e1667db870fe9f563a0c516df369d3ff4ec1a48b8ff16136bc3` | yes |
| `compile.txt` | `765762d524225ddc58029068d059f2be61c8a9c13811451cd08c258af8d34ea7` | `57cf41f9b48db3114d8e707ae61df6704c1ec0c889ee6ff326862ceceff85b1a` | yes |
| `dlog.c` | `880ab30f3889191b6b8cc4de5f4bd9f85ee549c4fab253dc74add7833a2a271e` | `880ab30f3889191b6b8cc4de5f4bd9f85ee549c4fab253dc74add7833a2a271e` | no |
| `gtime.py` | `fcb9247f4dfdad1b61a7c0edbda9134301d61bb7ed3b3b9d889f69a96196409a` | `fcb9247f4dfdad1b61a7c0edbda9134301d61bb7ed3b3b9d889f69a96196409a` | no |
| `observations.json` | `575f1f88f086255ec27d32c1b8b674949ab1b4f5b9e639969e523f211e6b1073` | `3e0dbd120078bb3aceb8a6ac59988d39c16eaa7fabd86980b06449bc3a6d2782` | yes |
| `partial.json` | `f8f931dd7ae6f990515d34852dca59a4cbd3c189de33f79f074c2dacd55e6525` | `ce48b6f8140b5273456c43931d4306c4a73a383a436da99bf247c08f30b0be05` | yes |

**Results-path resolution.** The worker's harness rewrite at seq 30 and the printed `R = "$W/results.json"` at seq 31 show that every `rj.py` write went to the progc5 results file.

**Settled Phase 2 figures.**
- Through 11:20:28Z there were 15,866/15,930 replay authority rows and **0 audit rows**.
- 819 modules were **selected** for policy audit by the gate; that is not a count of completed audits.
- Phases 3–5 were not reached.
