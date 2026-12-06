import LeanNative.Proofs.H3.AccelCertSoundness
import LeanNative.Transform.Pass

/-!
# H3.5 Step 3: certified accelerator pass

`mkAccelPass p` wraps the certified runner `runAccelCode p` as a `.verifiedKernelProof`
`TransformPass`. The proposer `p` is untrusted search; every site it rewrites was accepted by the
proved checker `checkClaim`, and `runAccelCode_sound` holds for every `p`. No proposer is wired into
`defaultPasses`: none measurably improved the post-default-pipeline benchmark
(`benchmarks/h3_5_accelerators.json`).
-/

namespace LeanNative.Transform

open LeanNative.Transform.Accel LeanNative.Proofs.H3.AccelCertSoundness

def accelPassContract (p : AccelProposer) : VerifiedCodePassContract where
  name := "AccelCert"
  theoremRef := ``LeanNative.Proofs.H3.AccelCertSoundness.runAccelCode_sound
  notes := "Untrusted accelerator proposals gated per site by the proved RewriteCert checker"
  runCode := runAccelCode p
  sound := runAccelCode_sound p

def mkAccelPass (p : AccelProposer) : TransformPass :=
  TransformPass.ofVerifiedContract (accelPassContract p)

/-- Reference search for catalog rule `i`: propose the one-step certificate `[i]` wherever the
rule fires. Untrusted: the runner re-checks every proposal. -/
def ruleProposer (i : Nat) : AccelProposer := fun s =>
  (accelCatalog[i]?.bind (·.step s)).map (·, ⟨[i]⟩)

end LeanNative.Transform
