import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.Row314ThreeCandidateOrdinary
open AffineHelperChain (Chain)

def oneHelper : Chain :=
  ⟨⟨109711173713075058322,560319851238927630336⟩,61,
    [⟨⟨73140782475383372818,373546567492618420224⟩,false,62,62⟩],61⟩

theorem oneHelper_valid : oneHelper.Valid := by decide +kernel
theorem oneHelper_small : oneHelper.Small := by decide +kernel
#print axioms oneHelper_valid
#print axioms oneHelper_small

private def whole : Chain := ⟨⟨6287851641407715730,6566248256706183168⟩,51,[],51⟩
theorem whole_valid : whole.Valid := by decide +kernel
#print axioms whole_valid

end CollatzConjecture.Row314ThreeCandidateOrdinary
