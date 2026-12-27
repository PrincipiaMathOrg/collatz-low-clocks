import Mathlib

/-!
Paired sd_u floor algebra (lean-bd3d60aca0b2, thinking-f n-9f94ac7250):
(sa-sd)^2 <= sa^2+sd^2-2*rho*sa*sd for 0<=sa, 0<=sd, rho<=1, with
floor corollaries and the rho_req equivalence.
Audit guard: the B^2 floor needs 0<=B (or |B|<|sa-sd|); B<|sa-sd|
alone is FALSE (B=-10, sa-sd=1, rho=1 gives 100<1). Both corrected
forms are stated. Persistence NOT established; mu0.47 NOT Lean.
-/

namespace Collatz.Community.Ledger.PairedFloorAlgebra

theorem sq_sub_le {sa sd rho : Real}
    (hsa : 0 <= sa) (hsd : 0 <= sd) (hrho : rho <= 1) :
    (sa - sd) ^ 2 <= sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd := by
  have h : 0 <= 2 * (1 - rho) * sa * sd := by positivity
  nlinarith [h]

theorem floor_abs {sa sd rho B : Real}
    (hsa : 0 <= sa) (hsd : 0 <= sd) (hrho : rho <= 1)
    (hB : |B| < |sa - sd|) :
    B ^ 2 < sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd := by
  have h1 : B ^ 2 < (sa - sd) ^ 2 := by
    rw [sq_lt_sq]
    exact hB
  exact lt_of_lt_of_le h1 (sq_sub_le hsa hsd hrho)

theorem floor_nonneg {sa sd rho B : Real}
    (hsa : 0 <= sa) (hsd : 0 <= sd) (hrho : rho <= 1)
    (hB0 : 0 <= B) (hB : B < |sa - sd|) :
    B ^ 2 < sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd :=
  floor_abs hsa hsd hrho (by rwa [abs_of_nonneg hB0])

theorem rho_req_iff {sa sd rho B : Real}
    (hsa : 0 < sa) (hsd : 0 < sd) :
    sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd <= B ^ 2 <->
      (sa ^ 2 + sd ^ 2 - B ^ 2) / (2 * sa * sd) <= rho := by
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith [h]

end Collatz.Community.Ledger.PairedFloorAlgebra
