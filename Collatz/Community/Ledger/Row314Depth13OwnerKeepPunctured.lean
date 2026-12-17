import Collatz.Community.Ledger.Row314Depth13OwnerKeepCRT

namespace CollatzConjecture.Row314Depth13OwnerKeepPunctured

open Row314TwoFamilyIndependentPointed (Keep)
open Row314Depth13OwnerKeepCRT (keep_rayA_iff keep_rayB_iff)

/-- Punctured pencil A': off the class `k % 64 = 25`, no point of the
depth-13 owner ray A' is Keep. Full-pencil `¬Keep` is false; see
`keep_rayA_at_25`. -/
theorem not_keep_rayA_of_ne (k : ℕ) (h : k % 64 ≠ 25) :
    ¬ Keep (66778716466 + 110075314176 * k) :=
  fun hk => h ((keep_rayA_iff k).mp hk)

/-- Punctured pencil B': off the class `k % 2048 = 394`, no point of the
depth-13 owner ray B' is Keep. Full-pencil `¬Keep` is false; see
`keep_rayB_at_394`. -/
theorem not_keep_rayB_of_ne (k : ℕ) (h : k % 2048 ≠ 394) :
    ¬ Keep (111276082 + 286654464 * k) :=
  fun hk => h ((keep_rayB_iff k).mp hk)

/-- Explicit Keep point on A' at `k = 25`: the Foot gate `b19683_8039`
form `(122495850802, 86973087744)` meets A' there, so full-pencil
`¬Keep` on A' is false. -/
theorem keep_rayA_at_25 : Keep (66778716466 + 110075314176 * 25) :=
  (keep_rayA_iff 25).mpr rfl

/-- Explicit Keep point on B' at `k = 394`: the Foot gate `b243_193`
form `(4336775218, 2415919104)` meets B' there, so full-pencil
`¬Keep` on B' is false. -/
theorem keep_rayB_at_394 : Keep (111276082 + 286654464 * 394) :=
  (keep_rayB_iff 394).mpr rfl

/-- Exact A' meeting: ray point `k = 25` equals Foot form point `t = 31`. -/
theorem rayA_meeting :
    66778716466 + 110075314176 * 25 = 122495850802 + 86973087744 * 31 := by
  norm_num

/-- Exact B' meeting: ray point `k = 394` equals Foot form point `t = 45`. -/
theorem rayB_meeting :
    111276082 + 286654464 * 394 = 4336775218 + 2415919104 * 45 := by
  norm_num

end CollatzConjecture.Row314Depth13OwnerKeepPunctured
