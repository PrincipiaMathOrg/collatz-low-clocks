import Mathlib

/-!
# Funded donor fee caps / spine slope bookkeeping core

Exact arithmetic: spine slope `S = 2^b * 3^a` with `a + b ≥ 24`
(resp. `≥ 29`) satisfies `S ≥ 2^24` (resp. `≥ 2^29`), since
`3^a ≥ 2^a`; fee caps `8748` and `139968 = 16 * 8748` are both
far below `2^30` (exact: `7000 * 139968 < 2^30`,
a factor `> 7000` of headroom); off-spine
bound `S ≤ 136` is incompatible with the spine range `a + b ≥ 24`
except through the stated small-slope catalogue, since
`136 < 2^24`.

Explicitly NOT established: that any funded donor actually meets
the spine, the Shield off-spine instantiation, sibling meeting
frequencies, or either open step.
-/

namespace CollatzConjecture.FundedDonorFeeCaps

/-- Spine slope lower bound: `2^b * 3^a ≥ 2^(a+b)`. -/
theorem slope_ge (a b : ℕ) : 2 ^ (a + b) ≤ 2 ^ b * 3 ^ a := by
  rw [pow_add, Nat.mul_comm (2 ^ a) (2 ^ b)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num : (2:ℕ) ≤ 3) a)

/-- Spine range `a + b ≥ 24` gives `S ≥ 2^24`; `≥ 29` gives `≥ 2^29`. -/
theorem slope_spine24 {a b : ℕ} (h : 24 ≤ a + b) :
    2 ^ 24 ≤ 2 ^ b * 3 ^ a :=
  (Nat.pow_le_pow_right (by norm_num) h).trans (slope_ge a b)

theorem slope_spine29 {a b : ℕ} (h : 29 ≤ a + b) :
    2 ^ 29 ≤ 2 ^ b * 3 ^ a :=
  (Nat.pow_le_pow_right (by norm_num) h).trans (slope_ge a b)

/-- Fee cap arithmetic (exact). -/
theorem fee_caps :
    139968 = 16 * 8748 ∧ 8748 < 2 ^ 30 ∧ 139968 < 2 ^ 30 ∧
    7000 * 139968 < 2 ^ 30 ∧ 8748 = 4 * 2187 ∧ 139968 = 64 * 2187 := by
  norm_num

/-- Any fee under the larger cap is under `2^30`, uniformly in `H`
(the cap does not depend on `H`). -/
theorem fee_lt_pow30 {fee H : ℕ} (hfee : fee ≤ 139968) :
    fee < 2 ^ 30 := by
  have : (139968 : ℕ) < 2 ^ 30 := by norm_num
  omega

/-- Off-spine small slope `S ≤ 136` excludes the spine range:
no `a, b` with `a + b ≥ 24` have `2^b * 3^a ≤ 136`. -/
theorem off_spine_excludes {a b : ℕ} (h : 24 ≤ a + b) :
    136 < 2 ^ b * 3 ^ a := by
  have h1 := slope_spine24 h
  norm_num at h1 ⊢
  omega

/-- Small-slope catalogue range: `2^b * 3^a ≤ 136` forces
`a + b ≤ 7` (since `2^8 = 256 > 136`). -/
theorem small_slope_range {a b : ℕ} (h : 2 ^ b * 3 ^ a ≤ 136) :
    a + b ≤ 7 := by
  by_contra hc
  push_neg at hc
  have h1 : 2 ^ 8 ≤ 2 ^ b * 3 ^ a :=
    (Nat.pow_le_pow_right (by norm_num) hc).trans (slope_ge a b)
  norm_num at h1
  omega

/-- Exponent gap bookkeeping: `Ej - Ei ≥ 25` with `Ei ≥ 0` gives
`Ej ≥ 25`, and the gap is preserved under a common shift. -/
theorem gap_shift {Ei Ej k : ℕ} (h : Ei + 25 ≤ Ej) :
    Ei + k + 25 ≤ Ej + k ∧ 25 ≤ Ej := ⟨by omega, by omega⟩

end CollatzConjecture.FundedDonorFeeCaps
