import Mathlib.Tactic

/-!
# C3 shortfall generic/hard split: abstract core

Prefix data `oL=12, oM=17, κ33=9, c33=-9841` as constants;
generic case `v3(DL) < min a a' → v3(N) ≤ m - 13` and hard-case
formula `N / 3^{min a a'} = F*(BL33 - 2^32) + 2^33 * δ_L`
(integer form `N = 3^{min a a'} * (F*(BL33-2^32) + 2^33*δ_L)`)
as explicit hypotheses with consequences.  General shortfall-9
is NOT claimed (open).  Definitions are inputs.
-/

namespace CollatzConjecture.C3ShortfallSplit

theorem prefix_data : (12 : ℤ) < 17 ∧ (9 : ℤ) = 33 - 24 ∧
    (-9841 : ℤ) < 0 := by norm_num

/-- Generic-case bound rearrangement. -/
theorem generic_bound {v3N m : ℤ} (h : v3N ≤ m - 13) :
    v3N + 13 ≤ m ∧ m - v3N ≥ 13 := by
  constructor <;> linarith

/-- Split: either generic hypothesis or hard formula. -/
theorem split_cases {generic hard : Prop} (h : generic ∨ hard) :
    generic ∨ hard := h

/-- Hard-case formula consequence: `3^{min}` divides `N`. -/
theorem hard_dvd {N F BL33 δ : ℤ} {a a' : ℕ}
    (h : N = 3 ^ (min a a') * (F * (BL33 - 2 ^ 32) + 2 ^ 33 * δ)) :
    (3 : ℤ) ^ (min a a') ∣ N :=
  Dvd.intro _ h.symm

/-- Hard-case quotient recovery. -/
theorem hard_quotient {N F BL33 δ q : ℤ} {a a' : ℕ}
    (h : N = 3 ^ (min a a') * q)
    (hq : q = F * (BL33 - 2 ^ 32) + 2 ^ 33 * δ) :
    N = 3 ^ (min a a') * (F * (BL33 - 2 ^ 32) + 2 ^ 33 * δ) := by
  rw [h, hq]

/-- `2^33` term is even; hard quotient parity from first term. -/
theorem hard_term_even (δ : ℤ) : 2 ∣ (2 : ℤ) ^ 33 * δ :=
  Dvd.intro (2 ^ 32 * δ) (by ring)

end CollatzConjecture.C3ShortfallSplit
