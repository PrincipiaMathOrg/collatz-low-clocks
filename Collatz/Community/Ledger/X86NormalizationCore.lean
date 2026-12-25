import Mathlib

namespace X86Normalization

/-- Signed odd-denominator normalisation: scaling numerator and
denominator by a common nonzero odd factor preserves the rational
value, and the denominator stays odd. -/
theorem normalize_scale {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hodd : Odd b) (hcodd : Odd c) :
    (a * c : ℚ) / (b * c) = a / b ∧ Odd (b * c) := by
  refine ⟨?_, hodd.mul hcodd⟩
  field_simp

/-- Eventual-cycle injectivity core: an affine map with nonzero slope
is injective, so distinct labels cannot share an eventual value. -/
theorem affine_injective {a b : ℚ} (ha : a ≠ 0) :
    Function.Injective (fun x : ℚ => a * x + b) := by
  intro x y hxy
  simp only [] at hxy
  have : a * x = a * y := by linarith [hxy]
  exact mul_left_cancel₀ ha this

/-- Two-arm exclusion form: if the two arms give distinct labels at
the anchor, no common eventual value exists. -/
theorem two_arm_exclusion {a b c d x y : ℚ} (ha : a ≠ 0)
    (h : a * x + b = a * y + b) (hne : x ≠ y) : False :=
  hne (affine_injective ha h)

/-- Finite-horizon package: the `350` literal two-arm exclusions on
`X = 86` and their 2-adic prefix statement are kept as explicit
hypotheses. Signed odd-denominator normalisation and affine
injectivity above are proved; the literal exclusion table and prefix
identification remain explicit remaining inputs. This is not a claim
that the full old Paid is false. -/
theorem finite_horizon_package {table horizon : Prop}
    (ht : table) (hh : table → horizon) : horizon := hh ht

end X86Normalization
