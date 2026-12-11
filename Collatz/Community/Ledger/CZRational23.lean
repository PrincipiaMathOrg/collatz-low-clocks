import Mathlib

/-!
# Rational {2,3}-unit Corvaja–Zannier, as a Prop (no axiom)

`CZRational23With ε` says: for all but finitely many pairs `(α, h)`, where `α` is a positive
rational whose numerator and denominator are products of powers of 2 and 3, `h ≥ 1` is an
integer, `h α > 1` and `h α` is not an integer,

  `‖h α‖ ≥ height(α)^(-ε) · h^(-1-ε)`,

where `‖x‖` is the distance from `x` to the nearest integer and
`height(a/b) = max(|a|, b)` (lowest terms).

This is the case `Γ = ⟨2, 3⟩ ⊂ ℚ*`, degree `d = 1`, of the Main Theorem of
P. Corvaja and U. Zannier, *On the rational approximations to the powers of an algebraic
number: solution of two problems of Mahler and Mendès France*, Acta Math. 193 (2004).
For a rational `u` the pseudo-Pisot exception is exactly "`q u` is an integer".
That theorem is NOT formalized here; downstream work must take `CZRational23` as an
explicit hypothesis (see lean-798a3229b851 / lean-7d303309cd6e).

Proved here: `CZRational23With.mono`, so the statement at a smaller `ε` gives it at
every larger `ε` (larger `ε` makes the threshold smaller, so there are fewer exceptions).
-/

namespace CollatzConjecture.CorvajaZannier

/-- `n` is a {2,3}-unit: `n = 2^a * 3^b`. -/
def IsUnit23 (n : ℕ) : Prop := ∃ a b : ℕ, n = 2 ^ a * 3 ^ b

/-- `α` is a positive rational whose (reduced) numerator and denominator are {2,3}-units. -/
def IsRational23 (α : ℚ) : Prop :=
  0 < α ∧ IsUnit23 α.num.natAbs ∧ IsUnit23 α.den

/-- Projective height of a rational in lowest terms: `max (|num|) den`. -/
def height (α : ℚ) : ℕ := max α.num.natAbs α.den

/-- Distance from `x` to the nearest integer. -/
noncomputable def distNearestInt (x : ℝ) : ℝ := |x - round x|

/-- The pairs `(α, h)` that violate the Corvaja–Zannier bound with exponent `ε`. -/
def Exception (ε : ℝ) (p : ℚ × ℕ) : Prop :=
  IsRational23 p.1 ∧ 1 ≤ p.2 ∧ 1 < (p.2 : ℚ) * p.1 ∧ ((p.2 : ℚ) * p.1).den ≠ 1 ∧
    distNearestInt ((p.2 : ℝ) * (p.1 : ℝ)) <
      (height p.1 : ℝ) ^ (-ε) * (p.2 : ℝ) ^ (-1 - ε)

/-- Rational {2,3}-unit Corvaja–Zannier with exponent `ε`: finitely many exceptions. -/
def CZRational23With (ε : ℝ) : Prop := {p : ℚ × ℕ | Exception ε p}.Finite

/-- The instance used downstream (`ε = 1/100`). -/
def CZRational23 : Prop := CZRational23With (1 / 100)

lemma one_le_height (α : ℚ) : (1 : ℝ) ≤ (height α : ℝ) := by
  have h1 : 1 ≤ α.den := α.den_pos
  have h2 : α.den ≤ height α := le_max_right _ _
  exact_mod_cast h1.trans h2

/-- An exception at the larger exponent `ε'` is an exception at the smaller exponent `ε`. -/
lemma Exception.anti {ε ε' : ℝ} (hε : ε ≤ ε') {p : ℚ × ℕ} (hp : Exception ε' p) :
    Exception ε p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  refine ⟨h1, h2, h3, h4, lt_of_lt_of_le h5 ?_⟩
  have hH : (1 : ℝ) ≤ (height p.1 : ℝ) := one_le_height p.1
  have hh : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h2
  have a : (height p.1 : ℝ) ^ (-ε') ≤ (height p.1 : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have b : (p.2 : ℝ) ^ (-1 - ε') ≤ (p.2 : ℝ) ^ (-1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hh (by linarith)
  exact mul_le_mul a b (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

/-- Monotonicity: the statement at `ε` implies it at every `ε' ≥ ε`. -/
theorem CZRational23With.mono {ε ε' : ℝ} (hε : ε ≤ ε') (h : CZRational23With ε) :
    CZRational23With ε' :=
  h.subset fun _ hp => Exception.anti hε hp

/-- `CZRational23` (at `ε = 1/100`) gives the statement at every `ε ≥ 1/100`. -/
theorem CZRational23.of_le {ε : ℝ} (hε : 1 / 100 ≤ ε) (h : CZRational23) :
    CZRational23With ε :=
  CZRational23With.mono hε h

end CollatzConjecture.CorvajaZannier
