import Mathlib

/- Alpha-avoidance height-only impossibility, staged abstract core
(part lean-38b23be1b413).

Exact exponent arithmetic: the needed exponent `349 / 1000` is
below `1`, hence below the Dirichlet exponent `2`.  The required
3-adic level `t >= 417 * k / 1000` already exceeds `2` for every
`k >= 5`, so data with `v3 (Q0) <= 2` (stated as `¬ 3 ^ 3 ∣ Q0`)
cannot supply it: a factorisation `Q0 = j * 3 ^ t` with `3 ∤ j`
has exact 3-adic level `t` (`3 ^ t ∣ Q0`, `¬ 3 ^ (t + 1) ∣ Q0`),
so `t >= 3` contradicts `¬ 3 ^ 3 ∣ Q0`.

`AlphaAvoid` below states the factorisation-restricted avoidance
as an explicit hypothesis predicate.  It is a definition, NOT a
theorem: nothing here proves it holds for the actual
`alpha' = (log_2 3) / 4` in `Z_2`, `beta = 1 / alpha'`.

NOT established here: the 2-adic identification of `beta`,
`Q0 = beta mod 2 ^ m`, `v3 (Q0) <= 2` for the actual `Q0`, the
row-314 `Q(B)` transfer, and any discharge of noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.AlphaAvoidCore

/-- Needed exponent is below `1`, hence below Dirichlet `2`. -/
theorem exponent_lt_one : (349 : ℝ) / 1000 < 1 ∧ (349 : ℝ) / 1000 < 2 := by
  constructor <;> norm_num

/-- Required level `417 * k / 1000` exceeds `2` for every `k >= 5`. -/
theorem required_level_gt_two {k : ℕ} (hk : 5 ≤ k) :
    (2 : ℝ) < 417 * k / 1000 := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- Factorisation `Q = j * 3 ^ t` with `3 ∤ j` has exact 3-adic
level `t`: `3 ^ t ∣ Q` but `¬ 3 ^ (t + 1) ∣ Q`. -/
theorem exact_three_level {Q j t : ℕ} (hQ : Q = j * 3 ^ t)
    (hj : ¬ 3 ∣ j) : 3 ^ t ∣ Q ∧ ¬ 3 ^ (t + 1) ∣ Q := by
  constructor
  · rw [hQ]; exact Dvd.intro_left j rfl
  · rintro ⟨c, hc⟩
    apply hj
    have hpos : 0 < 3 ^ t := pow_pos (by norm_num) t
    have heq : j * 3 ^ t = (c * 3) * 3 ^ t := by
      rw [← hQ, hc]; ring
    have hjc : j = c * 3 := Nat.mul_right_cancel hpos heq
    exact ⟨c, by rw [hjc]; ring⟩

/-- Height-only data `¬ 3 ^ 3 ∣ Q0` cannot supply a factorisation
level `t >= 3` with `3 ∤ j`. -/
theorem height_only_cannot_supply {Q0 j t : ℕ} (hQ : Q0 = j * 3 ^ t)
    (hj : ¬ 3 ∣ j) (ht : 3 ≤ t) (hv : ¬ 3 ^ 3 ∣ Q0) : False := by
  apply hv
  have h1 : 3 ^ t ∣ Q0 := (exact_three_level hQ hj).1
  exact dvd_trans (pow_dvd_pow 3 ht) h1

/-- Avoidance predicate for an abstract landing function:
no landing value `<= J`. -/
def Avoids (landing : ℕ → ℕ) (J : ℕ) : Prop :=
  ∀ n, J < landing n

/-- Avoidance is monotone: avoiding a larger window implies
avoiding every smaller window. -/
theorem avoids_mono {landing : ℕ → ℕ} {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂)
    (h : Avoids landing J₂) : Avoids landing J₁ :=
  fun n => lt_of_le_of_lt hJ (h n)

/-- ALPHA-AVOID as an explicit hypothesis predicate (definition
only, not a theorem): for every scale `k` there is a factorised
level `Q = j * 3 ^ t` with `3 ∤ j`, `417 * k <= 1000 * t`, whose
landing function avoids the window `J`. -/
def AlphaAvoid (landing : ℕ → ℕ → ℕ) (J : ℕ) : Prop :=
  ∀ k : ℕ, ∃ j t : ℕ, ¬ 3 ∣ j ∧ 417 * k ≤ 1000 * t ∧
    Avoids (landing k) J

/-- Any AlphaAvoid witness at scale `k >= 5` has level `t >= 3`,
beyond height-only `v3 <= 2` data. -/
theorem alpha_avoid_level_ge_three {landing : ℕ → ℕ → ℕ} {J k : ℕ}
    (hk : 5 ≤ k) (h : AlphaAvoid landing J) :
    ∃ j t : ℕ, ¬ 3 ∣ j ∧ 3 ≤ t ∧ Avoids (landing k) J := by
  obtain ⟨j, t, hj, ht, hav⟩ := h k
  refine ⟨j, t, hj, ?_, hav⟩
  by_contra hlt
  push_neg at hlt
  interval_cases t <;> omega

end CollatzConjecture.AlphaAvoidCore
