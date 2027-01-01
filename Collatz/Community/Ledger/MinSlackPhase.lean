import Mathlib

/-!
# Min-slack phase and 1-step extension bounds (abstract V form)

Delegate lean-fa64e87e77ed, from thinking-c n-60ab069f1d secs. 1-2:
p in (1/2, 1) (concretely p = log 2 / log 3), y = p * t,
omin = floor y + 1, slack x = o - y for surviving integer o > y.
(a) x <= p iff fract y >= 1 - p and o = omin; hence at good phases
fract y < 1 - p every surviving slack exceeds p.
(b) Branch (a, b) survives heights iff x + a - p > 0 and
x' + b - p > 0; if min x x' > p both branches survive. Extension
branch probabilities under V weights, V entering only through the
sandwich max y c <= V y <= y + p (c = p (1 - p)) as hypothesis:
height branch p * V (x' + 1 - p) / V x' >= 1 - p, and both-small
odd branches do not survive.
AUDIT CORRECTION to delegate (b): the e-odd x <= p < x' bound
(1 - p) * V (x' - p) / V x' >= (1 - p) ^ 2 / 2 does NOT follow
from the sandwich alone: min over x' > p of
max (x' - p) c / (x' + p) is attained at x' = p + c and equals
(1 - p) / (3 - p), giving the sharp sandwich-only bound
(1 - p) ^ 2 / (3 - p) (about 0.0575 for p = log 2 / log 3, versus
(1 - p) ^ 2 / 2 about 0.0681). That corrected bound is what is
proved here; recovering /2 needs an extra hypothesis (state-space
upper bound on x' or sharper V). NOT proved: actual V satisfies
the sandwich (VSandwich hypotheses / paper input), theta or
min-slack cell mass estimates. Consumer: theta extension input
for flag tail L(3,26)-L(2,12) toward StepOnS / open_steps_iff.
-/

namespace CollatzConjecture.MinSlackPhase

theorem min_slack_iff {p y : ℝ} {o : ℤ} (hp0 : 0 < p) (hp1 : p < 1) :
    (y < o ∧ (o : ℝ) - y ≤ p) ↔
      (1 - p ≤ Int.fract y ∧ o = ⌊y⌋ + 1) := by
  constructor
  · rintro ⟨ho, hx⟩
    have hfloor_lt : ⌊y⌋ < o := Int.floor_lt.mpr ho
    have ho_le : o ≤ ⌊y⌋ + 1 := by
      by_contra h
      push_neg at h
      have h1 : (⌊y⌋ : ℝ) + 2 ≤ o := by
        exact_mod_cast (by omega : ⌊y⌋ + 2 ≤ o)
      have h2 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
      linarith
    have ho_eq : o = ⌊y⌋ + 1 := by omega
    refine ⟨?_, ho_eq⟩
    rw [Int.fract]
    have h3 : (⌊y⌋ : ℝ) = o - 1 := by
      have := congrArg (fun n : ℤ => (n : ℝ)) ho_eq
      push_cast at this
      linarith
    rw [h3]
    linarith
  · rintro ⟨hfrac, ho_eq⟩
    have h2 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
    constructor
    · rw [ho_eq]
      exact_mod_cast h2
    · rw [Int.fract] at hfrac
      have h3 : (o : ℝ) = ⌊y⌋ + 1 := by
        rw [ho_eq]
        push_cast
        ring
      rw [h3]
      linarith

theorem good_phase_slack {p y : ℝ} {o : ℤ} (hp0 : 0 < p) (hp1 : p < 1)
    (hfrac : Int.fract y < 1 - p) (ho : y < o) :
    p < (o : ℝ) - y := by
  by_contra h
  push_neg at h
  exact absurd ((min_slack_iff hp0 hp1).mp ⟨ho, h⟩).1 (not_le.mpr hfrac)

theorem branch_survives_of_min_gt {p x x' a b : ℝ}
    (hx : p < x) (hx' : p < x') (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < x + a - p ∧ 0 < x' + b - p := by
  constructor <;> linarith

theorem both_small_odd_not_survive {p x x' : ℝ}
    (hx : x ≤ p) (hx' : x' ≤ p) :
    ¬ (0 < x + 1 - p ∧ 0 < x' + 0 - p) ∧
      ¬ (0 < x + 0 - p ∧ 0 < x' + 1 - p) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> linarith

theorem extension_height_branch {p : ℝ} {V : ℝ → ℝ}
    (hp : 1 / 2 < p) (hp1 : p < 1)
    (hsand : ∀ y : ℝ, 0 < y → max y (p * (1 - p)) ≤ V y ∧ V y ≤ y + p)
    {x' : ℝ} (hx' : 0 < x') :
    1 - p ≤ p * V (x' + 1 - p) / V x' := by
  have hVpos : 0 < V x' :=
    lt_of_lt_of_le hx' (le_trans (le_max_left _ _) (hsand x' hx').1)
  have hVhi : V x' ≤ x' + p := (hsand x' hx').2
  have hVlo : x' + 1 - p ≤ V (x' + 1 - p) :=
    le_trans (le_max_left _ _) (hsand (x' + 1 - p) (by linarith)).1
  rw [le_div_iff₀ hVpos]
  nlinarith [mul_le_mul_of_nonneg_left hVhi (show (0:ℝ) ≤ 1 - p by linarith),
    mul_le_mul_of_nonneg_left hVlo (show (0:ℝ) ≤ p by linarith),
    mul_nonneg (show (0:ℝ) ≤ 2 * p - 1 by linarith) hx'.le]

theorem extension_odd_corrected {p : ℝ} {V : ℝ → ℝ}
    (hp : 1 / 2 < p) (hp1 : p < 1)
    (hsand : ∀ y : ℝ, 0 < y → max y (p * (1 - p)) ≤ V y ∧ V y ≤ y + p)
    {x' : ℝ} (hx' : p < x') :
    (1 - p) ^ 2 / (3 - p) ≤ (1 - p) * V (x' - p) / V x' := by
  have hx'0 : 0 < x' := by linarith
  have hVpos : 0 < V x' :=
    lt_of_lt_of_le hx'0 (le_trans (le_max_left _ _) (hsand x' hx'0).1)
  have hVhi : V x' ≤ x' + p := (hsand x' hx'0).2
  have hVlo : max (x' - p) (p * (1 - p)) ≤ V (x' - p) :=
    (hsand (x' - p) (by linarith)).1
  have key : (1 - p) * V x' ≤ (3 - p) * V (x' - p) := by
    rcases le_total (x' - p) (p * (1 - p)) with hcase | hcase
    · rw [max_eq_right hcase] at hVlo
      nlinarith [mul_le_mul_of_nonneg_left hVhi
          (show (0:ℝ) ≤ 1 - p by linarith),
        mul_le_mul_of_nonneg_left hVlo (show (0:ℝ) ≤ 3 - p by linarith),
        mul_nonneg (show (0:ℝ) ≤ 1 - p by linarith)
          (show (0:ℝ) ≤ p + p * (1 - p) - x' by linarith)]
    · rw [max_eq_left hcase] at hVlo
      nlinarith [mul_le_mul_of_nonneg_left hVhi
          (show (0:ℝ) ≤ 1 - p by linarith),
        mul_le_mul_of_nonneg_left hVlo (show (0:ℝ) ≤ 3 - p by linarith)]
  rw [le_div_iff₀ hVpos, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  calc (1 - p) ^ 2 * V x' = (1 - p) * ((1 - p) * V x') := by ring
    _ ≤ (1 - p) * ((3 - p) * V (x' - p)) :=
        mul_le_mul_of_nonneg_left key (by linarith)
    _ = (1 - p) * V (x' - p) * (3 - p) := by ring

#print axioms min_slack_iff
#print axioms good_phase_slack
#print axioms extension_height_branch
#print axioms extension_odd_corrected

end CollatzConjecture.MinSlackPhase
