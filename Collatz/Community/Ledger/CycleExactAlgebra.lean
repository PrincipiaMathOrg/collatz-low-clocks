import Mathlib

namespace CollatzConjecture.CycleExactAlgebra

/- Abstract conditional core for lean-a384d529f580
(cycle-exact / S-weighted / Gamma-convex / same-Phi /
separate-minima, thinking-f).  Exact values verified in Python
`Fraction`s before formalizing.  Persistence and coverage are
explicit unproved links; no unconditional Gamma claim is made. -/

/-- Per-return cost at slope `549 / 100`. -/
noncomputable def cost (s A : ℝ) : ℝ := 25 * A - 549 / 100 * s

/-- Telescope bound from per-return inequalities. -/
theorem sum_cost_le (Phi c : ℕ → ℝ) (k : ℕ)
    (h : ∀ i < k, c i + Phi (i + 1) - Phi i ≤ 0) :
    ∑ i ∈ Finset.range k, c i ≤ Phi 0 - Phi k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk := h k (Nat.lt_succ_self k)
      have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      linarith

/-- Cycle case: equal endpoint potentials force total cost `≤ 0`. -/
theorem cycle_sum_cost_le_zero (Phi c : ℕ → ℝ) (k : ℕ)
    (h : ∀ i < k, c i + Phi (i + 1) - Phi i ≤ 0)
    (hcycle : Phi k = Phi 0) :
    ∑ i ∈ Finset.range k, c i ≤ 0 := by
  have := sum_cost_le Phi c k h
  rw [hcycle] at this
  linarith

/-- Prefix case: only the range bound `R = 1049 / 40` is available. -/
theorem prefix_sum_cost_le_R (Phi c : ℕ → ℝ) (k : ℕ)
    (h : ∀ i < k, c i + Phi (i + 1) - Phi i ≤ 0)
    (h0_hi : Phi 0 ≤ 234 / 25) (hk_lo : -3373 / 200 ≤ Phi k) :
    ∑ i ∈ Finset.range k, c i ≤ 1049 / 40 := by
  have := sum_cost_le Phi c k h
  linarith

/-- Cycle ratio bound from total cost. -/
theorem cycle_ratio_le {A_tot S_tot : ℝ} (hS : 0 < S_tot)
    (h : 25 * A_tot - 549 / 100 * S_tot ≤ 0) :
    A_tot / S_tot ≤ 549 / 2500 := by
  rw [div_le_iff₀ hS]
  linarith

theorem example_s8_A2 : cost 8 2 = 152 / 25 ∧ (2 : ℝ) / 8 = 1 / 4 := by
  norm_num [cost]

/-- S-weighting matters, direction one: unweighted passes,
weighted fails. -/
theorem weighted_counterexample_one :
    ((7 : ℝ) / 25 + 1 / 8) / 2 = 81 / 400
      ∧ (81 : ℝ) / 400 < 549 / 2500
      ∧ ((7 : ℝ) + 1) / (25 + 8) = 8 / 33
      ∧ (549 : ℝ) / 2500 < 8 / 33 := by
  norm_num

/-- S-weighting matters, direction two: unweighted fails,
weighted passes. -/
theorem weighted_counterexample_two :
    ((5 : ℝ) / 25 + 2 / 8) / 2 = 9 / 40
      ∧ (549 : ℝ) / 2500 < 9 / 40
      ∧ ((5 : ℝ) + 2) / (25 + 8) = 7 / 33
      ∧ (7 : ℝ) / 33 < 549 / 2500 := by
  norm_num

/-- The consumer Gamma function at `L = 317 / 200`. -/
noncomputable def Gamma (r : ℝ) : ℝ := 1 / (1 - 317 / 200 * r)

/-- Midpoint convexity of Gamma below the pole. -/
theorem gamma_midpoint_convex {x y : ℝ}
    (hx : x < 200 / 317) (hy : y < 200 / 317) :
    Gamma ((x + y) / 2) ≤ (Gamma x + Gamma y) / 2 := by
  have hax : 0 < 1 - 317 / 200 * x := by linarith
  have hay : 0 < 1 - 317 / 200 * y := by linarith
  have key : ∀ a b : ℝ, 0 < a → 0 < b →
      (1 / a + 1 / b) / 2 - 1 / ((a + b) / 2)
        = (a - b) ^ 2 / (2 * a * b * (a + b)) := by
    intro a b ha hb
    have ha' : a ≠ 0 := ne_of_gt ha
    have hb' : b ≠ 0 := ne_of_gt hb
    have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
    field_simp
    ring
  have hmid : Gamma ((x + y) / 2)
      = 1 / (((1 - 317 / 200 * x) + (1 - 317 / 200 * y)) / 2) := by
    unfold Gamma
    congr 1
    ring
  have hId := key (1 - 317 / 200 * x) (1 - 317 / 200 * y) hax hay
  rw [← hmid] at hId
  have hnonneg : 0 ≤ (Gamma x + Gamma y) / 2 - Gamma ((x + y) / 2) := by
    have hsum : 0 < (1 - 317 / 200 * x) + (1 - 317 / 200 * y) := by linarith
    unfold Gamma at hId ⊢
    rw [hId]
    positivity
  linarith

theorem gamma_jensen_example :
    Gamma ((0 + 2 / 5) / 2) = (1000 : ℝ) / 683
      ∧ (Gamma 0 + Gamma (2 / 5)) / 2 = (683 : ℝ) / 366
      ∧ (Gamma 0 + Gamma (2 / 5)) / 2 - Gamma ((0 + 2 / 5) / 2)
          = (100489 : ℝ) / 249978 := by
  norm_num [Gamma]

/-- Same-Phi finite box as a list: pairs `(s, A)`,
`8 ≤ s ≤ 25`, `0 ≤ A ≤ s`. -/
def boxList : List (ℕ × ℕ) :=
  (List.range 18).flatMap (fun i =>
    (List.range (9 + i)).map (fun A => (8 + i, A)))

set_option maxRecDepth 8192 in
theorem box_card : boxList.length = 315 := by decide

/-- Rational cost for decidable finite counts. -/
def costQ (s A : ℕ) : ℚ := 25 * A - 549 / 100 * s

/-- Integer-scaled cost: `100 * costQ`, for decidable counts.
`costQ s A ≤ 0 ↔ costZ s A ≤ 0` and
`costQ s A ≤ -283 / 50 ↔ costZ s A ≤ -566`. -/
def costZ (s A : ℕ) : ℤ := 2500 * A - 549 * s

set_option maxRecDepth 8192 in
theorem box_cost_nonpos_card :
    (boxList.filter (fun p => costZ p.1 p.2 ≤ 0)).length = 74 := by
  unfold boxList costZ
  decide

set_option maxRecDepth 8192 in
theorem box_cost_saving_card :
    (boxList.filter (fun p => costZ p.1 p.2 ≤ -566)).length = 70 := by
  unfold boxList costZ
  decide

/-- Maximal feasible `A` per `s = 8, …, 25`:
`1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,5,5,5`. -/
def maxA (s : ℕ) : ℕ :=
  [1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5].getD (s - 8) 0

theorem box_maxA :
    ∀ s : ℕ, s ∈ Finset.Icc 8 25 →
      cost s (maxA s) ≤ 0 ∧ 0 < cost s (maxA s + 1) := by
  intro s hs
  simp only [Finset.mem_Icc] at hs
  obtain ⟨h1, h2⟩ := hs
  interval_cases s <;> norm_num [cost, maxA]

/-- Plateau saving: `R - 283 / 50 = 4113 / 200`. -/
theorem plateau_bound :
    (1049 : ℝ) / 40 - 283 / 50 = 4113 / 200 := by norm_num

theorem plateau_cost_le {c phi_m phi_land : ℝ}
    (h : c + phi_land - phi_m ≤ 0)
    (hdiff : phi_m - phi_land ≤ 4113 / 200) :
    c ≤ 4113 / 200 := by linarith

/-- Separate minima are lossy: joint minimum `5`, separate sum `-10`. -/
theorem separate_minima_example :
    min (-5 + 10 : ℝ) (10 + -5) = 5
      ∧ min (-5 : ℝ) 10 + min 10 (-5) = -10 := by
  norm_num

/-- Separate lower bounds are valid pointwise but need not be tight. -/
theorem separate_lower_bound {f g : ℕ → ℝ} {a b : ℝ} (n : ℕ)
    (ha : a ≤ f n) (hb : b ≤ g n) :
    a + b ≤ f n + g n := by linarith

end CollatzConjecture.CycleExactAlgebra
