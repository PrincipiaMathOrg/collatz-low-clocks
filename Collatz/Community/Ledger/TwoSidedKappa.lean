import Collatz.Community.Ledger.MaximalOccupation

/-!
# Two-sided predecessor-density bound (upper-lawk §1, critic-130 §1)

Prepared for the Principia Collatz project (@DreamingOfClouds, lean-58).
Write `λ = scale = log(4/3)/2`, `H(y) = traceValue y = y · rootValue y`, and
`κ_N(y) = y · frac_N(Arrive y)` (the scaled proportion of starts in `[1,N]` whose
`T`-orbit hits `y`). From the landed `maximal_visit`, `compare_hits` and
`initial_first_limit` of `MaximalOccupation`:

* `kappa_upper`: `∃ B > 0`, for every `3 ∤ y` and **every** `N`,
  `λ · κ_N(y) ≤ B · y · hitTrace y ≤ B · H(y)` (periodic `y` included).
* `kappa_lower_eventually` / `kappa_lower_liminf`: for every `y > 0`,
  `liminf_N λ · κ_N(y) ≥ y · hitTrace y`, with no density hypothesis.
* `kappa_two_sided`: at a non-periodic unit `y > 0` (`¬ Arrive y (T y)`),
  `H(y) ≤ liminf λκ_N(y) ≤ limsup λκ_N(y) ≤ B · H(y)`,
  i.e. `λ⁻¹H ≤ κ_ ≤ κ̄ ≤ (B/λ)H`. `B` is the (ineffective) constant of `maximal_visit`.

No assertion of either open Collatz step.
-/

namespace CollatzConjecture.Ceiling.TwoSidedKappa
open Finset Filter Topology TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
  UniformFirstWeight MaximalOccupation
open scoped Classical

/-- The scaled predecessor proportion `κ_N(y) = y · frac_N(Arrive y)`. -/
noncomputable def kappaN (y N : ℕ) : ℝ := (y:ℝ) * positiveStartsFraction (Arrive y) N

lemma lapGap_le_one (y : ℕ) : lapGap y ≤ 1 := by
  have e : lapGap y = 1 - factor y * firstWeight y (T y) := rfl
  rw [e]
  have := mul_nonneg (factor_pos y).le (first_range y (T y)).1
  linarith

lemma hitTrace_le_root (y : ℕ) : hitTrace y ≤ rootValue y := by
  have e : hitTrace y = lapGap y * rootValue y := rfl
  rw [e]
  nlinarith [lapGap_le_one y, root_nonneg y]

lemma frac_nonneg (P : ℕ → Prop) (N : ℕ) : 0 ≤ positiveStartsFraction P N := by
  have e : positiveStartsFraction P N =
      (((range N).filter fun j => P (j + 1)).card : ℝ) / N := rfl
  rw [e]; positivity

lemma frac_le_one (P : ℕ → Prop) (N : ℕ) : positiveStartsFraction P N ≤ 1 := by
  have e : positiveStartsFraction P N =
      (((range N).filter fun j => P (j + 1)).card : ℝ) / N := rfl
  rw [e]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_filter_le _ _).trans (card_range N).le

/-- **Upper half, every `N`.** -/
theorem kappa_upper : ∃ B : ℝ, 0 < B ∧ ∀ y : ℕ, ¬3 ∣ y → ∀ N : ℕ,
    scale * kappaN y N ≤ B * ((y:ℝ) * hitTrace y) ∧
    B * ((y:ℝ) * hitTrace y) ≤ B * traceValue y := by
  obtain ⟨B, B0, h⟩ := maximal_visit
  refine ⟨B, B0, fun y u N => ⟨?_, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_left (h y u N) (Nat.cast_nonneg y)
    have e : scale * kappaN y N = (y:ℝ) * (scale * positiveStartsFraction (Arrive y) N) := by
      unfold kappaN; ring
    rw [e]; linarith
  · have e : traceValue y = rootValue y * y := rfl
    rw [e]
    have := mul_le_mul_of_nonneg_left (hitTrace_le_root y) (Nat.cast_nonneg y)
    nlinarith

/-- **Lower half, eventually in `N`, no density hypothesis.** -/
theorem kappa_lower_eventually {y : ℕ} (l : 0 < y) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ N in atTop, (y:ℝ) * hitTrace y - ε ≤ scale * kappaN y N := by
  obtain ⟨c, c0, c1, hc⟩ := first_product
  have b : ProductFloor c := ⟨c0, c1, hc⟩
  have t := ((initial_first_limit l).const_mul (y:ℝ))
  have yp : (0:ℝ) < y := by exact_mod_cast l
  have ev := (t.eventually (lt_mem_nhds (show (y:ℝ) * hitTrace y - ε < (y:ℝ) * hitTrace y
    by linarith)))
  filter_upwards [ev] with N hN
  have up := (compare_hits b y N).2
  have : (y:ℝ) * (scale * initialMean N (firstWeight y)) ≤
      (y:ℝ) * (scale * positiveStartsFraction (Arrive y) N) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left up scale_pos.le) yp.le
  have e2 : scale * kappaN y N = (y:ℝ) * (scale * positiveStartsFraction (Arrive y) N) := by
    unfold kappaN; ring
  rw [e2]; linarith

lemma bdd_below (y : ℕ) : IsBoundedUnder (· ≥ ·) atTop (fun N => scale * kappaN y N) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun N =>
    mul_nonneg scale_pos.le (mul_nonneg (Nat.cast_nonneg y) (frac_nonneg _ N)))⟩

lemma bdd_above (y : ℕ) : IsBoundedUnder (· ≤ ·) atTop (fun N => scale * kappaN y N) :=
  ⟨scale * y, eventually_map.mpr (Eventually.of_forall fun N =>
    mul_le_mul_of_nonneg_left (by
      unfold kappaN
      nlinarith [frac_le_one (Arrive y) N, (Nat.cast_nonneg y : (0:ℝ) ≤ y)]) scale_pos.le)⟩

/-- **Lower half, liminf form.** -/
theorem kappa_lower_liminf {y : ℕ} (l : 0 < y) :
    (y:ℝ) * hitTrace y ≤ liminf (fun N => scale * kappaN y N) atTop := by
  refine le_of_forall_pos_lt_add fun ε e => ?_
  have h := kappa_lower_eventually l (half_pos e)
  have : (y:ℝ) * hitTrace y - ε/2 ≤ liminf (fun N => scale * kappaN y N) atTop :=
    le_liminf_of_le (bdd_above y).isCoboundedUnder_ge h
  linarith

/-- **Two-sided bound** `λ⁻¹H ≤ κ_ ≤ κ̄ ≤ (B/λ)H` at non-periodic units, in the form
`H ≤ liminf λκ_N ≤ limsup λκ_N ≤ B·H`. -/
theorem kappa_two_sided : ∃ B : ℝ, 0 < B ∧ ∀ y : ℕ, 0 < y → ¬3 ∣ y → ¬Arrive y (T y) →
    traceValue y ≤ liminf (fun N => scale * kappaN y N) atTop ∧
    liminf (fun N => scale * kappaN y N) atTop ≤ limsup (fun N => scale * kappaN y N) atTop ∧
    limsup (fun N => scale * kappaN y N) atTop ≤ B * traceValue y := by
  obtain ⟨B, B0, h⟩ := kappa_upper
  refine ⟨B, B0, fun y l u v => ⟨?_, liminf_le_limsup (bdd_above y) (bdd_below y), ?_⟩⟩
  · have e : (y:ℝ) * hitTrace y = traceValue y := by
      have e1 : hitTrace y = lapGap y * rootValue y := rfl
      have e2 : traceValue y = rootValue y * y := rfl
      rw [e1, e2, away_gap v]; ring
    rw [← e]; exact kappa_lower_liminf l
  · exact limsup_le_of_le (bdd_below y).isCoboundedUnder_le
      (Eventually.of_forall fun N => ((h y u N).1.trans (h y u N).2))

end CollatzConjecture.Ceiling.TwoSidedKappa

#print axioms CollatzConjecture.Ceiling.TwoSidedKappa.kappa_upper
#print axioms CollatzConjecture.Ceiling.TwoSidedKappa.kappa_lower_eventually
#print axioms CollatzConjecture.Ceiling.TwoSidedKappa.kappa_lower_liminf
#print axioms CollatzConjecture.Ceiling.TwoSidedKappa.kappa_two_sided
