import Collatz.Community.Ledger.AffineCriterion

/-!
# Affine criterion at `(27t+1, 54t+1)`: power-saving disagreement

Corollary of `collatz_of_affine_rare_orientation` (`AffineCriterion`) at the pair
`⟨27,1⟩`, `⟨54,1⟩` (normalizations `⟨27,1⟩ ≠ ⟨81,2⟩`): a power saving
`E(X) = O(X^(1-ε))` in the disagreement count implies both open steps.
-/

namespace CollatzConjecture.AffineCriterion

open Filter Topology Real

theorem s27_54_log_power_vs_power (ε : ℝ) (hε : 0 < ε) (C : ℝ) (B : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      C * (((2 ^ (k + 1) : ℕ) : ℝ)) ^ (1 - ε) ≤
        (2 : ℝ) ^ k / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ B := by
  have h := isLittleO_log_rpow_rpow_atTop (B : ℝ) hε
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = |C| * (2 : ℝ) ^ (1 - ε) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hc : (0 : ℝ) < 1 / (K + 1) := by positivity
  have h1 := h.bound hc
  have h2 : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  have h3 := h1.and h2
  have ht : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    have := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
    simpa using this
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (ht.eventually h3)
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨hb, hx⟩ := hk₀ k hk
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = ((2 ^ k : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hxdef] at hb hx ⊢
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have hx2 : (2 : ℝ) ^ k = x := by rw [hxdef]; push_cast; rfl
  have hnat : (((2 ^ (k + 1) : ℕ)) : ℝ) = 2 * x := by rw [hxdef]; push_cast; ring
  rw [hnat, Real.mul_rpow (by norm_num) hx0.le, hx2]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_natCast] at hb
  rw [le_div_iff₀ (pow_pos hL B)]
  have hxx : x ^ (1 - ε) * x ^ ε = x := by
    rw [← Real.rpow_add hx0]; simp
  have hp1 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - ε) * x ^ (1 - ε) := by positivity
  have hp2 : (0 : ℝ) ≤ (Real.log x) ^ B := by positivity
  calc C * ((2 : ℝ) ^ (1 - ε) * x ^ (1 - ε)) * (Real.log x) ^ B
      ≤ |C| * ((2 : ℝ) ^ (1 - ε) * x ^ (1 - ε)) * (Real.log x) ^ B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hp1) hp2
    _ = K * x ^ (1 - ε) * (Real.log x) ^ B := by rw [hKdef]; ring
    _ ≤ K * x ^ (1 - ε) * (1 / (K + 1) * x ^ ε) := by
        apply mul_le_mul_of_nonneg_left hb
        have : (0 : ℝ) ≤ x ^ (1 - ε) := Real.rpow_nonneg hx0.le _
        positivity
    _ = K / (K + 1) * (x ^ (1 - ε) * x ^ ε) := by ring
    _ = K / (K + 1) * x := by rw [hxx]
    _ ≤ x := by
        have : K / (K + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        nlinarith

private theorem s27_54_true_iff (n : ℕ) : reachesOneBool n = true ↔ ReachesOne n := by
  classical
  unfold reachesOneBool
  simp

private theorem s27_54_false_iff (n : ℕ) : reachesOneBool n = false ↔ ¬ReachesOne n := by
  classical
  unfold reachesOneBool
  simp

private theorem s27_54_evalP (n : ℕ) :
    (AffineForm.mk 27 1 (by decide)).evalNat n = 27 * n + 1 := by
  unfold AffineForm.evalNat AffineForm.eval
  norm_cast

private theorem s27_54_evalQ (n : ℕ) :
    (AffineForm.mk 54 1 (by decide)).evalNat n = 54 * n + 1 := by
  unfold AffineForm.evalNat AffineForm.eval
  norm_cast

private theorem s27_54_norm_ne :
    (AffineForm.mk 27 1 (by decide)).norm ≠ (AffineForm.mk 54 1 (by decide)).norm := by
  have hs : (AffineForm.mk 54 1 (by decide)).stepEven (by decide) =
      AffineForm.mk 81 2 (by decide) := by
    decide +kernel
  have hQ : (AffineForm.mk 54 1 (by decide)).norm = AffineForm.mk 81 2 (by decide) := by
    unfold AffineForm.norm
    rw [dif_pos (by decide), hs]
    exact AffineForm.norm_of_odd (by decide)
  rw [AffineForm.norm_of_odd (by decide), hQ]
  intro h
  have := congrArg AffineForm.a h
  simp at this

open Classical in
/-- A power-saving bound on the (one-sided) disagreement count between
`27t+1` and `54t+1` implies both open steps. -/
theorem collatz_of_disagreement_27_54_power (ε : ℝ) (hε : 0 < ε) (C : ℝ)
    (hE : ∀ X : ℕ, (((Finset.Icc 1 X).filter (fun t =>
        (ReachesOne (27 * t + 1) ↔ ¬ ReachesOne (54 * t + 1)))).card : ℝ) ≤
          C * (X : ℝ) ^ (1 - ε)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  classical
  obtain ⟨B, hB, _⟩ := collatz_of_affine_rare_orientation _ _ s27_54_norm_ne
  apply hB
  obtain ⟨k₀, hk₀⟩ := s27_54_log_power_vs_power ε hε C B
  refine ⟨max k₀ 2, le_max_right _ _, fun k hk => ?_⟩
  have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hsub : (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun n =>
        reachesOneBool ((AffineForm.mk 27 1 (by decide)).evalNat n) = true ∧
        reachesOneBool ((AffineForm.mk 54 1 (by decide)).evalNat n) = false) ⊆
      (Finset.Icc 1 (2 ^ (k + 1))).filter (fun t =>
        (ReachesOne (27 * t + 1) ↔ ¬ ReachesOne (54 * t + 1))) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨h1, h2⟩, hp, hq⟩ := hn
    rw [s27_54_evalP, s27_54_true_iff] at hp
    rw [s27_54_evalQ, s27_54_false_iff] at hq
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpw : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨fun _ => hq, fun _ => hp⟩⟩
  have hcard := Finset.card_le_card hsub
  have h1 : (orientCount reachesOneBool (AffineForm.mk 27 1 (by decide))
      (AffineForm.mk 54 1 (by decide)) true false (2 ^ k) : ℝ) ≤
      C * (((2 ^ (k + 1) : ℕ)) : ℝ) ^ (1 - ε) :=
    le_trans (by unfold orientCount; exact_mod_cast hcard) (hE (2 ^ (k + 1)))
  exact le_trans h1 (by simpa using hk₀ k hk0)

#print axioms collatz_of_disagreement_27_54_power

end CollatzConjecture.AffineCriterion
