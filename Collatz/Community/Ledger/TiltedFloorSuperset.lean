import Mathlib
import Collatz.Community.Ledger.TiltedFloorCollatz

/-!
# Prop KL′ with the moment taken over any superset of the bad set

`TiltedFloorCollatz.block_card_mul_exp_le` uses `floor_weight` only on the bad set
`{n ∈ [2^K, 2^{K+1}) : 0 < n, n reaches a}` and then widens to the whole octave
(critic-450, item 4(c)).  Here the widening is to an arbitrary finite set `S`.

* `block_card_mul_exp_le_of_superset`: for any `Finset S` containing the bad set,
  `card · exp (γ′ t log 2 + α (log H - (K+1) log 2)) ≤ ∑_{m ∈ S} w p t m`.
* `RS S t K = 2^{-K} ∑_{m ∈ S t K} w p t m` for a family `S : ℕ → ℕ → Finset ℕ`.
* `block_small_of_superset`, **`collatz_of_tilted_moment_of_superset`**: Prop KL′ with
  `R` replaced by `RS S`, for any family with
  `m ∈ [2^K, 2^{K+1}), 0 < m, ¬ReachesOne m → m ∈ S t K`.
* `floorSet H t K = {m ∈ [2^K, 2^{K+1}) : H ≤ T^i m for all i ≤ t}` (absolute-floor set),
  `RFloor H = RS (floorSet H)`, and **`collatz_of_tilted_moment_floorSet`**: Prop KL′ with the
  moment restricted to the absolute-floor set.
-/

namespace CollatzConjecture.TiltedFloorSuperset

open CollatzConjecture Finset
open CollatzConjecture.TiltedSurvivalBound (w p gamma p_pos p_lt_one half_le_p)
open CollatzConjecture.TiltedFloorCollatz (alpha gammaFloor alpha_nonneg w_pos floor_weight
  floor_of_bad one_le_ratio not_density_of_block_small)

/-- **Block count over a superset.** If `S` contains every start in `[2^K, 2^{K+1})` reaching
a bad target `a`, then the count times the floor weight is at most `∑_{m ∈ S} w`. -/
theorem block_card_mul_exp_le_of_superset {H a : ℕ} (hH : 1 ≤ H)
    (hlow : CycleHeightGap.LowConverges H)
    (hbad : ¬ReachesOne a) [DecidablePred fun n => 0 < n ∧ reachesTarget a n] (t K : ℕ)
    (S : Finset ℕ)
    (hS : (Ico (2 ^ K) (2 ^ (K + 1))).filter (fun n => 0 < n ∧ reachesTarget a n) ⊆ S) :
    (((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => 0 < n ∧ reachesTarget a n).card : ℝ) *
        Real.exp (gammaFloor H * t * Real.log 2 +
          alpha * (Real.log H - (K + 1) * Real.log 2)) ≤
      ∑ m ∈ S, w p t m := by
  set B := (Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => 0 < n ∧ reachesTarget a n
  calc (B.card : ℝ) * Real.exp (gammaFloor H * t * Real.log 2 +
          alpha * (Real.log H - (K + 1) * Real.log 2))
        = ∑ m ∈ B, Real.exp (gammaFloor H * t * Real.log 2 +
          alpha * (Real.log H - (K + 1) * Real.log 2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ B, w p t m := by
        apply sum_le_sum
        intro m hm
        rw [mem_filter, mem_Ico] at hm
        obtain ⟨⟨_, hm2⟩, hm0, hreach⟩ := hm
        have hf := floor_weight (t := t) hH hm0 (fun i _ => floor_of_bad hlow hm0 hreach hbad i)
        have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
        have hlm : Real.log m ≤ (K + 1) * Real.log 2 := by
          have : (m : ℝ) ≤ 2 ^ (K + 1) := by exact_mod_cast hm2.le
          have := Real.log_le_log hmr this
          rw [Real.log_pow] at this; push_cast at this; linarith
        have hα := alpha_nonneg
        rw [← Real.exp_log (w_pos t m)]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hlm hα]
    _ ≤ ∑ m ∈ S, w p t m :=
        sum_le_sum_of_subset_of_nonneg hS (fun m _ _ => (w_pos t m).le)

/-- The tilted moment over a family of finite sets: `RS S t K = 2^{-K} ∑_{m ∈ S t K} w_p(t,m)`. -/
noncomputable def RS (S : ℕ → ℕ → Finset ℕ) (t K : ℕ) : ℝ :=
  (∑ m ∈ S t K, w p t m) / 2 ^ K

/-- Superset condition: `S t K` contains every non-convergent start of the octave. -/
def ContainsBad (S : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ t K m : ℕ, m ∈ Ico (2 ^ K) (2 ^ (K + 1)) → 0 < m → ¬ReachesOne m → m ∈ S t K

theorem not_reachesOne_of_reaches {a n : ℕ} (hreach : reachesTarget a n)
    (hbad : ¬ReachesOne a) : ¬ReachesOne n := by
  obtain ⟨k, hk⟩ := hreach
  intro h
  exact hbad (hk ▸ (reachesOne_iff_iterate k n).mpr h)

theorem filter_subset_of_containsBad {S : ℕ → ℕ → Finset ℕ} (hS : ContainsBad S) {a : ℕ}
    (hbad : ¬ReachesOne a) [DecidablePred fun n => 0 < n ∧ reachesTarget a n] (t K : ℕ) :
    (Ico (2 ^ K) (2 ^ (K + 1))).filter (fun n => 0 < n ∧ reachesTarget a n) ⊆ S t K := by
  intro m hm
  rw [mem_filter] at hm
  exact hS t K m hm.1 hm.2.1 (not_reachesOne_of_reaches hm.2.2 hbad)

theorem alpha_le_one : alpha ≤ 1 := by
  rw [TiltedFloorCollatz.alpha, div_le_one (Real.log_pos (by norm_num))]
  apply Real.log_le_log (lt_of_lt_of_le one_pos one_le_ratio)
  have hp1 : 0 < 1 - p := by linarith [p_lt_one]
  have hp3 : p ≤ 3 * (1 - p) := by
    have : 4 * Real.log 2 ≤ 3 * Real.log 3 := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 2 ^ 4)
        (by norm_num : (2:ℝ) ^ 4 ≤ 3 ^ 3)
      rw [Real.log_pow, Real.log_pow] at h
      push_cast at h
      exact h
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have : p ≤ 3 / 4 := by
      rw [show p = Real.log 2 / Real.log 3 from rfl, div_le_iff₀ hl3]; linarith
    linarith
  rw [div_le_iff₀ hp1]; linarith

/-- **Small blocks over a superset family.** -/
theorem block_small_of_superset {H a : ℕ} (hH : 1 ≤ H) (hlow : CycleHeightGap.LowConverges H)
    (hbad : ¬ReachesOne a) [DecidablePred fun n => 0 < n ∧ reachesTarget a n]
    {S : ℕ → ℕ → Finset ℕ} (hS : ContainsBad S)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < gammaFloor H * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, RS S ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K))
    {η : ℝ} (hη : 0 < η) :
    ∃ K₁ : ℕ, ∀ K ≥ K₁,
      (((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => 0 < n ∧ reachesTarget a n).card : ℝ) ≤
        η * 2 ^ K := by
  obtain ⟨K₀, hK₀⟩ := hR
  set g := gammaFloor H
  set δ := g * lam - ε - alpha with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C := |g| + alpha + |Real.log H| / Real.log 2 + |Real.log η| / Real.log 2 with hC
  refine ⟨max K₀ ⌈C / δ⌉₊, fun K hK => ?_⟩
  have hKK₀ : K₀ ≤ K := le_of_max_le_left hK
  have hKC : C / δ ≤ K := (Nat.ceil_le.mp (le_of_max_le_right hK))
  have hCK : C ≤ δ * K := by rwa [div_le_iff₀ hδ0, mul_comm] at hKC
  set t := ⌊lam * K⌋₊
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have ht1 : (t : ℝ) ≤ lam * K := Nat.floor_le (mul_nonneg hlam hK0)
  have ht2 : lam * K < t + 1 := Nat.lt_floor_add_one _
  have hgt : g * lam * K - |g| ≤ g * t := by
    have h1 : |(t : ℝ) - lam * K| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : -|g * ((t : ℝ) - lam * K)| ≤ g * ((t : ℝ) - lam * K) := neg_abs_le _
    rw [abs_mul] at h2
    have h3 : |g| * |(t : ℝ) - lam * K| ≤ |g| := by
      have := abs_nonneg g; nlinarith
    nlinarith
  set B := g * t * Real.log 2 + alpha * (Real.log H - (K + 1) * Real.log 2)
  have hcard := block_card_mul_exp_le_of_superset (a := a) hH hlow hbad t K (S t K)
    (filter_subset_of_containsBad hS hbad t K)
  have hsum : ∑ m ∈ S t K, w p t m ≤ Real.exp (ε * K * Real.log 2) * 2 ^ K := by
    have := hK₀ K hKK₀
    rw [RS, div_le_iff₀ (by positivity), Real.rpow_def_of_pos (by norm_num)] at this
    rwa [mul_comm (Real.log 2)] at this
  have hexp : ε * K * Real.log 2 - B ≤ Real.log η := by
    have hα := alpha_nonneg
    have hlH : -|Real.log H| ≤ Real.log H := neg_abs_le _
    have hlη : -|Real.log η| ≤ Real.log η := neg_abs_le _
    have e1 : |Real.log H| / Real.log 2 * Real.log 2 = |Real.log H| := by field_simp
    have e2 : |Real.log η| / Real.log 2 * Real.log 2 = |Real.log η| := by field_simp
    have hmain : (ε * K - g * t + alpha * K + alpha) * Real.log 2 - alpha * Real.log H ≤
        Real.log η := by
      have h1 : ε * K - g * t + alpha * K ≤ -δ * K + |g| := by rw [hδ]; nlinarith
      have h2 : (ε * K - g * t + alpha * K + alpha) * Real.log 2 ≤
          (-δ * K + |g| + alpha) * Real.log 2 := by nlinarith
      have h3 : (-δ * K + |g| + alpha) * Real.log 2 ≤
          (-C + |g| + alpha) * Real.log 2 := by nlinarith
      have h4 : (-C + |g| + alpha) * Real.log 2 =
          -(|Real.log H| / Real.log 2 * Real.log 2) -
            |Real.log η| / Real.log 2 * Real.log 2 := by rw [hC]; ring
      rw [e1, e2] at h4
      have h5 : -alpha * Real.log H ≤ alpha * |Real.log H| := by
        have := neg_abs_le (Real.log H); have := le_abs_self (Real.log H); nlinarith
      have h6 : alpha * |Real.log H| ≤ |Real.log H| :=
        mul_le_of_le_one_left (abs_nonneg _) alpha_le_one
      nlinarith
    have : ε * K * Real.log 2 - B =
        (ε * K - g * t + alpha * K + alpha) * Real.log 2 - alpha * Real.log H := by
      rw [show B = g * t * Real.log 2 + alpha * (Real.log H - (K + 1) * Real.log 2) from rfl]
      ring
    rw [this]; exact hmain
  have hEB : Real.exp (ε * K * Real.log 2) ≤ η * Real.exp B := by
    have := Real.exp_le_exp.mpr hexp
    rw [Real.exp_log hη, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at this
    exact this
  have hBpos := Real.exp_pos B
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have := hcard.trans hsum
  have h' : (((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => 0 < n ∧ reachesTarget a n).card : ℝ) *
      Real.exp B ≤ (η * 2 ^ K) * Real.exp B := by
    calc _ ≤ Real.exp (ε * K * Real.log 2) * 2 ^ K := this
      _ ≤ η * Real.exp B * 2 ^ K := mul_le_mul_of_nonneg_right hEB h2K.le
      _ = (η * 2 ^ K) * Real.exp B := by ring
  exact le_of_mul_le_mul_right h' hBpos

/-- **Prop KL′ over a superset family.** Let `H ≥ 1` be a verification bound and
`S : ℕ → ℕ → Finset ℕ` a family with `S t K ⊇ {m ∈ [2^K, 2^{K+1}) : 0 < m, ¬ReachesOne m}`.
If `0 ≤ λ`, `α < γ′λ - ε`, and `RS S ⌊λK⌋ K ≤ 2^{εK}` for all large `K`, then every positive
integer reaches `1`. -/
theorem collatz_of_tilted_moment_of_superset {H : ℕ} (hH : 1 ≤ H)
    (hlow : CycleHeightGap.LowConverges H)
    {S : ℕ → ℕ → Finset ℕ} (hS : ContainsBad S)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < gammaFloor H * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, RS S ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K)) :
    ∀ n : ℕ, 0 < n → ReachesOne n := by
  intro n hn
  by_contra hbad
  obtain ⟨a, ha, h3, -, hbada⟩ := exists_bad_unit_of_not_reachesOne hn hbad
  have hc := (positiveUnitPredecessorCountBelow_iff_mass.mpr
    positiveUnitPredecessorMass_fromMazur) a ha h3
  unfold predecessorCountBelow at hc
  exact @not_density_of_block_small _ (fun n => Classical.propDecidable _) hc
    (fun η hη => @block_small_of_superset H a hH hlow hbada (fun n => Classical.propDecidable _)
      S hS lam ε hlam hgap hR η hη)

/-- The absolute-floor set `{m ∈ [2^K, 2^{K+1}) : H ≤ T^i m for all i ≤ t}`. -/
noncomputable def floorSet (H t K : ℕ) : Finset ℕ := by
  classical
  exact (Ico (2 ^ K) (2 ^ (K + 1))).filter fun m => ∀ i ≤ t, H ≤ shortcutStep^[i] m

theorem mem_floorSet {H t K m : ℕ} :
    m ∈ floorSet H t K ↔
      m ∈ Ico (2 ^ K) (2 ^ (K + 1)) ∧ ∀ i ≤ t, H ≤ shortcutStep^[i] m := by
  classical
  unfold floorSet
  exact mem_filter

/-- The tilted moment over the absolute-floor set. -/
noncomputable def RFloor (H t K : ℕ) : ℝ := RS (floorSet H) t K

theorem containsBad_floorSet {H : ℕ} (hlow : CycleHeightGap.LowConverges H) :
    ContainsBad (floorSet H) := by
  intro t K m hm hm0 hbad
  exact mem_floorSet.mpr ⟨hm, fun i _ => floor_of_bad hlow hm0 ⟨0, rfl⟩ hbad i⟩

/-- **Prop KL′ with the absolute-floor moment.** Let `H ≥ 1` be a verification bound
(`LowConverges H`).  If `0 ≤ λ`, `α < gammaFloor H · λ - ε`, and
`RFloor H ⌊λK⌋ K = 2^{-K} ∑_{m ∈ [2^K,2^{K+1}), H ≤ T^i m ∀ i ≤ ⌊λK⌋} w_p(⌊λK⌋, m) ≤ 2^{εK}`
for all large `K`, then every positive integer reaches `1`. -/
theorem collatz_of_tilted_moment_floorSet {H : ℕ} (hH : 1 ≤ H)
    (hlow : CycleHeightGap.LowConverges H)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < gammaFloor H * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, RFloor H ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K)) :
    ∀ n : ℕ, 0 < n → ReachesOne n :=
  collatz_of_tilted_moment_of_superset hH hlow (containsBad_floorSet hlow) hlam hgap hR

/-- The full-octave `R` is the case `S t K = [2^K, 2^{K+1})`. -/
theorem RS_Ico (t K : ℕ) :
    RS (fun _ K => Ico (2 ^ K) (2 ^ (K + 1))) t K = TiltedFloorCollatz.R t K := rfl

#print axioms block_card_mul_exp_le_of_superset
#print axioms collatz_of_tilted_moment_of_superset
#print axioms collatz_of_tilted_moment_floorSet

end CollatzConjecture.TiltedFloorSuperset
