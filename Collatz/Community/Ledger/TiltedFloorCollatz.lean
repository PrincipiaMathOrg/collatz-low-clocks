import Mathlib
import Collatz.Community.Ledger.TiltedSurvivalBound
import Collatz.Community.Ledger.CycleHeightGap
import Collatz.Ledger.MazurPredecessorDensity

/-!
# Prop KL′: a tilted-moment bound plus a finite verification implies Collatz

Shortcut map `T`, `J = shortcutOddCount t m`, `p = log 2 / log 3`, and the landed tilted weight
`w p t m = (2p)^J (2-2p)^(t-J)` (`TiltedSurvivalBound.w`).  `R t K = 2^{-K} ∑_{m ∈ [2^K,2^{K+1})} w p t m`.

* `alpha = log₃ (p/(1-p))` (≈ 0.4881); `alpha_nonneg`.
* `log_two_sub_add_alpha`: `log (2-2p) + α log 2 = γ log 2`, i.e. `w = 2^{γt} (3^J/2^t)^α`.
* `gammaFloor H = γ - α log₂ (1 + 1/(3H))`: the rate `γ′` for the verification floor `H`.
* `floor_weight` (floor count, any floor `H ≥ 1`): if `H ≤ T^i m` for all `i ≤ t` and `m > 0`, then
  `γ′ t log 2 + α (log H - log m) ≤ log (w p t m)`, i.e. `w ≥ 2^{γ′ t} (H/m)^α`.
* `block_card_mul_exp_le`: under `LowConverges H`, the starts in `[2^K, 2^{K+1})` that reach a
  target `a` not reaching `1` number at most `(∑ w) · exp (-(γ′ t log 2 + α (log H - (K+1) log 2)))`.
* `block_small`: if moreover `R_{⌊λK⌋}(K) ≤ 2^{εK}` eventually, `0 ≤ λ`, `α < γ′λ - ε`, then
  for every `η > 0` those block counts are eventually `≤ η 2^K`.
* `not_density_of_block_small`: a set of lower density `c > 0` (count form) cannot have dyadic
  block counts `≤ η 2^K` eventually for every `η > 0`.
* **`collatz_of_tilted_moment`** (Prop KL′, chat 68443534, critic-220/221): with the verification
  bound `H ≥ 1` as a parameter (`CycleHeightGap.LowConverges H`), `0 ≤ λ`, `α < gammaFloor H · λ - ε`
  and `R_{⌊λK⌋}(K) ≤ 2^{εK}` for all large `K`, every `n > 0` reaches `1`.
  Mazur's theorem enters through the landed `positiveUnitPredecessorMass_fromMazur`.
-/

namespace CollatzConjecture.TiltedFloorCollatz

open CollatzConjecture Finset
open CollatzConjecture.TiltedSurvivalBound (w p gamma growth w_eq p_pos p_lt_one half_le_p)

/-- `α = log₃ (p/(1-p))`. -/
noncomputable def alpha : ℝ := Real.log (p / (1 - p)) / Real.log 3

/-- `γ′ = γ - α log₂ (1 + 1/(3H))`. -/
noncomputable def gammaFloor (H : ℕ) : ℝ :=
  gamma - alpha * Real.logb 2 (1 + 1 / (3 * (H : ℝ)))

/-- The tilted moment `R_t(K) = 2^{-K} ∑_{m ∈ [2^K,2^{K+1})} w_p(t,m)`. -/
noncomputable def R (t K : ℕ) : ℝ :=
  (∑ m ∈ Ico (2 ^ K) (2 ^ (K + 1)), w p t m) / 2 ^ K

theorem one_le_ratio : 1 ≤ p / (1 - p) := by
  have h1 : 0 < 1 - p := by linarith [p_lt_one]
  rw [le_div_iff₀ h1]; linarith [half_le_p]

theorem alpha_nonneg : 0 ≤ alpha :=
  div_nonneg (Real.log_nonneg one_le_ratio) (Real.log_pos (by norm_num)).le

theorem alpha_mul_log_three : alpha * Real.log 3 = Real.log (p / (1 - p)) := by
  have : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [alpha]; field_simp

/-- `log (2-2p) + α log 2 = γ log 2`. -/
theorem log_two_sub_add_alpha :
    Real.log (2 - 2 * p) + alpha * Real.log 2 = gamma * Real.log 2 := by
  have hp := p_pos
  have hp1 : 0 < 1 - p := by linarith [p_lt_one]
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have ha : alpha * Real.log 2 = Real.log (p / (1 - p)) * p := by
    rw [alpha, p]; field_simp
  rw [ha, show (2 : ℝ) - 2 * p = 2 * (1 - p) by ring, Real.log_mul (by norm_num) hp1.ne',
    Real.log_div hp.ne' hp1.ne', gamma]
  field_simp
  ring

theorem w_pos (t m : ℕ) : 0 < w p t m := by
  unfold w
  have h1 : 0 < 2 - 2 * p := by linarith [p_lt_one]
  have h2 : 0 < 2 * p := by linarith [p_pos]
  positivity

/-- **Floor count.** If `H ≤ T^i m` for every `i ≤ t`, then `w_p(t,m) ≥ 2^{γ′ t} (H/m)^α`,
in log form. -/
theorem floor_weight {H t m : ℕ} (hH : 1 ≤ H) (hm : 0 < m)
    (hs : ∀ i ≤ t, H ≤ shortcutStep^[i] m) :
    gammaFloor H * t * Real.log 2 + alpha * (Real.log H - Real.log m) ≤
      Real.log (w p t m) := by
  have g := growth H t m (fun i hi => hs i hi.le)
  have hT := hs t le_rfl
  set J := shortcutOddCount t m with hJ
  have hJt : (J : ℝ) ≤ t := by exact_mod_cast shortcutOddCount_le t m
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  -- H^J 2^t H ≤ (3H+1)^J m
  have hN : H ^ J * 2 ^ t * H ≤ (3 * H + 1) ^ J * m :=
    (Nat.mul_le_mul_left _ hT).trans g
  have hR : (H : ℝ) ^ J * 2 ^ t * H ≤ (3 * H + 1) ^ J * m := by exact_mod_cast hN
  set u : ℝ := 1 + 1 / (3 * (H : ℝ)) with hu
  have hu1 : 1 ≤ u := by rw [hu]; have : 0 ≤ 1 / (3 * (H : ℝ)) := by positivity
                         linarith
  have hu0 : 0 < u := by linarith
  have h3H : (3 * (H : ℝ) + 1) = 3 * H * u := by rw [hu]; field_simp
  have hl := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) hHr.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_mul (by positivity) hmr.ne', Real.log_pow, h3H,
    Real.log_mul (by positivity) hu0.ne', Real.log_mul (by norm_num) hHr.ne'] at hl
  -- hl : J log H + t log 2 + log H ≤ J (log 3 + log H + log u) + log m
  have key : (t : ℝ) * Real.log 2 + Real.log H - Real.log m ≤
      J * (Real.log 3 + Real.log u) := by nlinarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hα := alpha_nonneg
  have k2 := mul_le_mul_of_nonneg_left key hα
  have k3 : alpha * (J * Real.log u) ≤ alpha * (t * Real.log u) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJt hlu) hα
  have hlogb : Real.logb 2 u * Real.log 2 = Real.log u := by
    rw [Real.logb]; field_simp
  have hw : Real.log (w p t m) = t * Real.log (2 - 2 * p) + J * Real.log (p / (1 - p)) := by
    have h1 : 0 < 2 - 2 * p := by linarith [p_lt_one]
    have h2 : 0 < p / (1 - p) := lt_of_lt_of_le one_pos one_le_ratio
    rw [w_eq p_lt_one, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
  have hid := log_two_sub_add_alpha
  have ha3 := alpha_mul_log_three
  rw [hw, gammaFloor, ← hu]
  have e1 : (gamma - alpha * Real.logb 2 u) * t * Real.log 2 =
      t * (gamma * Real.log 2) - alpha * t * (Real.logb 2 u * Real.log 2) := by ring
  rw [e1, hlogb, ← hid, ← ha3]
  nlinarith

/-- Iterates of a start that reaches a non-`1`-reaching target stay above the verified range. -/
theorem floor_of_bad {H a n : ℕ} (hlow : CycleHeightGap.LowConverges H) (hn : 0 < n)
    (hreach : reachesTarget a n) (hbad : ¬ReachesOne a) (i : ℕ) :
    H ≤ shortcutStep^[i] n := by
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate i n
  rw [← hj]
  have hnbad : ¬ReachesOne n := by
    obtain ⟨k, hk⟩ := hreach
    intro h
    exact hbad (hk ▸ (reachesOne_iff_iterate k n).mpr h)
  have hjbad : ¬ReachesOne (collatzStep^[j] n) := fun h =>
    hnbad ((reachesOne_iff_iterate j n).mp h)
  exact (CycleHeightGap.bad_start_gt hlow (iterate_collatzStep_pos hn j) hjbad).le

/-- **Block count.** Starts in `[2^K, 2^{K+1})` reaching a bad target, times the floor weight
`exp (γ′ t log 2 + α (log H - (K+1) log 2))`, are at most `∑ w`. -/
theorem block_card_mul_exp_le {H a : ℕ} (hH : 1 ≤ H) (hlow : CycleHeightGap.LowConverges H)
    (hbad : ¬ReachesOne a) [DecidablePred fun n => 0 < n ∧ reachesTarget a n] (t K : ℕ) :
    (((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => 0 < n ∧ reachesTarget a n).card : ℝ) *
        Real.exp (gammaFloor H * t * Real.log 2 +
          alpha * (Real.log H - (K + 1) * Real.log 2)) ≤
      ∑ m ∈ Ico (2 ^ K) (2 ^ (K + 1)), w p t m := by
  set S := (Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => 0 < n ∧ reachesTarget a n
  calc (S.card : ℝ) * Real.exp (gammaFloor H * t * Real.log 2 +
          alpha * (Real.log H - (K + 1) * Real.log 2))
        = ∑ m ∈ S, Real.exp (gammaFloor H * t * Real.log 2 +
          alpha * (Real.log H - (K + 1) * Real.log 2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ S, w p t m := by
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
    _ ≤ ∑ m ∈ Ico (2 ^ K) (2 ^ (K + 1)), w p t m :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun m _ _ => (w_pos t m).le)

/-- **Small blocks.** Under the tilted-moment hypothesis with `α < γ′λ - ε`, the bad-basin
block counts are eventually `≤ η 2^K`, for every `η > 0`. -/
theorem block_small {H a : ℕ} (hH : 1 ≤ H) (hlow : CycleHeightGap.LowConverges H)
    (hbad : ¬ReachesOne a) [DecidablePred fun n => 0 < n ∧ reachesTarget a n]
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < gammaFloor H * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K))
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
  -- g t ≥ g λ K - |g|
  have hgt : g * lam * K - |g| ≤ g * t := by
    have h1 : |(t : ℝ) - lam * K| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : -|g * ((t : ℝ) - lam * K)| ≤ g * ((t : ℝ) - lam * K) := neg_abs_le _
    rw [abs_mul] at h2
    have h3 : |g| * |(t : ℝ) - lam * K| ≤ |g| := by
      have := abs_nonneg g; nlinarith
    nlinarith
  set B := g * t * Real.log 2 + alpha * (Real.log H - (K + 1) * Real.log 2)
  have hcard := block_card_mul_exp_le (a := a) hH hlow hbad t K
  have hsum : ∑ m ∈ Ico (2 ^ K) (2 ^ (K + 1)), w p t m ≤
      Real.exp (ε * K * Real.log 2) * 2 ^ K := by
    have := hK₀ K hKK₀
    rw [R, div_le_iff₀ (by positivity), Real.rpow_def_of_pos (by norm_num)] at this
    rwa [mul_comm (Real.log 2)] at this
  -- exponent bound: ε K log 2 - B ≤ log η
  have hexp : ε * K * Real.log 2 - B ≤ Real.log η := by
    have hα := alpha_nonneg
    have hlH : -|Real.log H| ≤ Real.log H := neg_abs_le _
    have hlη : -|Real.log η| ≤ Real.log η := neg_abs_le _
    have e1 : |Real.log H| / Real.log 2 * Real.log 2 = |Real.log H| := by field_simp
    have e2 : |Real.log η| / Real.log 2 * Real.log 2 = |Real.log η| := by field_simp
    -- divide-free form: (ε K - g t - α + α K) log 2 - α log H ≤ log η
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
      -- α ≤ 1, so α |log H| ≤ |log H|
      have hα1 : alpha ≤ 1 := by
        rw [alpha, div_le_one (Real.log_pos (by norm_num))]
        apply Real.log_le_log (lt_of_lt_of_le one_pos one_le_ratio)
        have hp1 : 0 < 1 - p := by linarith [p_lt_one]
        have hp3 : p ≤ 3 * (1 - p) := by
          -- p ≤ 3/4 since 4 log 2 ≤ 3 log 3 (16 ≤ 27)
          have : 4 * Real.log 2 ≤ 3 * Real.log 3 := by
            have h := Real.log_le_log (by norm_num : (0:ℝ) < 2 ^ 4)
              (by norm_num : (2:ℝ) ^ 4 ≤ 3 ^ 3)
            rw [Real.log_pow, Real.log_pow] at h
            push_cast at h
            exact h
          have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
          have : p ≤ 3 / 4 := by
            rw [p, div_le_iff₀ hl3]; linarith
          linarith
        rw [div_le_iff₀ hp1]; linarith
      have h6 : alpha * |Real.log H| ≤ |Real.log H| :=
        mul_le_of_le_one_left (abs_nonneg _) hα1
      nlinarith
    have : ε * K * Real.log 2 - B =
        (ε * K - g * t + alpha * K + alpha) * Real.log 2 - alpha * Real.log H := by
      simp only [B]; ring
    rw [this]; exact hmain
  have hEB : Real.exp (ε * K * Real.log 2) ≤ η * Real.exp B := by
    have := Real.exp_le_exp.mpr hexp
    rw [Real.exp_log hη, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at this
    exact this
  have hBpos := Real.exp_pos B
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have := hcard.trans hsum
  -- card · e^B ≤ e^{εK log 2} 2^K ≤ η e^B 2^K
  have h' : (((Ico (2 ^ K) (2 ^ (K + 1))).filter fun n => 0 < n ∧ reachesTarget a n).card : ℝ) *
      Real.exp B ≤ (η * 2 ^ K) * Real.exp B := by
    calc _ ≤ Real.exp (ε * K * Real.log 2) * 2 ^ K := this
      _ ≤ η * Real.exp B * 2 ^ K := mul_le_mul_of_nonneg_right hEB h2K.le
      _ = (η * 2 ^ K) * Real.exp B := by ring
  exact le_of_mul_le_mul_right h' hBpos

/-- Counting below `2^(K+1)` splits off the top dyadic block. -/
theorem count_two_pow_succ (P : ℕ → Prop) [DecidablePred P] (K : ℕ) :
    Nat.count P (2 ^ (K + 1)) =
      Nat.count P (2 ^ K) + ((Ico (2 ^ K) (2 ^ (K + 1))).filter P).card := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, range_eq_Ico,
    range_eq_Ico, ← Ico_union_Ico_eq_Ico (Nat.zero_le (2 ^ K))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)), filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _))]

/-- **Density versus small blocks.** A set with count `≥ c X` (`c > 0`) for all large `X` cannot
have every dyadic block count eventually `≤ η 2^K` for every `η > 0`. -/
theorem not_density_of_block_small (P : ℕ → Prop) [DecidablePred P]
    (hc : ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, c * (X : ℝ) ≤ (Nat.count P X : ℝ))
    (hsmall : ∀ η : ℝ, 0 < η → ∃ K₁ : ℕ, ∀ K ≥ K₁,
      (((Ico (2 ^ K) (2 ^ (K + 1))).filter P).card : ℝ) ≤ η * 2 ^ K) : False := by
  obtain ⟨c, hc0, X₀, hX⟩ := hc
  obtain ⟨K₁, hK₁⟩ := hsmall (c / 2) (by positivity)
  have hind : ∀ K ≥ K₁, (Nat.count P (2 ^ K) : ℝ) ≤ 2 ^ K₁ + c / 2 * 2 ^ K := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      have : Nat.count P (2 ^ K₁) ≤ 2 ^ K₁ := Nat.count_le P
      have : (Nat.count P (2 ^ K₁) : ℝ) ≤ 2 ^ K₁ := by exact_mod_cast this
      have : 0 ≤ c / 2 * (2 : ℝ) ^ K₁ := by positivity
      linarith
    | succ K hK ih =>
      rw [count_two_pow_succ, Nat.cast_add]
      have := hK₁ K hK
      rw [pow_succ (2 : ℝ) K]
      linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * 2 ^ K₁ / c) (by norm_num : (1 : ℝ) < 2)
  set K := max n (max K₁ X₀)
  have hKn : (2 : ℝ) ^ n ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have hKX : X₀ ≤ 2 ^ K := by
    have : X₀ ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    exact this.trans (Nat.lt_two_pow_self).le
  have h1 := hX (2 ^ K) hKX
  have h2 := hind K (le_trans (le_max_left _ _) (le_max_right _ _))
  push_cast at h1
  have h3 : 2 * 2 ^ K₁ < c * 2 ^ K := by
    rw [div_lt_iff₀ hc0] at hn; nlinarith
  nlinarith

/-- **Prop KL′.** Let `H ≥ 1` be a verification bound (every `0 < n ≤ H` reaches `1`), and
`γ′ = gammaFloor H = γ - α log₂ (1 + 1/(3H))`.  If `0 ≤ λ`, `α < γ′λ - ε`, and
`R_{⌊λK⌋}(K) ≤ 2^{εK}` for all large `K`, then every positive integer reaches `1`. -/
theorem collatz_of_tilted_moment {H : ℕ} (hH : 1 ≤ H) (hlow : CycleHeightGap.LowConverges H)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < gammaFloor H * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K)) :
    ∀ n : ℕ, 0 < n → ReachesOne n := by
  intro n hn
  by_contra hbad
  obtain ⟨a, ha, h3, -, hbada⟩ := exists_bad_unit_of_not_reachesOne hn hbad
  have hc := (positiveUnitPredecessorCountBelow_iff_mass.mpr
    positiveUnitPredecessorMass_fromMazur) a ha h3
  unfold predecessorCountBelow at hc
  exact @not_density_of_block_small _ (fun n => Classical.propDecidable _) hc
    (fun η hη => @block_small H a hH hlow hbada (fun n => Classical.propDecidable _) lam ε
      hlam hgap hR η hη)

/-- The same with the literal hypothesis "every `0 < n ≤ H` reaches `1`". -/
theorem collatz_of_tilted_moment' {H : ℕ} (hH : 1 ≤ H)
    (hlow : ∀ n : ℕ, 0 < n → n ≤ H → ReachesOne n)
    {lam ε : ℝ} (hlam : 0 ≤ lam) (hgap : alpha < gammaFloor H * lam - ε)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (ε * K)) :
    ∀ n : ℕ, 0 < n → ReachesOne n :=
  collatz_of_tilted_moment hH hlow hlam hgap hR

#print axioms floor_weight
#print axioms block_small
#print axioms collatz_of_tilted_moment

end CollatzConjecture.TiltedFloorCollatz
