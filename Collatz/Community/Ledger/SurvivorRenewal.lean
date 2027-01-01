import Mathlib
import Collatz.Community.Ledger.TiltedRenewal

/-!
# Survivor renewal: the tilted moment restricted to dyadic survivors

survivor-moment.md §3.1. Fix `H`. A start `m ∈ [H, 2H)` *survives to time `t`* if
`H ≤ T^i m` for every `i ≤ t` (`Surv`, the all-`i` form of lean-62/lean-69; `T = shortcutStep`).
`S H t` is the Finset of survivors and `E H t` the **exit set**
`{m ∈ S H t : T^t m even, T^t m < 2H}`.

* `step_set`: `S H (t+1) = S H t \ E H t` (an odd step from `x ≥ H` stays `≥ H`; an even step
  `x ↦ x/2` stays `≥ H` iff `x ≥ 2H`).
* `survivor_renewal` (exact): with `w = w_q` (`TiltedSurvivalBound.w`), for every real `q`,
  `∑_{S_{t+1}} w(t+1) = (2-2q) ∑_{S_t} w(t) + (4q-2) ∑_{S_t, T^t m odd} w(t) - (2-2q) ∑_{E_t} w(t)`.
* `survivor_renewal_exit_free` (exact): `∑_{S_{t+1}} w(t+1) = 2q ∑_{S_t, odd} w(t)
  + (2-2q) ∑_{S_t, T^t m even, T^t m ≥ 2H} w(t)`.
* `survivor_renewal_le`: for `0 < q < 1`, `∑_{S_{t+1}} w(t+1) ≤ ∑_{S_t} w(t) · (1 + (4q-2)δ^S_t)`,
  `δ^S_t := delta q (S H t) t` (lean-69's `delta` over the *moving* set `S_t`).
* `survivor_telescope`: `s ≤ t ⇒ ∑_{S_t} w(t) ≤ ∑_{S_s} w(s) · ∏_{u∈[s,t)} (1 + (4q-2)δ^S_u)`.
* `survivor_dyadic`: `H = 2^K`, `K ≤ t` ⇒ `∑_{S_t} w(t) ≤ 2^K ∏_{u∈[K,t)} (1 + (4q-2)δ^S_u)`.
* `survivor_min_weight`: `t ≤ 2H` ⇒ `#S_t · c₀ 2^{γt} ≤ ∑_{S_t} w_p(t)` (lean-62's minimum-weight
  step, summed over survivors only).
* `survivor_survival_renewal`: `H = 2^K`, `K ≤ t ≤ 2·2^K` ⇒
  `#S_t · c₀ 2^{γt} ≤ 2^K ∏_{u∈[K,t)} (1 + (4p-2)δ^S_u)`; `survivor_survival_renewal_logb`: if
  `∑_{u∈[K,t)} log₂(1 + (4p-2)δ^S_u) ≤ εK` then `#S_t · c₀ 2^{γt} ≤ 2^{K+εK}`.

Convention: `delta q ∅ t = 0/0 - 1/2 = -1/2`, so on an empty survivor set the factor is `2-2q > 0`;
every factor is positive for `0 < q < 1` (`factor_pos'`), and nothing needs `S_u ≠ ∅`.
-/

namespace CollatzConjecture.SurvivorRenewal

open CollatzConjecture Finset CollatzConjecture.TiltedSurvivalBound CollatzConjecture.TiltedRenewal

/-- `m` survives to time `t` above the floor `H`: `H ≤ T^i m` for all `i ≤ t`. -/
def Surv (H t m : ℕ) : Prop := ∀ i ≤ t, H ≤ shortcutStep^[i] m

/-- Survivors in `[H, 2H)` to time `t` (same filter as `tilted_survival_bound`). -/
def S (H t : ℕ) : Finset ℕ :=
  (Ico H (2 * H)).filter (fun m => ∀ i ≤ t, H ≤ shortcutStep^[i] m)

/-- Exit set at time `t`: survivors whose `t`-th iterate is even and `< 2H`. -/
def E (H t : ℕ) : Finset ℕ :=
  (S H t).filter (fun m => shortcutStep^[t] m % 2 = 0 ∧ shortcutStep^[t] m < 2 * H)

theorem mem_S {H t m : ℕ} : m ∈ S H t ↔ m ∈ Ico H (2 * H) ∧ Surv H t m := by
  rw [S, mem_filter]; rfl

theorem E_subset (H t : ℕ) : E H t ⊆ S H t := filter_subset _ _

/-- From `x ≥ H`, one shortcut step stays `≥ H` iff not (`x` even and `x < 2H`). -/
theorem step_ge_iff {H x : ℕ} (hx : H ≤ x) :
    H ≤ shortcutStep x ↔ ¬ (x % 2 = 0 ∧ x < 2 * H) := by
  unfold shortcutStep
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have he : Even x := Nat.even_iff.mpr h
    simp only [he, ↓reduceIte, h, true_and, not_lt]
    omega
  · have he : ¬ Even x := by rw [Nat.not_even_iff_odd]; exact Nat.odd_iff.mpr h
    simp only [he, ↓reduceIte, h, one_ne_zero, false_and, not_false_eq_true, iff_true]
    omega

theorem surv_succ_iff {H t m : ℕ} :
    Surv H (t + 1) m ↔ Surv H t m ∧ H ≤ shortcutStep^[t + 1] m := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h (t + 1) le_rfl⟩
  · rintro ⟨h, h'⟩ i hi
    rcases Nat.lt_or_ge i (t + 1) with hi' | hi'
    · exact h i (by omega)
    · rw [show i = t + 1 by omega]; exact h'

/-- **Step lemma:** `S_{t+1} = S_t \ E_t`. -/
theorem step_set (H t : ℕ) : S H (t + 1) = S H t \ E H t := by
  ext m
  rw [mem_sdiff, E, mem_filter, mem_S, mem_S, surv_succ_iff]
  constructor
  · rintro ⟨hm, hs, h1⟩
    refine ⟨⟨hm, hs⟩, fun ⟨_, hx⟩ => ?_⟩
    rw [Function.iterate_succ_apply', step_ge_iff (hs t le_rfl)] at h1
    exact h1 hx
  · rintro ⟨⟨hm, hs⟩, hx⟩
    refine ⟨hm, hs, ?_⟩
    rw [Function.iterate_succ_apply', step_ge_iff (hs t le_rfl)]
    exact fun h => hx ⟨⟨hm, hs⟩, h⟩

/-- On the exit set the step is even: `w(t+1) = (2-2q) w(t)`. -/
theorem sum_E_succ (q : ℝ) (H t : ℕ) :
    ∑ m ∈ E H t, w q (t + 1) m = (2 - 2 * q) * ∑ m ∈ E H t, w q t m := by
  rw [mul_sum]
  refine sum_congr rfl (fun m hm => ?_)
  rw [E, mem_filter] at hm
  rw [w_succ]; split_ifs <;> first | (exfalso; omega) | ring

/-- **Survivor renewal (exact).** -/
theorem survivor_renewal (q : ℝ) (H t : ℕ) :
    ∑ m ∈ S H (t + 1), w q (t + 1) m =
      (2 - 2 * q) * ∑ m ∈ S H t, w q t m +
      (4 * q - 2) * ∑ m ∈ (S H t).filter (fun m => shortcutStep^[t] m % 2 = 1), w q t m -
      (2 - 2 * q) * ∑ m ∈ E H t, w q t m := by
  rw [step_set, sum_sdiff_eq_sub (E_subset H t), sum_w_succ, sum_E_succ]

/-- **Survivor renewal, exit-free form (exact).** -/
theorem survivor_renewal_exit_free (q : ℝ) (H t : ℕ) :
    ∑ m ∈ S H (t + 1), w q (t + 1) m =
      2 * q * ∑ m ∈ (S H t).filter (fun m => shortcutStep^[t] m % 2 = 1), w q t m +
      (2 - 2 * q) * ∑ m ∈ (S H t).filter
        (fun m => shortcutStep^[t] m % 2 = 0 ∧ 2 * H ≤ shortcutStep^[t] m), w q t m := by
  have e : S H (t + 1) = (S H t).filter (fun m => shortcutStep^[t] m % 2 = 1) ∪
      (S H t).filter (fun m => shortcutStep^[t] m % 2 = 0 ∧ 2 * H ≤ shortcutStep^[t] m) := by
    rw [step_set, E, ← filter_or, sdiff_eq_filter]
    apply filter_congr
    intro m hm
    rw [mem_filter]
    simp only [hm, true_and]
    omega
  have hd : Disjoint ((S H t).filter (fun m => shortcutStep^[t] m % 2 = 1))
      ((S H t).filter (fun m => shortcutStep^[t] m % 2 = 0 ∧ 2 * H ≤ shortcutStep^[t] m)) := by
    rw [disjoint_filter]; intro m _ h1 h2; omega
  rw [e, sum_union hd, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl (fun m hm => ?_)
    rw [mem_filter] at hm
    rw [w_succ]; split_ifs <;> first | (exfalso; omega) | ring
  · refine sum_congr rfl (fun m hm => ?_)
    rw [mem_filter] at hm
    rw [w_succ]; split_ifs <;> first | (exfalso; omega) | ring

/-- Every renewal factor is positive for `0 < q < 1`, for any finite set (including `∅`). -/
theorem factor_pos' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (T : Finset ℕ) (t : ℕ) :
    0 < 1 + (4 * q - 2) * delta q T t := by
  rcases T.eq_empty_or_nonempty with h | h
  · subst h; simp [delta]; linarith
  · exact factor_pos hq0 hq1 h t

/-- **Survivor renewal inequality** (exit term dropped). -/
theorem survivor_renewal_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (H t : ℕ) :
    ∑ m ∈ S H (t + 1), w q (t + 1) m ≤
      (∑ m ∈ S H t, w q t m) * (1 + (4 * q - 2) * delta q (S H t) t) := by
  have h1 : ∑ m ∈ S H (t + 1), w q (t + 1) m ≤ ∑ m ∈ S H t, w q (t + 1) m := by
    rw [step_set]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun m _ _ => w_nonneg hq0.le hq1 _ _)
  refine h1.trans (le_of_eq ?_)
  rcases (S H t).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · exact sum_w_succ_delta q _ t (sum_w_pos hq0 hq1 h t).ne'

/-- **Telescoped survivor bound** over the moving sets `S_u`. -/
theorem survivor_telescope {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (H : ℕ) {s t : ℕ}
    (hst : s ≤ t) :
    ∑ m ∈ S H t, w q t m ≤
      (∑ m ∈ S H s, w q s m) * ∏ u ∈ Ico s t, (1 + (4 * q - 2) * delta q (S H u) u) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    rw [prod_Ico_succ_top hst, ← mul_assoc]
    exact (survivor_renewal_le hq0 hq1 H t).trans
      (mul_le_mul_of_nonneg_right ih (factor_pos' hq0 hq1 _ t).le)

theorem S_subset (H t : ℕ) : S H t ⊆ Ico H (2 * H) := filter_subset _ _

/-- **Dyadic survivor renewal:** `H = 2^K`, `K ≤ t` ⇒
`∑_{S_t} w(t) ≤ 2^K ∏_{u∈[K,t)} (1 + (4q-2)δ^S_u)`. -/
theorem survivor_dyadic {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {K t : ℕ} (hKt : K ≤ t) :
    ∑ m ∈ S (2 ^ K) t, w q t m ≤
      2 ^ K * ∏ u ∈ Ico K t, (1 + (4 * q - 2) * delta q (S (2 ^ K) u) u) := by
  refine (survivor_telescope hq0 hq1 _ hKt).trans
    (mul_le_mul_of_nonneg_right ?_ (prod_nonneg (fun u _ => (factor_pos' hq0 hq1 _ u).le)))
  calc ∑ m ∈ S (2 ^ K) K, w q K m ≤ ∑ m ∈ Ico (2 ^ K) (2 * 2 ^ K), w q K m :=
        sum_le_sum_of_subset_of_nonneg (S_subset _ _) (fun m _ _ => w_nonneg hq0.le hq1 _ _)
    _ = 2 ^ K := by rw [show 2 * 2 ^ K = 2 ^ (K + 1) by ring, terras_sum hq1 le_rfl]

/-- **Survivor-restricted minimum weight** (`q = p`, `t ≤ 2H`): `#S_t · c₀ 2^{γt} ≤ ∑_{S_t} w_p(t)`. -/
theorem survivor_min_weight {H t : ℕ} (ht : t ≤ 2 * H) :
    ((S H t).card : ℝ) * (c0 * (2 : ℝ) ^ (gamma * t)) ≤ ∑ m ∈ S H t, w p t m := by
  rw [← min_weight_eq]
  have hq1 := p_lt_one
  have hq := half_le_p
  have h1q : 0 < 1 - p := by linarith
  have hr : 1 ≤ p / (1 - p) := by rw [le_div_iff₀ h1q]; linarith
  have hb : 0 ≤ (2 - 2 * p) ^ t := pow_nonneg (by linarith) t
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro m hm
  rw [S, mem_filter, mem_Ico] at hm
  have hl := odd_count_lower hm.1.2 hm.2 ht
  have hj : ((t : ℝ) - 2) * Real.log 2 / Real.log 3 ≤ (shortcutOddCount t m : ℝ) := by
    rw [div_le_iff₀ hlog3]; exact hl.le
  rw [w_eq hq1, ← Real.rpow_natCast (p / (1 - p))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hj) hb

/-- **Survivor corollary:** `H = 2^K`, `K ≤ t ≤ 2·2^K` ⇒
`#S_t · c₀ 2^{γt} ≤ 2^K ∏_{u∈[K,t)} (1 + (4p-2)δ^S_u)`. -/
theorem survivor_survival_renewal {K t : ℕ} (hKt : K ≤ t) (ht : t ≤ 2 * 2 ^ K) :
    ((S (2 ^ K) t).card : ℝ) * (c0 * (2 : ℝ) ^ (gamma * t)) ≤
      2 ^ K * ∏ u ∈ Ico K t, (1 + (4 * p - 2) * delta p (S (2 ^ K) u) u) :=
  (survivor_min_weight ht).trans (survivor_dyadic p_pos p_lt_one hKt)

/-- **Survivor corollary (log₂ form):** `∑_{u∈[K,t)} log₂(1+(4p-2)δ^S_u) ≤ εK` gives
`#S_t · c₀ 2^{γt} ≤ 2^{K+εK}`. -/
theorem survivor_survival_renewal_logb {K t : ℕ} {ε : ℝ} (hKt : K ≤ t) (ht : t ≤ 2 * 2 ^ K)
    (hε : ∑ u ∈ Ico K t, Real.logb 2 (1 + (4 * p - 2) * delta p (S (2 ^ K) u) u) ≤ ε * K) :
    ((S (2 ^ K) t).card : ℝ) * (c0 * (2 : ℝ) ^ (gamma * t)) ≤ (2 : ℝ) ^ ((K : ℝ) + ε * K) := by
  have hprod : ∏ u ∈ Ico K t, (1 + (4 * p - 2) * delta p (S (2 ^ K) u) u) =
      (2 : ℝ) ^ (∑ u ∈ Ico K t, Real.logb 2 (1 + (4 * p - 2) * delta p (S (2 ^ K) u) u)) := by
    rw [Real.rpow_sum_of_pos (by norm_num)]
    refine prod_congr rfl (fun u _ => ?_)
    rw [Real.rpow_logb (by norm_num) (by norm_num) (factor_pos' p_pos p_lt_one _ u)]
  refine (survivor_survival_renewal hKt ht).trans ?_
  rw [hprod, Real.rpow_add (by norm_num), Real.rpow_natCast]
  gcongr
  · norm_num

end CollatzConjecture.SurvivorRenewal

#print axioms CollatzConjecture.SurvivorRenewal.step_set
#print axioms CollatzConjecture.SurvivorRenewal.survivor_renewal
#print axioms CollatzConjecture.SurvivorRenewal.survivor_renewal_exit_free
#print axioms CollatzConjecture.SurvivorRenewal.survivor_telescope
#print axioms CollatzConjecture.SurvivorRenewal.survivor_survival_renewal
#print axioms CollatzConjecture.SurvivorRenewal.survivor_survival_renewal_logb
