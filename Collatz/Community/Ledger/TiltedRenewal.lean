import Mathlib
import Collatz.Community.Ledger.TiltedSurvivalBound

/-!
# Tilted renewal: thmZ.md Thm OB as an exact finite identity

With `w_q(t,m) = (2q)^{J_t(m)} (2-2q)^{t-J_t(m)}` (`TiltedSurvivalBound.w`, `J = shortcutOddCount`):

* `w_succ`: `w_q(t+1,m) = w_q(t,m) · (2q or 2-2q)` according to the parity of `T^t m`.
* `sum_w_succ` (**Thm OB, division-free**): for every finite set `S` of naturals and every real `q`,
  `∑_{m∈S} w_q(t+1,m) = (2-2q) ∑_{m∈S} w_q(t,m) + (4q-2) ∑_{m∈S, T^t m odd} w_q(t,m)`.
* `sum_w_succ_delta`: with `δ_t := (∑_{odd} w_q(t))/(∑ w_q(t)) - 1/2` (`delta`), if `∑ w_q(t) ≠ 0`,
  `∑ w_q(t+1) = ∑ w_q(t) · (1 + (4q-2) δ_t)`.
* `sum_w_telescope` / `sum_w_eq_card_mul_prod`: if every partial sum is nonzero,
  `∑ w_q(t) = ∑ w_q(s) · ∏_{u∈[s,t)} (1+(4q-2)δ_u)` and `∑ w_q(t) = |S| · ∏_{u<t} (1+(4q-2)δ_u)`
  (`R_t = ∏_{u<t}(1+βδ_u)`); for `0 < q < 1` and `S ≠ ∅` the nonvanishing is automatic
  (`sum_w_pos`) and every factor is positive (`factor_pos`).
* `dyadic_renewal`: for `K ≤ t`, `0<q<1`, `∑_{[2^K,2^{K+1})} w_q(t) = 2^K ∏_{u∈[K,t)} (1+(4q-2)δ_u)`
  (Terras makes `δ_u` irrelevant for `u < K`).
* Corollaries at `q = p = log 2/log 3`, `H = 2^K`, `K ≤ t ≤ 2^{K+1}`:
  - `survival_renewal`: `#Surv · c₀ 2^{γt} ≤ 2^K ∏_{u∈[K,t)} (1+(4p-2)δ_u)`;
  - `survival_renewal_logb`: if `∑_{u∈[K,t)} log₂(1+(4p-2)δ_u) ≤ εK` then
    `#Surv · c₀ 2^{γt} ≤ 2^{K+εK}`, and `survival_renewal_logb'`: `#Surv ≤ c₀⁻¹ 2^{K-γt+εK}`;
  - `survival_renewal_exp`: `#Surv · c₀ 2^{γt} ≤ 2^K exp((4p-2) ∑_{u∈[K,t)} δ_u)`.
-/

namespace CollatzConjecture.TiltedRenewal

open CollatzConjecture Finset CollatzConjecture.TiltedSurvivalBound

/-- One step of the weight: multiply by `2q` on an odd step, by `2-2q` on an even one. -/
theorem w_succ (q : ℝ) (t m : ℕ) :
    w q (t + 1) m = w q t m *
      (if shortcutStep^[t] m % 2 = 1 then 2 * q else 2 - 2 * q) := by
  have hJ := shortcutOddCount_le t m
  unfold w
  rw [shortcutOddCount_succ_last]
  generalize shortcutOddCount t m = J at hJ ⊢
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[t] m) with h | h
  · simp only [h, zero_ne_one, ↓reduceIte, add_zero]
    rw [show t + 1 - J = (t - J) + 1 by omega, pow_succ]
    ring
  · simp only [h, ↓reduceIte]
    rw [show t + 1 - (J + 1) = t - J by omega, pow_succ]
    ring

theorem w_succ' (q : ℝ) (t m : ℕ) :
    w q (t + 1) m = (2 - 2 * q) * w q t m +
      (4 * q - 2) * (if shortcutStep^[t] m % 2 = 1 then w q t m else 0) := by
  rw [w_succ]
  split_ifs <;> ring

/-- **Thm OB (exact, division-free).** -/
theorem sum_w_succ (q : ℝ) (S : Finset ℕ) (t : ℕ) :
    ∑ m ∈ S, w q (t + 1) m = (2 - 2 * q) * ∑ m ∈ S, w q t m +
      (4 * q - 2) * ∑ m ∈ S.filter (fun m => shortcutStep^[t] m % 2 = 1), w q t m := by
  simp_rw [w_succ', sum_add_distrib, ← mul_sum, sum_filter]

/-- The one-bit bias `δ_t = P_{w_q(t)}(T^t m odd) - 1/2` over `S`. -/
noncomputable def delta (q : ℝ) (S : Finset ℕ) (t : ℕ) : ℝ :=
  (∑ m ∈ S.filter (fun m => shortcutStep^[t] m % 2 = 1), w q t m) / (∑ m ∈ S, w q t m) - 1 / 2

/-- **Thm OB, ratio form:** `∑ w(t+1) = ∑ w(t) · (1 + (4q-2) δ_t)`. -/
theorem sum_w_succ_delta (q : ℝ) (S : Finset ℕ) (t : ℕ) (h : ∑ m ∈ S, w q t m ≠ 0) :
    ∑ m ∈ S, w q (t + 1) m = (∑ m ∈ S, w q t m) * (1 + (4 * q - 2) * delta q S t) := by
  rw [sum_w_succ, delta]
  field_simp
  ring

theorem w_zero (q : ℝ) (m : ℕ) : w q 0 m = 1 := by
  unfold w
  rw [show shortcutOddCount 0 m = 0 from rfl]
  simp

theorem sum_w_zero (q : ℝ) (S : Finset ℕ) : ∑ m ∈ S, w q 0 m = S.card := by
  simp [w_zero]

theorem w_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t m : ℕ) : 0 < w q t m := by
  unfold w
  have : 0 < 2 - 2 * q := by linarith
  positivity

theorem sum_w_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {S : Finset ℕ} (hS : S.Nonempty)
    (t : ℕ) : 0 < ∑ m ∈ S, w q t m :=
  sum_pos (fun m _ => w_pos hq0 hq1 t m) hS

/-- Each renewal factor is positive when `0 < q < 1` and `S ≠ ∅`. -/
theorem factor_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {S : Finset ℕ} (hS : S.Nonempty)
    (t : ℕ) : 0 < 1 + (4 * q - 2) * delta q S t := by
  have hA := sum_w_pos hq0 hq1 hS t
  have hB := sum_w_pos hq0 hq1 hS (t + 1)
  rw [sum_w_succ_delta q S t hA.ne'] at hB
  exact (mul_pos_iff_of_pos_left hA).mp hB

/-- **Telescoped renewal** from time `s` to time `t`. -/
theorem sum_w_telescope (q : ℝ) (S : Finset ℕ) {s t : ℕ} (hst : s ≤ t)
    (h : ∀ u ∈ Ico s t, ∑ m ∈ S, w q u m ≠ 0) :
    ∑ m ∈ S, w q t m =
      (∑ m ∈ S, w q s m) * ∏ u ∈ Ico s t, (1 + (4 * q - 2) * delta q S u) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    rw [prod_Ico_succ_top hst, ← mul_assoc,
      ← ih (fun u hu => h u (by rw [mem_Ico] at hu ⊢; omega)),
      sum_w_succ_delta q S t (h t (by rw [mem_Ico]; omega))]

/-- **`R_t = ∏_{u<t} (1 + (4q-2) δ_u)`**: `∑_{m∈S} w_q(t,m) = |S| ∏_{u<t} (1+(4q-2)δ_u)`. -/
theorem sum_w_eq_card_mul_prod (q : ℝ) (S : Finset ℕ) (t : ℕ)
    (h : ∀ u < t, ∑ m ∈ S, w q u m ≠ 0) :
    ∑ m ∈ S, w q t m = S.card * ∏ u ∈ range t, (1 + (4 * q - 2) * delta q S u) := by
  rw [range_eq_Ico, sum_w_telescope q S (Nat.zero_le t)
    (fun u hu => h u (by rw [mem_Ico] at hu; omega)), sum_w_zero]

/-- Same, with the nonvanishing automatic for `0 < q < 1`. -/
theorem sum_w_eq_card_mul_prod' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {S : Finset ℕ}
    (hS : S.Nonempty) (t : ℕ) :
    ∑ m ∈ S, w q t m = S.card * ∏ u ∈ range t, (1 + (4 * q - 2) * delta q S u) :=
  sum_w_eq_card_mul_prod q S t (fun u _ => (sum_w_pos hq0 hq1 hS u).ne')

/-- **Dyadic renewal:** for `K ≤ t`,
`∑_{[2^K,2^{K+1})} w_q(t) = 2^K ∏_{u∈[K,t)} (1+(4q-2)δ_u)`. -/
theorem dyadic_renewal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {K t : ℕ} (hKt : K ≤ t) :
    ∑ m ∈ Ico (2 ^ K) (2 ^ (K + 1)), w q t m =
      2 ^ K * ∏ u ∈ Ico K t,
        (1 + (4 * q - 2) * delta q (Ico (2 ^ K) (2 ^ (K + 1))) u) := by
  have hS : (Ico (2 ^ K) (2 ^ (K + 1))).Nonempty :=
    nonempty_Ico.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self K))
  rw [sum_w_telescope q _ hKt (fun u _ => (sum_w_pos hq0 hq1 hS u).ne'),
    terras_sum hq1 le_rfl]

/-- **Survival bound via renewal** (`q = p`, `H = 2^K`, `K ≤ t ≤ 2^{K+1}`). -/
theorem survival_renewal {K t : ℕ} (hKt : K ≤ t) (ht : t ≤ 2 * 2 ^ K) :
    (((Ico (2 ^ K) (2 * 2 ^ K)).filter
        (fun m => ∀ i ≤ t, 2 ^ K ≤ shortcutStep^[i] m)).card : ℝ) *
        (c0 * (2 : ℝ) ^ (gamma * t)) ≤
      2 ^ K * ∏ u ∈ Ico K t,
        (1 + (4 * p - 2) * delta p (Ico (2 ^ K) (2 ^ (K + 1))) u) := by
  have h := tilted_survival_bound_gamma ht
  rw [show 2 * 2 ^ K = 2 ^ (K + 1) by ring, dyadic_renewal p_pos p_lt_one hKt] at h
  rwa [show 2 * 2 ^ K = 2 ^ (K + 1) by ring]

/-- **Corollary (log₂ form):** `∑_{u∈[K,t)} log₂(1+(4p-2)δ_u) ≤ εK` gives
`#Surv · c₀ 2^{γt} ≤ 2^{K+εK}`. -/
theorem survival_renewal_logb {K t : ℕ} {ε : ℝ} (hKt : K ≤ t) (ht : t ≤ 2 * 2 ^ K)
    (hε : ∑ u ∈ Ico K t,
        Real.logb 2 (1 + (4 * p - 2) * delta p (Ico (2 ^ K) (2 ^ (K + 1))) u) ≤ ε * K) :
    (((Ico (2 ^ K) (2 * 2 ^ K)).filter
        (fun m => ∀ i ≤ t, 2 ^ K ≤ shortcutStep^[i] m)).card : ℝ) *
        (c0 * (2 : ℝ) ^ (gamma * t)) ≤ (2 : ℝ) ^ ((K : ℝ) + ε * K) := by
  set S := Ico (2 ^ K) (2 ^ (K + 1))
  have hS : S.Nonempty :=
    nonempty_Ico.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self K))
  have hprod : ∏ u ∈ Ico K t, (1 + (4 * p - 2) * delta p S u) =
      (2 : ℝ) ^ (∑ u ∈ Ico K t, Real.logb 2 (1 + (4 * p - 2) * delta p S u)) := by
    rw [Real.rpow_sum_of_pos (by norm_num)]
    refine prod_congr rfl (fun u _ => ?_)
    rw [Real.rpow_logb (by norm_num) (by norm_num) (factor_pos p_pos p_lt_one hS u)]
  refine (survival_renewal hKt ht).trans ?_
  rw [hprod, Real.rpow_add (by norm_num), Real.rpow_natCast]
  gcongr
  · norm_num

/-- **Corollary:** `#Surv ≤ c₀⁻¹ 2^{K - γt + εK}`. -/
theorem survival_renewal_logb' {K t : ℕ} {ε : ℝ} (hKt : K ≤ t) (ht : t ≤ 2 * 2 ^ K)
    (hε : ∑ u ∈ Ico K t,
        Real.logb 2 (1 + (4 * p - 2) * delta p (Ico (2 ^ K) (2 ^ (K + 1))) u) ≤ ε * K) :
    (((Ico (2 ^ K) (2 * 2 ^ K)).filter
        (fun m => ∀ i ≤ t, 2 ^ K ≤ shortcutStep^[i] m)).card : ℝ) ≤
      c0⁻¹ * (2 : ℝ) ^ ((K : ℝ) - gamma * t + ε * K) := by
  have h := survival_renewal_logb hKt ht hε
  have hc : 0 < c0 := Real.rpow_pos_of_pos (div_pos (by linarith [p_lt_one]) p_pos) _
  have h2 : (0 : ℝ) < 2 ^ (gamma * t) := Real.rpow_pos_of_pos (by norm_num) _
  have e : (2 : ℝ) ^ ((K : ℝ) - gamma * t + ε * K) * 2 ^ (gamma * t) =
      2 ^ ((K : ℝ) + ε * K) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [← le_div_iff₀ (mul_pos hc h2)] at h
  refine h.trans (le_of_eq ?_)
  rw [← e]
  field_simp

/-- **Corollary (exponential form, no positivity needed):**
`#Surv · c₀ 2^{γt} ≤ 2^K exp((4p-2) ∑_{u∈[K,t)} δ_u)`. -/
theorem survival_renewal_exp {K t : ℕ} (hKt : K ≤ t) (ht : t ≤ 2 * 2 ^ K) :
    (((Ico (2 ^ K) (2 * 2 ^ K)).filter
        (fun m => ∀ i ≤ t, 2 ^ K ≤ shortcutStep^[i] m)).card : ℝ) *
        (c0 * (2 : ℝ) ^ (gamma * t)) ≤
      2 ^ K * Real.exp ((4 * p - 2) *
        ∑ u ∈ Ico K t, delta p (Ico (2 ^ K) (2 ^ (K + 1))) u) := by
  set S := Ico (2 ^ K) (2 ^ (K + 1))
  have hS : S.Nonempty :=
    nonempty_Ico.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self K))
  refine (survival_renewal hKt ht).trans ?_
  rw [mul_sum, Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun u _ => (factor_pos p_pos p_lt_one hS u).le)
    (fun u _ => ?_)) (by positivity)
  rw [add_comm]
  exact Real.add_one_le_exp _

end CollatzConjecture.TiltedRenewal

#print axioms CollatzConjecture.TiltedRenewal.sum_w_succ
#print axioms CollatzConjecture.TiltedRenewal.sum_w_eq_card_mul_prod
#print axioms CollatzConjecture.TiltedRenewal.survival_renewal_logb'
#print axioms CollatzConjecture.TiltedRenewal.survival_renewal_exp
