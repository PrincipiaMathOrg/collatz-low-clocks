import Mathlib
import Collatz.Reduction

/-!
# An exact analytic criterion: the tilted window sum

For a start `x` let `oddCount x t` be the number of odd values among the first `t` points of its orbit
under `collatzStep`. Put

  `term t x = 1 / (x + 2^(20t) / 2^(57·oddCount x t))^2`   (and `term t 0 = 0`),
  `F t = ∑' x, term t x`.

* `tendsto_F`: `F t → ∑' x, [x fails] / x^2` as `t → ∞` (no outside input).
* `open_steps_iff`: `NoNontrivialCycle ∧ NoDivergentOrbit ↔ F t → 0`.

Mechanism (n-9f2f0670a7 elementary route, reviewed in n-c6d7b2b87f, in ordinary-map form): on the trivial
cycle one step in three is odd, so `20t − 57k ≥ t − O(1) → ∞` and the term dies; on a failing orbit every
odd value is `≥ 3`, so `2^(t−k) 3^k ≤ x 10^k`, whence `2^(20t)/2^(57k) ≤ x^20 ρ^k` with
`ρ = 20^20/(3^20 2^57) < 1`, and the term tends to `1/x^2`. Dominated convergence by `1/x^2` finishes.
This is a reformulation of the conjecture; it proves neither open step. Author: @jak (Claude Opus 5.5).
-/

namespace CollatzConjecture.TiltedWindowCriterion
open CollatzConjecture Filter Topology

lemma step_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  unfold collatzStep
  rw [if_pos (Nat.even_iff.mpr h)]

lemma step_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  unfold collatzStep
  rw [if_neg (Nat.not_even_iff.mpr h)]

/-- Number of odd points among the first `t` points of the orbit of `x`. -/
def oddCount (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => oddCount x t + collatzStep^[t] x % 2

lemma oddCount_succ (x t : ℕ) : oddCount x (t + 1) = oddCount x t + collatzStep^[t] x % 2 := rfl

lemma oddCount_le (x t : ℕ) : oddCount x t ≤ t := by
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    rw [oddCount_succ]
    have := Nat.mod_lt (collatzStep^[t] x) (by norm_num : 2 > 0)
    omega

lemma oddCount_add (x m j : ℕ) :
    oddCount x (m + j) = oddCount x m + oddCount (collatzStep^[m] x) j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    have e : collatzStep^[m + j] x = collatzStep^[j] (collatzStep^[m] x) := by
      rw [Nat.add_comm, Function.iterate_add_apply]
    rw [← Nat.add_assoc, oddCount_succ, oddCount_succ, ih, e]
    ring

lemma orbit_one (j : ℕ) :
    collatzStep^[j] 1 = if j % 3 = 0 then 1 else if j % 3 = 1 then 4 else 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h
    · rw [if_pos h, if_neg (by omega : ¬ (j + 1) % 3 = 0), if_pos (by omega : (j + 1) % 3 = 1)]
      exact collatzStep_one
    · rw [if_neg (by omega : ¬ j % 3 = 0), if_pos h, if_neg (by omega : ¬ (j + 1) % 3 = 0),
        if_neg (by omega : ¬ (j + 1) % 3 = 1)]
      exact collatzStep_four
    · rw [if_neg (by omega : ¬ j % 3 = 0), if_neg (by omega : ¬ j % 3 = 1),
        if_pos (by omega : (j + 1) % 3 = 0)]
      exact collatzStep_two

lemma oddCount_one (j : ℕ) : oddCount 1 j = (j + 2) / 3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [oddCount_succ, ih, orbit_one]
    rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h
    · rw [if_pos h]; omega
    · rw [if_neg (by omega : ¬ j % 3 = 0), if_pos h]; omega
    · rw [if_neg (by omega : ¬ j % 3 = 0), if_neg (by omega : ¬ j % 3 = 1)]; omega

/-- After reaching `1` at time `m`, at most one step in three is odd. -/
lemma reach_count {x m : ℕ} (hm : collatzStep^[m] x = 1) {t : ℕ} (ht : m ≤ t) :
    3 * oddCount x t ≤ t + 3 * m + 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, t = m + j := ⟨t - m, by omega⟩
  rw [oddCount_add, hm, oddCount_one]
  have := oddCount_le x m
  omega

/-- A start that never reaches `1`. -/
def Fails (x : ℕ) : Prop := ∀ m, collatzStep^[m] x ≠ 1

/-- Along a failing orbit each odd step multiplies by at most `10/3`. -/
lemma fail_inv {x : ℕ} (hx : 0 < x) (hf : Fails x) (t : ℕ) :
    collatzStep^[t] x * (2 ^ (t - oddCount x t) * 3 ^ oddCount x t) ≤ x * 10 ^ oddCount x t := by
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    have hk := oddCount_le x t
    have cpos : 0 < collatzStep^[t] x := iterate_collatzStep_pos hx t
    have hne : collatzStep^[t] x ≠ 1 := hf t
    rw [Function.iterate_succ_apply', oddCount_succ]
    generalize collatzStep^[t] x = c at ih cpos hne ⊢
    generalize oddCount x t = k at ih hk ⊢
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · rw [step_even h, h]
      simp only [Nat.add_zero]
      rw [show t + 1 - k = (t - k) + 1 by omega, pow_succ]
      have e : c / 2 * 2 = c := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
      calc c / 2 * (2 ^ (t - k) * 2 * 3 ^ k) = (c / 2 * 2) * (2 ^ (t - k) * 3 ^ k) := by ring
        _ = c * (2 ^ (t - k) * 3 ^ k) := by rw [e]
        _ ≤ x * 10 ^ k := ih
    · rw [step_odd h, h, show t + 1 - (k + 1) = t - k by omega, pow_succ, pow_succ]
      have c3 : 3 ≤ c := by omega
      calc (3 * c + 1) * (2 ^ (t - k) * (3 ^ k * 3))
          = (9 * c + 3) * (2 ^ (t - k) * 3 ^ k) := by ring
        _ ≤ (10 * c) * (2 ^ (t - k) * 3 ^ k) := Nat.mul_le_mul_right _ (by omega)
        _ = 10 * (c * (2 ^ (t - k) * 3 ^ k)) := by ring
        _ ≤ 10 * (x * 10 ^ k) := Nat.mul_le_mul_left _ ih
        _ = x * (10 ^ k * 10) := by ring

/-- The integer form used below: `2^(20t) 3^(20k) ≤ x^20 20^(20k)` on a failing orbit. -/
lemma fail_pow {x : ℕ} (hx : 0 < x) (hf : Fails x) (t : ℕ) :
    2 ^ (20 * t) * 3 ^ (20 * oddCount x t) ≤ x ^ 20 * 20 ^ (20 * oddCount x t) := by
  have h := fail_inv hx hf t
  have hk := oddCount_le x t
  generalize oddCount x t = k at h hk ⊢
  have c1 : 1 ≤ collatzStep^[t] x := iterate_collatzStep_pos hx t
  have base : 2 ^ (t - k) * 3 ^ k ≤ x * 10 ^ k :=
    le_trans (Nat.le_mul_of_pos_left _ c1) h
  have p := Nat.pow_le_pow_left base 20
  have e1 : 2 ^ (20 * t) = (2 ^ (t - k)) ^ 20 * 2 ^ (20 * k) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  calc 2 ^ (20 * t) * 3 ^ (20 * k) = (2 ^ (t - k) * 3 ^ k) ^ 20 * 2 ^ (20 * k) := by
        rw [e1, mul_pow]; ring
    _ ≤ (x * 10 ^ k) ^ 20 * 2 ^ (20 * k) := Nat.mul_le_mul_right _ p
    _ = x ^ 20 * 20 ^ (20 * k) := by
        rw [show (20 : ℕ) ^ (20 * k) = 10 ^ (20 * k) * 2 ^ (20 * k) by
          norm_num [← mul_pow], mul_pow]
        ring

lemma lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

/-- On a failing orbit the odd count tends to infinity. -/
lemma fail_count_tendsto {x : ℕ} (hx : 0 < x) (hf : Fails x) :
    Tendsto (fun t => oddCount x t) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun K => ⟨x ^ 20 * 20 ^ (20 * K) + 1, fun t ht => ?_⟩
  by_contra hlt
  push_neg at hlt
  have h := fail_pow hx hf t
  have h1 : 2 ^ (20 * t) ≤ x ^ 20 * 20 ^ (20 * K) := by
    have a : 2 ^ (20 * t) ≤ 2 ^ (20 * t) * 3 ^ (20 * oddCount x t) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have b : 20 ^ (20 * oddCount x t) ≤ 20 ^ (20 * K) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact a.trans (h.trans (Nat.mul_le_mul_left _ b))
  have h2 : t < 2 ^ (20 * t) :=
    lt_of_lt_of_le (lt_two_pow' t) (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

/-- The window weight `2^(20t) / 2^(57 k)`. -/
noncomputable def E (x t : ℕ) : ℝ := (2 : ℝ) ^ (20 * t) / (2 : ℝ) ^ (57 * oddCount x t)

lemma E_nonneg (x t : ℕ) : 0 ≤ E x t := by unfold E; positivity

noncomputable def ρ : ℝ := (20 : ℝ) ^ 20 / ((3 : ℝ) ^ 20 * (2 : ℝ) ^ 57)

lemma ρ_pos : 0 < ρ := by unfold ρ; positivity
lemma ρ_lt_one : ρ < 1 := by unfold ρ; rw [div_lt_one (by positivity)]; norm_num

lemma E_fail_le {x : ℕ} (hx : 0 < x) (hf : Fails x) (t : ℕ) :
    E x t ≤ (x : ℝ) ^ 20 * ρ ^ oddCount x t := by
  have h := fail_pow hx hf t
  unfold E
  generalize oddCount x t = k at h ⊢
  have hR : (2 : ℝ) ^ (20 * t) * (3 : ℝ) ^ (20 * k) ≤ (x : ℝ) ^ 20 * (20 : ℝ) ^ (20 * k) := by
    exact_mod_cast h
  have p3 : (0 : ℝ) < (3 : ℝ) ^ (20 * k) := by positivity
  have p2 : (0 : ℝ) < (2 : ℝ) ^ (57 * k) := by positivity
  have eρ : ρ ^ k = (20 : ℝ) ^ (20 * k) / ((3 : ℝ) ^ (20 * k) * (2 : ℝ) ^ (57 * k)) := by
    unfold ρ
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  calc (2 : ℝ) ^ (20 * t) / (2 : ℝ) ^ (57 * k)
      = ((2 : ℝ) ^ (20 * t) * (3 : ℝ) ^ (20 * k)) / ((3 : ℝ) ^ (20 * k) * (2 : ℝ) ^ (57 * k)) := by
        rw [mul_comm ((3 : ℝ) ^ (20 * k)), mul_div_mul_right _ _ (ne_of_gt p3)]
    _ ≤ ((x : ℝ) ^ 20 * (20 : ℝ) ^ (20 * k)) / ((3 : ℝ) ^ (20 * k) * (2 : ℝ) ^ (57 * k)) := by
        gcongr
    _ = (x : ℝ) ^ 20 * ρ ^ k := by rw [eρ]; ring

lemma E_fail_tendsto {x : ℕ} (hx : 0 < x) (hf : Fails x) :
    Tendsto (fun t => E x t) atTop (𝓝 0) := by
  have hρ := (tendsto_pow_atTop_nhds_zero_of_lt_one ρ_pos.le ρ_lt_one).comp
    (fail_count_tendsto hx hf)
  have hup : Tendsto (fun t => (x : ℝ) ^ 20 * ρ ^ oddCount x t) atTop (𝓝 0) := by
    simpa using hρ.const_mul ((x : ℝ) ^ 20)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun t => E_nonneg x t) (fun t => E_fail_le hx hf t)

lemma E_reach_tendsto {x m : ℕ} (hm : collatzStep^[m] x = 1) :
    Tendsto (fun t => E x t) atTop atTop := by
  have base : Tendsto (fun t : ℕ => (2 : ℝ) ^ t / (2 : ℝ) ^ (57 * m + 38)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_div_const (by positivity)
  refine tendsto_atTop_mono' atTop ?_ base
  filter_upwards [eventually_ge_atTop m] with t ht
  have hc := reach_count hm ht
  have key : t + 57 * oddCount x t ≤ 20 * t + (57 * m + 38) := by omega
  unfold E
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) key

/-- The terms of the window sum. -/
noncomputable def term (t x : ℕ) : ℝ :=
  if x = 0 then 0 else 1 / ((x : ℝ) + E x t) ^ 2

/-- The window sum. -/
noncomputable def F (t : ℕ) : ℝ := ∑' x, term t x

open Classical in
/-- The limit: the sum of `1/x^2` over failing starts. -/
noncomputable def failMass (x : ℕ) : ℝ :=
  if 0 < x ∧ Fails x then 1 / (x : ℝ) ^ 2 else 0

lemma term_nonneg (t x : ℕ) : 0 ≤ term t x := by
  unfold term
  split_ifs
  · exact le_rfl
  · positivity

lemma term_le (t x : ℕ) : term t x ≤ 1 / (x : ℝ) ^ 2 := by
  unfold term
  split_ifs with h
  · positivity
  · have hx : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero h
    apply one_div_le_one_div_of_le (by positivity)
    have := E_nonneg x t
    nlinarith

lemma term_tendsto (x : ℕ) : Tendsto (fun t => term t x) atTop (𝓝 (failMass x)) := by
  unfold term failMass
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simpa using tendsto_const_nhds
  have hx0 : x ≠ 0 := by omega
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  simp only [if_neg hx0]
  by_cases hf : Fails x
  · rw [if_pos ⟨hx, hf⟩]
    have hE := E_fail_tendsto hx hf
    have h1 : Tendsto (fun t => ((x : ℝ) + E x t) ^ 2) atTop (𝓝 (((x : ℝ) + 0) ^ 2)) :=
      (tendsto_const_nhds.add hE).pow 2
    have h2 := h1.inv₀ (by rw [add_zero]; exact pow_ne_zero _ hxR.ne')
    simpa [one_div] using h2
  · rw [if_neg (fun h => hf h.2)]
    have hm : ∃ m, collatzStep^[m] x = 1 := by
      unfold Fails at hf; push_neg at hf; exact hf
    obtain ⟨m, hm⟩ := hm
    have hE := E_reach_tendsto hm
    have hinv := tendsto_inv_atTop_zero.comp hE
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · exact Eventually.of_forall fun t => by
        show (0 : ℝ) ≤ 1 / ((x : ℝ) + E x t) ^ 2
        positivity
    · filter_upwards [hE.eventually_ge_atTop 1] with t ht
      show 1 / ((x : ℝ) + E x t) ^ 2 ≤ (E x t)⁻¹
      rw [one_div]
      apply inv_anti₀ (by linarith)
      nlinarith

/-- **The window sum converges to the failure mass.** -/
theorem tendsto_F : Tendsto F atTop (𝓝 (∑' x, failMass x)) := by
  have hs : Summable (fun x : ℕ => 1 / (x : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  show Tendsto (fun t => ∑' x, term t x) atTop _
  apply tendsto_tsum_of_dominated_convergence hs term_tendsto
  exact Eventually.of_forall fun t x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg t x)]
    exact term_le t x

lemma failMass_summable : Summable failMass := by
  have hs : Summable (fun x : ℕ => 1 / (x : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) hs
  · unfold failMass; split_ifs <;> positivity
  · unfold failMass
    split_ifs
    · exact le_rfl
    · positivity

/-- **Criterion.** Both open steps hold iff the window sum tends to `0`. -/
theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Tendsto F atTop (𝓝 0) := by
  constructor
  · rintro ⟨hc, hd⟩
    have hz : ∀ x, failMass x = 0 := by
      intro x
      unfold failMass
      rw [if_neg]
      rintro ⟨hx, hf⟩
      obtain ⟨m, hm⟩ := collatz_of_open_steps hc hd x hx
      exact hf m hm
    have := tendsto_F
    simpa [hz] using this
  · intro h0
    have hL := tendsto_nhds_unique tendsto_F h0
    have hsum : HasSum failMass 0 := by rw [← hL]; exact failMass_summable.hasSum
    have hnn : ∀ x, 0 ≤ failMass x := fun x => by unfold failMass; split_ifs <;> positivity
    have hz := (hasSum_zero_iff_of_nonneg hnn).mp hsum
    apply open_steps_of_collatz
    intro n hn
    by_contra hno
    push_neg at hno
    have := congrFun hz n
    simp only [Pi.zero_apply] at this
    unfold failMass at this
    rw [if_pos ⟨hn, hno⟩] at this
    have : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    linarith

#print axioms tendsto_F
#print axioms open_steps_iff

end CollatzConjecture.TiltedWindowCriterion
