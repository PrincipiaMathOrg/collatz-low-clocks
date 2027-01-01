import Collatz.Community.Ledger.TritCollision

/-
Prepared for the Principia Collatz project (@DreamingOfClouds, lean-25).
SPDX-License-Identifier: Apache-2.0

Builds on fabianfranz's TritCollision and JointGridLaw (rank mechanism
`word_rank`, word expansion `binary_sum` / `child_even` / `child_odd`).
No assertion of either open Collatz step.
-/

/-!
# Equal-sum collisions are linear

The rank mechanism of `TritCollision.rank_bound`, sliced by the pair
(word length `t`, odd count `k`) and restricted to odd starts, with
the trit depth equal to the odd count.

Dictionary with the jump-word language (un-bound, §2e). An odd start
`x < 2^t` with `k` odd steps among its first `t` shortcut steps is a
word of `n = k` Geom(1/2) jumps with total jump sum `S = t`
(odd positions `0 = s_1 < … < s_k < t`, gaps = jumps). Its intercept
`interceptAt t x = Σ 3^(k-i) 2^(s_i)` is the integer `N_w = 2^S σ_w(0)`.
Each word has probability `2^-t`, and at fixed `t` multiplication by
`2^t` permutes residues mod `3^k`, so
`3^k (1/4)^t sliceEnergy k t = 3^n Σ_r P(X_n ≡ r mod 3^n, S_n = S)^2`.

* `sharp_ordered`: `c^2 + c ≤ 2 Σ ranks` (the diagonal is counted twice).
* `odd_rank`: one residue class of one slice: `c^2 ≤ 2 Σ N_w/3^k + c`.
* `slice_bound`: a whole slice, in terms of the slice moments
  `oddCountMass t k` (number of words) and `oddInterceptMass t k` (sum of `N_w`).
* `mass_bound`, `intercept_bound`: `3^k Σ_t 4^-t #words ≤ 1` and
  `Σ_t 4^-t Σ N_w ≤ k/3` (partial sums; the limits are `1` and `k/3`).
* `equal_sum_energy`: `Σ_{t<T} 3^k 4^-t sliceEnergy k t ≤ 1 + 2k/3`,
  i.e. `E_n(Δ = 0) ≤ 1 + 2n/3`; `equal_sum_energy_tsum` is the series form.
-/

namespace CollatzConjecture.Ceiling.EqualSumCollision
open Finset JointGridLaw TritCollision
open scoped Classical

/-! ## Odd starts and their expansion -/

/-- Sum of `G (intercept, odd count)` over the odd starts below `2^t`. -/
noncomputable def oddSum (t : ℕ) (G : ℕ → ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (2^t), if x % 2 = 1 then G (interceptAt t x) (shortcutOddCount t x) else 0

lemma oddSum_zero (G : ℕ → ℕ → ℝ) : oddSum 0 G = 0 := by
  simp [oddSum]

lemma intercept_one : interceptAt 1 1 = 1 ∧ shortcutOddCount 1 1 = 1 := by
  decide

lemma odd_expand (t : ℕ) (G : ℕ → ℕ → ℝ) :
    oddSum (t+1) G = oddSum t (fun I c => G I c + G (3*I+2^t) (c+1)) +
      (if t = 0 then G 1 1 else 0) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [oddSum, sum_range_succ, intercept_one.1, intercept_one.2]
  rw [if_neg (by omega), add_zero, oddSum, oddSum, binary_sum]
  refine sum_congr rfl fun x _ => ?_
  have q : (x + 2^t) % 2 = x % 2 := by
    have : 2^t = 2*2^(t-1) := by rw [← pow_succ']; congr 1; omega
    omega
  rw [q]
  split_ifs with o
  · have h := child_parity t x
    have f := intercept_shift t x 1
    have g := shortcutOddCount_add_pow t x 1
    rw [mul_one] at f g
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[t] x) with e | e
    · obtain ⟨a, b⟩ := child_even e
      obtain ⟨r, s⟩ := child_odd (show shortcutStep^[t] (x+2^t) % 2 = 1 by omega)
      rw [a, b, r, s, f, g]
    obtain ⟨a, b⟩ := child_odd e
    obtain ⟨r, s⟩ := child_even (show shortcutStep^[t] (x+2^t) % 2 = 0 by omega)
    rw [a, b, r, s, f, g, add_comm]
  · simp

lemma oddSum_lin {t : ℕ} {G H K L : ℕ → ℕ → ℝ} (a b : ℝ)
    (e : ∀ I c, G I c = H I c + a * K I c + b * L I c) :
    oddSum t G = oddSum t H + a * oddSum t K + b * oddSum t L := by
  simp only [oddSum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [e]

/-! ## The slice moments -/

/-- Number of odd starts below `2^t` with `j` odd steps (= words of `j` jumps, sum `t`). -/
noncomputable def oddCountMass (t j : ℕ) : ℝ := oddSum t (fun _ c => if c = j then 1 else 0)

/-- Sum of their intercepts (= `Σ N_w` over words of `j` jumps, sum `t`). -/
noncomputable def oddInterceptMass (t j : ℕ) : ℝ :=
  oddSum t (fun I c => if c = j then (I:ℝ) else 0)

lemma countMass_succ (t j : ℕ) :
    oddCountMass (t+1) (j+1) = oddCountMass t (j+1) + oddCountMass t j +
      (if t = 0 ∧ j = 0 then 1 else 0) := by
  unfold oddCountMass
  rw [odd_expand, oddSum_lin (H := fun _ c => if c = j+1 then 1 else 0)
    (K := fun _ c => if c = j then 1 else 0) (L := fun _ _ => 0) 1 0 (fun I c => by simp)]
  by_cases ht : t = 0 <;> by_cases hj : j = 0 <;> simp [ht, hj, eq_comm]

lemma countMass_zero (t : ℕ) : oddCountMass t 0 = 0 := by
  induction t with
  | zero => exact oddSum_zero _
  | succ t ih =>
    unfold oddCountMass at ih ⊢
    rw [odd_expand, oddSum_lin (H := fun _ c => if c = 0 then 1 else 0)
      (K := fun _ _ => 0) (L := fun _ _ => 0) 0 0 (fun _ c => by simp), ih]
    simp

lemma interceptMass_succ (t j : ℕ) :
    oddInterceptMass (t+1) (j+1) = oddInterceptMass t (j+1) + 3 * oddInterceptMass t j +
      2^t * oddCountMass t j + (if t = 0 ∧ j = 0 then 1 else 0) := by
  unfold oddInterceptMass oddCountMass
  rw [odd_expand, oddSum_lin (H := fun I c => if c = j+1 then (I:ℝ) else 0)
    (K := fun I c => if c = j then (I:ℝ) else 0) (L := fun _ c => if c = j then 1 else 0)
    3 (2^t) (fun I c => by split_ifs <;> simp_all)]
  by_cases ht : t = 0 <;> by_cases hj : j = 0 <;> simp [ht, hj, eq_comm]

lemma interceptMass_zero (t : ℕ) : oddInterceptMass t 0 = 0 := by
  induction t with
  | zero => exact oddSum_zero _
  | succ t ih =>
    unfold oddInterceptMass at ih ⊢
    rw [odd_expand, oddSum_lin (H := fun I c => if c = 0 then (I:ℝ) else 0)
      (K := fun _ _ => 0) (L := fun _ _ => 0) 0 0 (fun _ c => by simp), ih]
    simp

/-! ## Weighted partial sums of the slice moments -/

lemma spike_le (T j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∑ t ∈ range T, r^(t+1) * (if t = 0 ∧ j = 0 then (1:ℝ) else 0) ≤
      if j = 0 then r else 0 := by
  by_cases hj : j = 0
  · simp only [hj, and_true, mul_ite, mul_one, mul_zero, if_true]
    rw [sum_ite_eq']
    split_ifs <;> simp [hr]
  · simp [hj]

/-- Generic step for weighted partial sums: peel off `t = 0` and shift. -/
lemma sum_shift (T : ℕ) (r : ℝ) (f : ℕ → ℝ) (f0 : f 0 = 0) :
    ∑ t ∈ range (T+1), r^t * f t = ∑ t ∈ range T, r^(t+1) * f (t+1) := by
  rw [sum_range_succ', f0, mul_zero, add_zero]

lemma mass_step (T j : ℕ) :
    ∑ t ∈ range (T+1), (1/4:ℝ)^t * oddCountMass t (j+1) =
      (1/4) * ∑ t ∈ range T, (1/4:ℝ)^t * oddCountMass t (j+1) +
      (1/4) * ∑ t ∈ range T, (1/4:ℝ)^t * oddCountMass t j +
      ∑ t ∈ range T, (1/4:ℝ)^(t+1) * (if t = 0 ∧ j = 0 then (1:ℝ) else 0) := by
  rw [sum_shift _ _ _ (oddSum_zero _)]
  simp only [countMass_succ, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by ring

lemma mass_bound (T : ℕ) : ∀ j, (3:ℝ)^j * ∑ t ∈ range T, (1/4:ℝ)^t * oddCountMass t j ≤ 1 := by
  induction T with
  | zero => intro j; simp
  | succ T ih =>
    intro j
    cases j with
    | zero => simp [countMass_zero]
    | succ j =>
      rw [mass_step]
      have s := spike_le T j (r := 1/4) (by norm_num)
      set σ := ∑ t ∈ range T, (1/4:ℝ)^(t+1) * (if t = 0 ∧ j = 0 then (1:ℝ) else 0)
      set A1 := ∑ t ∈ range T, (1/4:ℝ)^t * oddCountMass t (j+1)
      set A0 := ∑ t ∈ range T, (1/4:ℝ)^t * oddCountMass t j
      have a : (3:ℝ)^(j+1) * A1 ≤ 1 := ih (j+1)
      have b : (3:ℝ)^j * A0 ≤ 1 := ih j
      rw [pow_succ] at a ⊢
      by_cases hj : j = 0
      · have z : A0 = 0 := by
          simp only [A0, hj, countMass_zero, mul_zero, sum_const_zero]
        rw [if_pos hj] at s
        rw [z]
        have q : (3:ℝ)^j = 1 := by rw [hj, pow_zero]
        rw [q, one_mul] at a ⊢
        linarith
      · rw [if_neg hj] at s
        have p : (0:ℝ) ≤ 3^j := by positivity
        nlinarith

lemma half_step (T j : ℕ) :
    ∑ t ∈ range (T+1), (1/2:ℝ)^t * oddCountMass t (j+1) =
      (1/2) * ∑ t ∈ range T, (1/2:ℝ)^t * oddCountMass t (j+1) +
      (1/2) * ∑ t ∈ range T, (1/2:ℝ)^t * oddCountMass t j +
      ∑ t ∈ range T, (1/2:ℝ)^(t+1) * (if t = 0 ∧ j = 0 then (1:ℝ) else 0) := by
  rw [sum_shift _ _ _ (oddSum_zero _)]
  simp only [countMass_succ, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by ring

lemma half_bound (T : ℕ) : ∀ j, ∑ t ∈ range T, (1/2:ℝ)^t * oddCountMass t j ≤ 1 := by
  induction T with
  | zero => intro j; simp
  | succ T ih =>
    intro j
    cases j with
    | zero => simp [countMass_zero]
    | succ j =>
      rw [half_step]
      have s := spike_le T j (r := 1/2) (by norm_num)
      have a := ih (j+1)
      have b := ih j
      by_cases hj : j = 0
      · have z : ∑ t ∈ range T, (1/2:ℝ)^t * oddCountMass t j = 0 := by
          simp only [hj, countMass_zero, mul_zero, sum_const_zero]
        rw [if_pos hj] at s
        rw [z]
        linarith
      · rw [if_neg hj] at s
        linarith

lemma intercept_step (T j : ℕ) :
    ∑ t ∈ range (T+1), (1/4:ℝ)^t * oddInterceptMass t (j+1) =
      (1/4) * ∑ t ∈ range T, (1/4:ℝ)^t * oddInterceptMass t (j+1) +
      (3/4) * ∑ t ∈ range T, (1/4:ℝ)^t * oddInterceptMass t j +
      (1/4) * ∑ t ∈ range T, (1/2:ℝ)^t * oddCountMass t j +
      ∑ t ∈ range T, (1/4:ℝ)^(t+1) * (if t = 0 ∧ j = 0 then (1:ℝ) else 0) := by
  rw [sum_shift _ _ _ (oddSum_zero _)]
  simp only [interceptMass_succ, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have e : (1/4:ℝ)^t * 2^t = (1/2)^t := by rw [← mul_pow]; norm_num
  linear_combination (1/4 * oddCountMass t j) * e

lemma intercept_bound (T : ℕ) :
    ∀ j, ∑ t ∈ range T, (1/4:ℝ)^t * oddInterceptMass t j ≤ (j:ℝ)/3 := by
  induction T with
  | zero => intro j; simp only [range_zero, sum_empty]; positivity
  | succ T ih =>
    intro j
    cases j with
    | zero => simp [interceptMass_zero]
    | succ j =>
      rw [intercept_step]
      have s := spike_le T j (r := 1/4) (by norm_num)
      have a := ih (j+1)
      have b := ih j
      have c := half_bound T j
      push_cast at a ⊢
      by_cases hj : j = 0
      · have z : ∑ t ∈ range T, (1/4:ℝ)^t * oddInterceptMass t j = 0 := by
          simp only [hj, interceptMass_zero, mul_zero, sum_const_zero]
        have z' : ∑ t ∈ range T, (1/2:ℝ)^t * oddCountMass t j = 0 := by
          simp only [hj, countMass_zero, mul_zero, sum_const_zero]
        rw [if_pos hj] at s
        rw [z, z']
        have q : (j:ℝ) = 0 := by exact_mod_cast hj
        rw [q] at a ⊢
        linarith
      · rw [if_neg hj] at s
        linarith

/-! ## The sharp rank count in one residue class of one slice -/

/-- Ranks counted with the diagonal: `c^2 + c ≤ 2 Σ_x #{y : f y ≤ f x}`. -/
lemma sharp_ordered (S : Finset ℕ) (f : ℕ → ℕ) :
    (S.card:ℝ)^2 + S.card ≤ 2 * ∑ x ∈ S, (((S.filter (fun y => f y ≤ f x)).card):ℝ) := by
  let v (x y : ℕ) : ℝ := if f y ≤ f x then 1 else 0
  have h (x : ℕ) : ((S.filter (fun y => f y ≤ f x)).card:ℝ) = ∑ y ∈ S, v x y := by
    rw [← mul_one (((S.filter (fun y => f y ≤ f x)).card):ℝ),
      ← nsmul_eq_mul, ← sum_const, sum_filter]
  simp_rw [h]
  have key : ∀ x ∈ S, (S.card:ℝ) + 1 ≤ ∑ y ∈ S, (v x y + v y x) := by
    intro x hx
    have e : (S.card:ℝ) + 1 = ∑ y ∈ S, (1 + if y = x then (1:ℝ) else 0) := by
      rw [sum_add_distrib, sum_ite_eq', if_pos hx]; simp
    rw [e]
    refine sum_le_sum fun y _ => ?_
    by_cases hyx : y = x
    · subst hyx; simp [v]
    · simp only [v, hyx, if_false]
      rcases le_total (f y) (f x) with q | q <;> simp only [q, if_true] <;> split_ifs <;> norm_num
  calc (S.card:ℝ)^2 + S.card = ∑ x ∈ S, ((S.card:ℝ) + 1) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, (v x y + v y x) := sum_le_sum key
    _ = 2 * ∑ x ∈ S, ∑ y ∈ S, v x y := by
        rw [two_mul]; simp only [sum_add_distrib]; congr 1; exact sum_comm

/-- Odd starts below `2^t` with `k` odd steps (words of `k` jumps with jump sum `t`). -/
def oddCount (t k : ℕ) := (range (2^t)).filter (fun x => x % 2 = 1 ∧ shortcutOddCount t x = k)

/-- Those whose intercept is `b` mod `3^k`. -/
def oddOutput (k t b : ℕ) := (oddCount t k).filter (fun x => interceptAt t x % 3^k = b)

lemma oddOutput_sub (k t b : ℕ) : oddOutput k t b ⊆ byOutput k t k b := by
  intro x hx
  -- `delta` (not `simp [byOutput, byCount]`) so no TritCollision.byCount.eq_1 is generated here
  delta byOutput byCount
  simp only [oddOutput, oddCount, mem_filter] at hx ⊢
  tauto

/-- One residue class of one slice: `c^2 ≤ 2 Σ N_w/3^k + c`. -/
lemma odd_rank (k t b : ℕ) :
    ((oddOutput k t b).card:ℝ)^2 ≤
      2 * ∑ x ∈ oddOutput k t b, (interceptAt t x:ℝ)/3^k + (oddOutput k t b).card := by
  have o := sharp_ordered (oddOutput k t b) (fun a => interceptAt t a / 3^k)
  have r : ∀ x ∈ oddOutput k t b,
      ((((oddOutput k t b).filter
        (fun y => interceptAt t y / 3^k ≤ interceptAt t x / 3^k)).card):ℝ) ≤
        (interceptAt t x:ℝ)/3^k + 1 := by
    intro x _
    have w := (card_le_card (filter_subset_filter
      (fun y => interceptAt t y / 3^k ≤ interceptAt t x / 3^k)
      (oddOutput_sub k t b))).trans (word_rank k t k b x)
    have g : ((interceptAt t x / 3^k : ℕ):ℝ) ≤ (interceptAt t x:ℝ)/3^k := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self _ _
    have w' : ((((oddOutput k t b).filter
        (fun y => interceptAt t y / 3^k ≤ interceptAt t x / 3^k)).card):ℝ) ≤
        ((interceptAt t x / 3^k : ℕ):ℝ) + 1 := by exact_mod_cast w
    linarith
  have s := sum_le_sum r
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at s
  linarith

/-! ## A whole slice, and the sum over jump sums -/

/-- Collision count of the slice (jump sum `t`, `k` jumps) at trit depth `k`. -/
noncomputable def sliceEnergy (k t : ℕ) : ℝ :=
  ∑ b ∈ range (3^k), ((oddOutput k t b).card:ℝ)^2

lemma countMass_eq (t k : ℕ) : oddCountMass t k = ∑ _x ∈ oddCount t k, (1:ℝ) := by
  rw [oddCountMass, oddSum, oddCount, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [ite_and]

lemma interceptMass_eq (t k : ℕ) :
    oddInterceptMass t k = ∑ x ∈ oddCount t k, (interceptAt t x:ℝ) := by
  rw [oddInterceptMass, oddSum, oddCount, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [ite_and]

theorem slice_bound (k t : ℕ) :
    sliceEnergy k t ≤ 2 * oddInterceptMass t k / 3^k + oddCountMass t k := by
  have m : ∀ x ∈ oddCount t k, interceptAt t x % 3^k ∈ range (3^k) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have v := sum_le_sum (s := range (3^k)) fun b _ => odd_rank k t b
  have c (b : ℕ) : ((oddOutput k t b).card:ℝ) = ∑ x ∈ oddOutput k t b, (1:ℝ) := by
    simp
  simp only [c] at v
  rw [sum_add_distrib, ← mul_sum] at v
  unfold oddOutput at v
  rw [sum_fiberwise_of_maps_to m, sum_fiberwise_of_maps_to m] at v
  rw [countMass_eq, interceptMass_eq, mul_div_assoc, sum_div]
  unfold sliceEnergy
  simp only [c]
  unfold oddOutput
  exact v

/-- **Equal-sum collisions are linear** (un-bound §2e): for every number of jumps `k`
and every cutoff `T` on the jump sum, `Σ_{t<T} 3^k 4^-t sliceEnergy k t ≤ 1 + 2k/3`,
i.e. `E_n(Δ = 0) = 3^n Σ_S Σ_r P(X_n ≡ r, S_n = S)^2 ≤ 1 + 2n/3`. -/
theorem equal_sum_energy (k T : ℕ) :
    ∑ t ∈ range T, (3:ℝ)^k * (1/4)^t * sliceEnergy k t ≤ 1 + 2*(k:ℝ)/3 := by
  have a := mass_bound T k
  have b := intercept_bound T k
  have p : (0:ℝ) < 3^k := by positivity
  calc ∑ t ∈ range T, (3:ℝ)^k * (1/4)^t * sliceEnergy k t
      ≤ ∑ t ∈ range T, (3:ℝ)^k * (1/4)^t * (2 * oddInterceptMass t k / 3^k + oddCountMass t k) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (slice_bound k t) (by positivity)
    _ = 2 * ∑ t ∈ range T, (1/4:ℝ)^t * oddInterceptMass t k +
          (3:ℝ)^k * ∑ t ∈ range T, (1/4:ℝ)^t * oddCountMass t k := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        field_simp
    _ ≤ 1 + 2*(k:ℝ)/3 := by linarith

lemma sliceEnergy_nonneg (k t : ℕ) : 0 ≤ sliceEnergy k t :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Series form of `equal_sum_energy`. -/
theorem equal_sum_energy_tsum (k : ℕ) :
    Summable (fun t => (3:ℝ)^k * (1/4)^t * sliceEnergy k t) ∧
      ∑' t, (3:ℝ)^k * (1/4)^t * sliceEnergy k t ≤ 1 + 2*(k:ℝ)/3 := by
  have n : ∀ t, 0 ≤ (3:ℝ)^k * (1/4)^t * sliceEnergy k t :=
    fun t => mul_nonneg (by positivity) (sliceEnergy_nonneg k t)
  exact ⟨summable_of_sum_range_le n (equal_sum_energy k),
    Real.tsum_le_of_sum_range_le n (equal_sum_energy k)⟩

end CollatzConjecture.Ceiling.EqualSumCollision
