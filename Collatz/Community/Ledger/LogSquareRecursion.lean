import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Log-square recursion lemma

Part lean-7233638da45f, the abstract core of the clocked mixing rate in TC n-c3ebbc7a01 (12).

Let `u : ℕ → ℝ` and `E : ℕ → ℕ → ℝ` with `0 ≤ u n ≤ 2`, `0 ≤ E m j` and `1 ≤ C` such that
* (H1) `u (m + j) ≤ u j`,
* (H2) `u (m + j) ^ 2 ≤ C * E m j * u j ^ 2`,
* (H3) `∑ j < m / 10, E m j ≤ C * log (2 + m)`.

Then `u r ≤ C' * exp (-c * (log r) ^ 2)` for all `r ≥ 1`, for some `c > 0` and `C'`.

Proof, with `v = u ^ 2`:
1. `block`: on `j ∈ [a, 2a)`, (H1) and (H2) at `m = 20 a` give `v (22 a) ≤ C E (20a) j v a`.
   Summing and applying (H3) gives `a · v (22 a) ≤ C² log (2 + 20 a) · v a`.
2. `geo_step`: at `a = 22 ^ k`, since `log (2 + 20·22^k) ≤ (k+1) log 22` and `k + 1 ≤ 2 ^ k`, we get
   `11 ^ k · v (22^(k+1)) ≤ L · v (22^k)` with `L = C² log 22`.
   `tower` then gives `v (22^k) · 11^(k(k-1)/2) ≤ 4 L ^ k`.
3. `log_square_decay`: for `22^k ≤ r < 22^(k+1)`, (H1) gives `v r ≤ v (22^k)`. Completing the square in
   `k` gives the constants `c = log 11 / (8 (log 22)²)` and `C' = 2 exp ((b²/μ + μ/4)/2)`, where
   `μ = log 11` and `b = log L + μ`.

Only `u 1 ≤ 2` is used from the bound `u ≤ 2`.
-/

namespace CollatzConjecture.LogSquareRecursion

open Finset

section

variable {u : ℕ → ℝ} {E : ℕ → ℕ → ℝ} {C : ℝ}

/-- (H1) makes `u` antitone. -/
theorem anti (H1 : ∀ m j, u (m + j) ≤ u j) {i j : ℕ} (h : i ≤ j) : u j ≤ u i := by
  have := H1 (j - i) i
  rwa [Nat.sub_add_cancel h] at this

/-- **One block.** `a · u(22a)² ≤ C² log(2 + 20a) · u(a)²`. -/
theorem block (hu0 : ∀ n, 0 ≤ u n) (hE : ∀ m j, 0 ≤ E m j) (hC : 0 ≤ C)
    (H1 : ∀ m j, u (m + j) ≤ u j)
    (H2 : ∀ m j, u (m + j) ^ 2 ≤ C * E m j * u j ^ 2)
    (H3 : ∀ m : ℕ, ∑ j ∈ range (m / 10), E m j ≤ C * Real.log (2 + (m : ℝ))) (a : ℕ) :
    (a : ℝ) * u (22 * a) ^ 2 ≤ C ^ 2 * Real.log (2 + ((20 * a : ℕ) : ℝ)) * u a ^ 2 := by
  have term : ∀ j ∈ Ico a (2 * a), u (22 * a) ^ 2 ≤ C * u a ^ 2 * E (20 * a) j := by
    intro j hj
    rw [mem_Ico] at hj
    have h1 : u (22 * a) ≤ u (20 * a + j) := anti H1 (by omega)
    have h3 : u j ≤ u a := anti H1 hj.1
    have s1 : u (22 * a) ^ 2 ≤ u (20 * a + j) ^ 2 := pow_le_pow_left₀ (hu0 _) h1 2
    have s3 : u j ^ 2 ≤ u a ^ 2 := pow_le_pow_left₀ (hu0 _) h3 2
    have ce : 0 ≤ C * E (20 * a) j := mul_nonneg hC (hE _ _)
    calc u (22 * a) ^ 2 ≤ C * E (20 * a) j * u j ^ 2 := s1.trans (H2 (20 * a) j)
      _ ≤ C * E (20 * a) j * u a ^ 2 := mul_le_mul_of_nonneg_left s3 ce
      _ = C * u a ^ 2 * E (20 * a) j := by ring
  have sum1 := sum_le_sum term
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum,
    show 2 * a - a = a by omega] at sum1
  have sub : ∑ j ∈ Ico a (2 * a), E (20 * a) j ≤ ∑ j ∈ range (20 * a / 10), E (20 * a) j := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [mem_Ico] at hj
      rw [mem_range]
      omega
    · intro j _ _
      exact hE _ _
  have cu : 0 ≤ C * u a ^ 2 := mul_nonneg hC (sq_nonneg _)
  calc (a : ℝ) * u (22 * a) ^ 2 ≤ C * u a ^ 2 * ∑ j ∈ Ico a (2 * a), E (20 * a) j := sum1
    _ ≤ C * u a ^ 2 * (C * Real.log (2 + ((20 * a : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (sub.trans (H3 (20 * a))) cu
    _ = _ := by ring

/-- **Geometric step.** `11^k · u(22^(k+1))² ≤ C² log 22 · u(22^k)²`. -/
theorem geo_step (hu0 : ∀ n, 0 ≤ u n) (hE : ∀ m j, 0 ≤ E m j) (hC : 0 ≤ C)
    (H1 : ∀ m j, u (m + j) ≤ u j)
    (H2 : ∀ m j, u (m + j) ^ 2 ≤ C * E m j * u j ^ 2)
    (H3 : ∀ m : ℕ, ∑ j ∈ range (m / 10), E m j ≤ C * Real.log (2 + (m : ℝ))) (k : ℕ) :
    (11 : ℝ) ^ k * u (22 ^ (k + 1)) ^ 2 ≤ C ^ 2 * Real.log 22 * u (22 ^ k) ^ 2 := by
  have b := block hu0 hE hC H1 H2 H3 (22 ^ k)
  rw [show 22 * 22 ^ k = 22 ^ (k + 1) by ring] at b
  have hl : Real.log (2 + ((20 * 22 ^ k : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 22 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    have : (1 : ℝ) ≤ 22 ^ k := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith
  have hk : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by
    have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast this
  have hw : 0 ≤ u (22 ^ k) ^ 2 := sq_nonneg _
  have hlam : 0 ≤ Real.log 22 := Real.log_nonneg (by norm_num)
  have chain : (2 : ℝ) ^ k * ((11 : ℝ) ^ k * u (22 ^ (k + 1)) ^ 2) ≤
      2 ^ k * (C ^ 2 * Real.log 22 * u (22 ^ k) ^ 2) := by
    calc (2 : ℝ) ^ k * ((11 : ℝ) ^ k * u (22 ^ (k + 1)) ^ 2)
        = ((22 ^ k : ℕ) : ℝ) * u (22 ^ (k + 1)) ^ 2 := by
          push_cast
          rw [show (22 : ℝ) = 2 * 11 by norm_num, mul_pow]
          ring
      _ ≤ C ^ 2 * Real.log (2 + ((20 * 22 ^ k : ℕ) : ℝ)) * u (22 ^ k) ^ 2 := b
      _ ≤ C ^ 2 * (((k + 1 : ℕ) : ℝ) * Real.log 22) * u (22 ^ k) ^ 2 := by gcongr
      _ ≤ C ^ 2 * (2 ^ k * Real.log 22) * u (22 ^ k) ^ 2 := by gcongr
      _ = 2 ^ k * (C ^ 2 * Real.log 22 * u (22 ^ k) ^ 2) := by ring
  exact le_of_mul_le_mul_left chain (by positivity)

/-- **The tower.** `u(22^k)² · 11^(0 + 1 + ⋯ + (k-1)) ≤ 4 (C² log 22)^k`. -/
theorem tower (hu0 : ∀ n, 0 ≤ u n) (hu2 : ∀ n, u n ≤ 2) (hE : ∀ m j, 0 ≤ E m j) (hC : 0 ≤ C)
    (H1 : ∀ m j, u (m + j) ≤ u j)
    (H2 : ∀ m j, u (m + j) ^ 2 ≤ C * E m j * u j ^ 2)
    (H3 : ∀ m : ℕ, ∑ j ∈ range (m / 10), E m j ≤ C * Real.log (2 + (m : ℝ))) (k : ℕ) :
    u (22 ^ k) ^ 2 * (11 : ℝ) ^ (∑ i ∈ range k, i) ≤ 4 * (C ^ 2 * Real.log 22) ^ k := by
  induction k with
  | zero =>
    have h0 := hu0 1
    have h2 := hu2 1
    simp only [pow_zero, range_zero, sum_empty, mul_one]
    nlinarith
  | succ k ih =>
    have e : (11 : ℝ) ^ (∑ i ∈ range (k + 1), i) = 11 ^ (∑ i ∈ range k, i) * 11 ^ k := by
      rw [sum_range_succ, pow_add]
    have e2 : (C ^ 2 * Real.log 22) ^ (k + 1) = (C ^ 2 * Real.log 22) ^ k * (C ^ 2 * Real.log 22) :=
      pow_succ _ _
    rw [e, e2]
    have g := geo_step hu0 hE hC H1 H2 H3 k
    have hL : 0 ≤ C ^ 2 * Real.log 22 :=
      mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num))
    have hT : (0 : ℝ) ≤ 11 ^ (∑ i ∈ range k, i) := by positivity
    calc u (22 ^ (k + 1)) ^ 2 * (11 ^ (∑ i ∈ range k, i) * 11 ^ k)
        = ((11 : ℝ) ^ k * u (22 ^ (k + 1)) ^ 2) * 11 ^ (∑ i ∈ range k, i) := by ring
      _ ≤ (C ^ 2 * Real.log 22 * u (22 ^ k) ^ 2) * 11 ^ (∑ i ∈ range k, i) :=
          mul_le_mul_of_nonneg_right g hT
      _ = (C ^ 2 * Real.log 22) * (u (22 ^ k) ^ 2 * 11 ^ (∑ i ∈ range k, i)) := by ring
      _ ≤ (C ^ 2 * Real.log 22) * (4 * (C ^ 2 * Real.log 22) ^ k) :=
          mul_le_mul_of_nonneg_left ih hL
      _ = 4 * ((C ^ 2 * Real.log 22) ^ k * (C ^ 2 * Real.log 22)) := by ring

end

/-- `2 (0 + 1 + ⋯ + (k-1)) = k (k - 1)` over `ℝ`. -/
theorem triangle (k : ℕ) : ((∑ i ∈ range k, i : ℕ) : ℝ) * 2 = k * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    linear_combination ih

/-- **Log-square recursion lemma** (TC (12)). -/
theorem log_square_decay (u : ℕ → ℝ) (E : ℕ → ℕ → ℝ) (C : ℝ)
    (hu0 : ∀ n, 0 ≤ u n) (hu2 : ∀ n, u n ≤ 2) (hE : ∀ m j, 0 ≤ E m j) (hC : 1 ≤ C)
    (H1 : ∀ m j, u (m + j) ≤ u j)
    (H2 : ∀ m j, u (m + j) ^ 2 ≤ C * E m j * u j ^ 2)
    (H3 : ∀ m : ℕ, ∑ j ∈ range (m / 10), E m j ≤ C * Real.log (2 + (m : ℝ))) :
    ∃ c > 0, ∃ C' : ℝ, ∀ r : ℕ, 1 ≤ r → u r ≤ C' * Real.exp (-c * Real.log r ^ 2) := by
  have hC0 : 0 ≤ C := by linarith
  have hμ : 0 < Real.log 11 := Real.log_pos (by norm_num)
  have hl22 : 0 < Real.log 22 := Real.log_pos (by norm_num)
  have hL : 0 < C ^ 2 * Real.log 22 := mul_pos (by positivity) hl22
  set μ := Real.log 11 with hμdef
  set l := Real.log 22 with hldef
  set L := C ^ 2 * l with hLdef
  set b := Real.log L + μ with hbdef
  set K0 := b ^ 2 / μ + μ / 4 with hK0
  refine ⟨μ / (8 * l ^ 2), by positivity, 2 * Real.exp (K0 / 2), ?_⟩
  intro r hr
  set k := Nat.log 22 r with hkdef
  have hk1 : 22 ^ k ≤ r := Nat.pow_log_le_self 22 (by omega)
  have hk2 : r < 22 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
  set T := ∑ i ∈ range k, i with hTdef
  have t := tower hu0 hu2 hE hC0 H1 H2 H3 k
  rw [← hTdef] at t
  -- powers as exponentials
  have e11 : (11 : ℝ) ^ T = Real.exp (T * μ) := by
    rw [hμdef, ← Real.log_pow, Real.exp_log (by positivity)]
  have eL : L ^ k = Real.exp (k * Real.log L) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hL k)]
  rw [e11, eL] at t
  have hw : u (22 ^ k) ^ 2 ≤ 4 * Real.exp (k * Real.log L - T * μ) := by
    rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
    exact t
  -- the logarithm of `r`
  set x := Real.log r with hxdef
  have hx0 : 0 ≤ x := Real.log_nonneg (by exact_mod_cast hr)
  have hx1 : x ≤ ((k : ℝ) + 1) * l := by
    have hr' : (r : ℝ) < (22 : ℝ) ^ (k + 1) := by exact_mod_cast hk2
    have := Real.log_lt_log (by positivity) hr'
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hx2 : x ^ 2 / l ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ hx0 hx1 2
    rw [mul_pow] at this
    exact this
  have h2c : μ / (8 * l ^ 2) * x ^ 2 * 2 ≤ μ * ((k : ℝ) + 1) ^ 2 / 4 := by
    have e : μ / (8 * l ^ 2) * x ^ 2 * 2 = μ / 4 * (x ^ 2 / l ^ 2) := by
      field_simp
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ μ / 4)
    linarith
  have hq : b * k - μ * (k : ℝ) ^ 2 / 4 ≤ b ^ 2 / μ := by
    rw [le_div_iff₀ hμ]
    nlinarith [sq_nonneg (b - μ * k / 2)]
  have hT := triangle k
  rw [← hTdef] at hT
  have hexp : (k : ℝ) * Real.log L - T * μ ≤ K0 - 2 * (μ / (8 * l ^ 2) * x ^ 2) := by
    have hbk : b * k = Real.log L * k + μ * k := by rw [hbdef]; ring
    nlinarith
  -- assemble
  have hur : u r ≤ u (22 ^ k) := anti H1 hk1
  have hsq : u r ^ 2 ≤ (2 * Real.exp (K0 / 2) * Real.exp (-(μ / (8 * l ^ 2)) * x ^ 2)) ^ 2 := by
    have e : (2 * Real.exp (K0 / 2) * Real.exp (-(μ / (8 * l ^ 2)) * x ^ 2)) ^ 2 =
        4 * Real.exp (K0 - 2 * (μ / (8 * l ^ 2) * x ^ 2)) := by
      rw [show K0 - 2 * (μ / (8 * l ^ 2) * x ^ 2) =
          (K0 / 2 + -(μ / (8 * l ^ 2)) * x ^ 2) + (K0 / 2 + -(μ / (8 * l ^ 2)) * x ^ 2) by ring,
        Real.exp_add, Real.exp_add]
      ring
    rw [e]
    calc u r ^ 2 ≤ u (22 ^ k) ^ 2 := pow_le_pow_left₀ (hu0 r) hur 2
      _ ≤ 4 * Real.exp (k * Real.log L - T * μ) := hw
      _ ≤ 4 * Real.exp (K0 - 2 * (μ / (8 * l ^ 2) * x ^ 2)) := by
          gcongr
  exact (pow_le_pow_iff_left₀ (hu0 r) (by positivity) two_ne_zero).mp hsq

#print axioms anti
#print axioms block
#print axioms geo_step
#print axioms tower
#print axioms triangle
#print axioms log_square_decay

end CollatzConjecture.LogSquareRecursion
