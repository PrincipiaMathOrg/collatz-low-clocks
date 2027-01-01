import Mathlib

/-!
# Level count of a cycle from the ratio of its odd points

Rossi's scaling law (n-2f84355760, n-bbcd8f9aa0) in exact form. Let `x` be a cycle of `K` odd
points with `2^(e i) x (i+1) = 3 x i + 1`, `S = Σ_{i<K} e i`, and `x i ≤ r x j` for all `i, j`.
Assume `r ≤ 2^L` and `r · 2^S < 2^L · 3^K`. Then, after re-phasing at some `i₀`, the cycle
follows an `L`-level template: `h i = ⌊iS/K⌋ - (T(i₀+i) - T i₀) ∈ [0, L-1]`, `h` is
`K`-periodic, and `e (i₀+i) + h (i+1) = (⌊(i+1)S/K⌋ - ⌊iS/K⌋) + h i`.

With `L = 2` and `r = 3` this is the template behind `TwoLevelNarrow`.
-/

namespace CollatzConjecture.CycleLevelCount

open Finset

theorem pow_core_gen {a j K S r L : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) (hr : r ≤ 2 ^ L)
    (h1 : 3 ^ j ≤ r * 2 ^ a) (hΛ : r * 2 ^ S < 2 ^ L * 3 ^ K) : j * S < L * K + a * K := by
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at h1; simp at h1
    · exact h
  have hA : (3 ^ j) ^ K ≤ r ^ K * 2 ^ (a * K) := by
    calc (3 ^ j) ^ K ≤ (r * 2 ^ a) ^ K := Nat.pow_le_pow_left h1 K
      _ = r ^ K * 2 ^ (a * K) := by rw [mul_pow, ← pow_mul]
  have hB : (r * 2 ^ S) ^ j < (2 ^ L * 3 ^ K) ^ j := Nat.pow_lt_pow_left hΛ (by omega)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hB
  have hC : 3 ^ (K * j) ≤ r ^ K * 2 ^ (a * K) := by
    rw [mul_comm K j, pow_mul]; exact hA
  have hD : 2 ^ (L * j) * r ^ K ≤ r ^ j * 2 ^ (L * K) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjK
    rw [pow_add, mul_add, pow_add]
    have : r ^ t ≤ 2 ^ (L * t) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hr t
    calc 2 ^ (L * j) * (r ^ j * r ^ t) = r ^ j * 2 ^ (L * j) * r ^ t := by ring
      _ ≤ r ^ j * 2 ^ (L * j) * 2 ^ (L * t) := Nat.mul_le_mul_left _ this
      _ = r ^ j * (2 ^ (L * j) * 2 ^ (L * t)) := by ring
  have hE : r ^ j * 2 ^ (S * j) < r ^ j * (2 ^ (L * K) * 2 ^ (a * K)) := by
    calc r ^ j * 2 ^ (S * j) < 2 ^ (L * j) * 3 ^ (K * j) := hB
      _ ≤ 2 ^ (L * j) * (r ^ K * 2 ^ (a * K)) := Nat.mul_le_mul_left _ hC
      _ = (2 ^ (L * j) * r ^ K) * 2 ^ (a * K) := by ring
      _ ≤ (r ^ j * 2 ^ (L * K)) * 2 ^ (a * K) := Nat.mul_le_mul_right _ hD
      _ = r ^ j * (2 ^ (L * K) * 2 ^ (a * K)) := by ring
  have hF := Nat.lt_of_mul_lt_mul_left hE
  rw [← pow_add] at hF
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hF
  linarith [mul_comm S j]

/-- **Level count from the ratio of the odd points.** -/
theorem levels_of_ratio {K S r L : ℕ} {x e : ℕ → ℕ} (hK : 0 < K)
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hS : ∑ i ∈ range K, e i = S)
    (hratio : ∀ i j, x i ≤ r * x j) (hrL : r ≤ 2 ^ L) (hΛ : r * 2 ^ S < 2 ^ L * 3 ^ K) (hL : 1 ≤ L) :
    ∃ i0 : ℕ, ∃ h : ℕ → ℕ, (∀ i, h i + 1 ≤ L) ∧ (∀ i, h (i + K) = h i) ∧
      ∀ i, e (i0 + i) + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i := by
  have xpos : ∀ i, 0 < x i := fun i => by have := hodd i; omega
  -- periodicity of `e`
  have eper : ∀ i, e (i + K) = e i := fun i => by
    have h1 := hstep (i + K)
    rw [hx i, show i + K + 1 = (i + 1) + K by ring, hx (i + 1), ← hstep i] at h1
    exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right (xpos _) h1)
  set T : ℕ → ℕ := fun i => ∑ l ∈ range i, e l with hTd
  have Tsucc : ∀ i, T (i + 1) = T i + e i := fun i => by simp only [hTd, sum_range_succ]
  have Tmono : ∀ i j, T i ≤ T (i + j) := fun i j => by
    induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, Tsucc]; omega
  have Tper : ∀ i, T (i + K) = T i + S := fun i => by
    induction i with
    | zero => simp only [zero_add, hTd, hS]; simp
    | succ i ih =>
      rw [show i + 1 + K = (i + K) + 1 by ring, Tsucc, ih, eper, Tsucc]; ring
  -- lower product bound
  have Lb : ∀ i j, 3 ^ j * x i ≤ 2 ^ (T (i + j) - T i) * x (i + j) := fun i j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have hm := Tmono i j
      have h2 : T (i + (j + 1)) - T i = (T (i + j) - T i) + e (i + j) := by
        rw [← add_assoc, Tsucc]; omega
      rw [h2, ← add_assoc]
      have h3 := hstep (i + j)
      calc 3 ^ (j + 1) * x i = 3 * (3 ^ j * x i) := by ring
        _ ≤ 3 * (2 ^ (T (i + j) - T i) * x (i + j)) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (T (i + j) - T i) * (3 * x (i + j)) := by ring
        _ ≤ 2 ^ (T (i + j) - T i) * (3 * x (i + j) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ = 2 ^ (T (i + j) - T i) * 2 ^ e (i + j) * x (i + j + 1) := by rw [← h3]; ring
        _ = 2 ^ (T (i + j) - T i + e (i + j)) * x (i + j + 1) := by rw [pow_add]
  -- the integer clock `D`
  set D : ℕ → ℤ := fun i => (i : ℤ) * S - K * T i with hDd
  have Dper : ∀ i, D (i + K) = D i := fun i => by
    simp only [hDd, Tper]; push_cast; ring
  have Dmod : ∀ i, D i = D (i % K) := fun i => by
    conv_lhs => rw [← Nat.mod_add_div i K]
    generalize i / K = q
    induction q with
    | zero => simp
    | succ q ih => rw [show i % K + K * (q + 1) = (i % K + K * q) + K by ring, Dper, ih]
  obtain ⟨i0, -, hmin⟩ := exists_min_image (range K) D ⟨0, mem_range.2 hK⟩
  have hmin' : ∀ i, D i0 ≤ D i := fun i => by
    rw [Dmod i]; exact hmin _ (mem_range.2 (Nat.mod_lt i hK))
  -- the re-phased data
  set T' : ℕ → ℕ := fun i => T (i0 + i) - T i0 with hT'd
  have T'succ : ∀ i, T' (i + 1) = T' i + e (i0 + i) := fun i => by
    simp only [hT'd]; have := Tmono i0 i; rw [← add_assoc, Tsucc]; omega
  have T'per : ∀ i, T' (i + K) = T' i + S := fun i => by
    simp only [hT'd]; have := Tmono i0 i; rw [← add_assoc, Tper]; omega
  have Ddiff : ∀ i, D (i0 + i) - D i0 = (i : ℤ) * S - K * T' i := fun i => by
    simp only [hDd, hT'd]; have := Tmono i0 i; push_cast [this]; ring
  have lowr : ∀ i, K * T' i ≤ i * S := fun i => by
    have := hmin' (i0 + i); rw [← sub_nonneg, Ddiff] at this
    have h' : ((K * T' i : ℕ) : ℤ) ≤ ((i * S : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast h'
  have upr : ∀ i, i * S < K * (T' i + L) := fun i => by
    have hr : D (i0 + i) = D (i0 + i % K) := by
      rw [Dmod (i0 + i), Dmod (i0 + i % K)]; congr 1; simp [Nat.add_mod]
    have keyN : ∀ j, j < K → j * S < K * (T' j + L) := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0]; simp only [hT'd, add_zero, Nat.sub_self, zero_mul, zero_add]; nlinarith [Nat.mul_pos hK hL]
      have hL0 := Lb i0 j
      have hr2 := hratio (i0 + j) i0
      have h1 : 3 ^ j ≤ r * 2 ^ (T' j) := by
        have : 3 ^ j * x i0 ≤ (r * 2 ^ (T' j)) * x i0 := by
          calc 3 ^ j * x i0 ≤ 2 ^ (T' j) * x (i0 + j) := hL0
            _ ≤ 2 ^ (T' j) * (r * x i0) := Nat.mul_le_mul_left _ hr2
            _ = (r * 2 ^ (T' j)) * x i0 := by ring
        exact Nat.le_of_mul_le_mul_right this (xpos i0)
      have := pow_core_gen h0 hj.le hrL h1 hΛ
      rw [mul_add, mul_comm K (T' j)]; linarith
    have kN := keyN (i % K) (Nat.mod_lt i hK)
    have kZ : ((i % K : ℕ) : ℤ) * (S : ℤ) < (K : ℤ) * ((T' (i % K) : ℕ) + L) := by
      exact_mod_cast kN
    have e1 := Ddiff i
    have e2 := Ddiff (i % K)
    rw [hr] at e1
    have h' : ((i * S : ℕ) : ℤ) < ((K * (T' i + L) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast h'
  set h : ℕ → ℕ := fun i => i * S / K - T' i with hhd
  have hlo : ∀ i, T' i ≤ i * S / K := fun i =>
    (Nat.le_div_iff_mul_le hK).2 (by rw [mul_comm (T' i) K]; exact lowr i)
  have hhi : ∀ i, i * S / K < T' i + L := fun i =>
    (Nat.div_lt_iff_lt_mul hK).2 (by rw [mul_comm (T' i + L) K]; exact upr i)
  refine ⟨i0, h, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [hhd]; have := hlo i; have := hhi i; omega
  · simp only [hhd]
    rw [T'per, show (i + K) * S = i * S + S * K by ring, Nat.add_mul_div_right _ _ hK]
    omega
  · simp only [hhd]
    have a := hlo i
    have b := hlo (i + 1)
    have c := hhi i
    have d : i * S / K ≤ (i + 1) * S / K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ i))
    have f := T'succ i
    omega

end CollatzConjecture.CycleLevelCount
