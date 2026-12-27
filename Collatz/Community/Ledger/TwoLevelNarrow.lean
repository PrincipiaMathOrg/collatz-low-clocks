import Mathlib
import Collatz.Community.Ledger.TwoLevelUpTo2000

/-!
# Narrow cycles are two-level

`no_narrow_cycle`: let `x` be a cycle of `K` distinct odd points with
`2^(e i) x (i+1) = 3 x i + 1` and `S = Σ_{i<K} e i`. Suppose the points lie within a factor
`3` of one another (`x i ≤ 3 x j`), and `3 · 2^S < 4 · 3^K`. Then `10^10 ≤ K ≤ 10^2000` is
impossible.

Proof. Choose the phase `i₀` minimizing `D i = i S - K T i`, where `T i = Σ_{l<i} e l`. Then
`D (i₀ + j) - D i₀ ≥ 0`. From `3^j x i₀ ≤ 2^(T(i₀+j)-T i₀) x (i₀+j)`, the ratio bound and the
bound on `S`, also `D (i₀ + j) - D i₀ < 2K`. So `⌊jS/K⌋ - (T(i₀+j) - T i₀) ∈ {0,1}`, which is
the two-level template of `TwoLevelUpTo2000`. Here the template hypothesis is replaced by the
ratio bound together with `3 · 2^S < 4 · 3^K`.
-/

namespace CollatzConjecture.TwoLevelNarrow

open Finset

theorem pow_core {a j K S : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) (h1 : 3 ^ j ≤ 3 * 2 ^ a)
    (hΛ : 3 * 2 ^ S < 4 * 3 ^ K) : j * S < 2 * K + a * K := by
  have hA : (3 ^ j) ^ K ≤ 3 ^ K * 2 ^ (a * K) := by
    calc (3 ^ j) ^ K ≤ (3 * 2 ^ a) ^ K := Nat.pow_le_pow_left h1 K
      _ = 3 ^ K * 2 ^ (a * K) := by rw [mul_pow, ← pow_mul]
  have hB : (3 * 2 ^ S) ^ j < (4 * 3 ^ K) ^ j := Nat.pow_lt_pow_left hΛ (by omega)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hB
  have hC : 3 ^ (K * j) ≤ 3 ^ K * 2 ^ (a * K) := by
    rw [mul_comm K j, pow_mul]; exact hA
  have hD : 4 ^ j * 3 ^ K ≤ 3 ^ j * 4 ^ K := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjK
    rw [pow_add, pow_add]
    have : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
    calc 4 ^ j * (3 ^ j * 3 ^ r) = 3 ^ j * 4 ^ j * 3 ^ r := by ring
      _ ≤ 3 ^ j * 4 ^ j * 4 ^ r := Nat.mul_le_mul_left _ this
      _ = 3 ^ j * (4 ^ j * 4 ^ r) := by ring
  have hE : 3 ^ j * 2 ^ (S * j) < 3 ^ j * (2 ^ (2 * K) * 2 ^ (a * K)) := by
    calc 3 ^ j * 2 ^ (S * j) < 4 ^ j * 3 ^ (K * j) := hB
      _ ≤ 4 ^ j * (3 ^ K * 2 ^ (a * K)) := Nat.mul_le_mul_left _ hC
      _ = (4 ^ j * 3 ^ K) * 2 ^ (a * K) := by ring
      _ ≤ (3 ^ j * 4 ^ K) * 2 ^ (a * K) := Nat.mul_le_mul_right _ hD
      _ = 3 ^ j * (2 ^ (2 * K) * 2 ^ (a * K)) := by
        rw [pow_mul 2 2 K]; norm_num; ring
  have hF := Nat.lt_of_mul_lt_mul_left hE
  rw [← pow_add] at hF
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hF
  linarith [mul_comm S j]

/-- **No narrow cycle with `10^10 ≤ K ≤ 10^2000`.** -/
theorem no_narrow_cycle {K S : ℕ} {x e : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hS : ∑ i ∈ range K, e i = S)
    (hratio : ∀ i j, x i ≤ 3 * x j) (hΛ : 3 * 2 ^ S < 4 * 3 ^ K)
    (hK1 : 10 ^ 10 ≤ K) (hK2 : K ≤ 10 ^ 2000) : False := by
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hK1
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
  have L : ∀ i j, 3 ^ j * x i ≤ 2 ^ (T (i + j) - T i) * x (i + j) := fun i j => by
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
  have upr : ∀ i, i * S < K * (T' i + 2) := fun i => by
    have hr : D (i0 + i) = D (i0 + i % K) := by
      rw [Dmod (i0 + i), Dmod (i0 + i % K)]; congr 1; simp [Nat.add_mod]
    have keyN : ∀ j, j < K → j * S < K * (T' j + 2) := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0]; simp only [hT'd, add_zero, Nat.sub_self, zero_mul, zero_add]; omega
      have hL := L i0 j
      have hr2 := hratio (i0 + j) i0
      have h1 : 3 ^ j ≤ 3 * 2 ^ (T' j) := by
        have : 3 ^ j * x i0 ≤ (3 * 2 ^ (T' j)) * x i0 := by
          calc 3 ^ j * x i0 ≤ 2 ^ (T' j) * x (i0 + j) := hL
            _ ≤ 2 ^ (T' j) * (3 * x i0) := Nat.mul_le_mul_left _ hr2
            _ = (3 * 2 ^ (T' j)) * x i0 := by ring
        exact Nat.le_of_mul_le_mul_right this (xpos i0)
      have := pow_core h0 hj.le h1 hΛ
      rw [mul_add, mul_comm K (T' j)]; linarith
    have kN := keyN (i % K) (Nat.mod_lt i hK)
    have kZ : ((i % K : ℕ) : ℤ) * (S : ℤ) < (K : ℤ) * ((T' (i % K) : ℕ) + 2) := by
      exact_mod_cast kN
    have e1 := Ddiff i
    have e2 := Ddiff (i % K)
    rw [hr] at e1
    have h' : ((i * S : ℕ) : ℤ) < ((K * (T' i + 2) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast h'
  set h : ℕ → ℕ := fun i => i * S / K - T' i with hhd
  have hlo : ∀ i, T' i ≤ i * S / K := fun i =>
    (Nat.le_div_iff_mul_le hK).2 (by rw [mul_comm (T' i) K]; exact lowr i)
  have hhi : ∀ i, i * S / K < T' i + 2 := fun i =>
    (Nat.div_lt_iff_lt_mul hK).2 (by rw [mul_comm (T' i + 2) K]; exact upr i)
  refine TwoLevelUpTo2000.no_two_level_cycle (x := fun i => x (i0 + i))
    (e := fun i => e (i0 + i)) (h := h) (S := S) (fun i => ?_) (fun i => hodd _)
    (fun i j hij => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) hK1 hK2
  · show x (i0 + (i + K)) = x (i0 + i); rw [← add_assoc, hx]
  · have := hinj _ _ hij
    exact Nat.ModEq.add_left_cancel' i0 this
  · show 2 ^ e (i0 + i) * x (i0 + (i + 1)) = 3 * x (i0 + i) + 1
    rw [← add_assoc]; exact hstep _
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

end CollatzConjecture.TwoLevelNarrow
