import Mathlib
import Collatz.Community.Ledger.TwoLevelNarrow

/-!
# Level count of a cycle from its max/min ratio (any number of levels)

Generalizes `TwoLevelNarrow` (svenullrich) from two levels to `L` levels.

`levels_of_ratio`: let `x` be a `K`-periodic positive sequence with
`2^(e i) x (i+1) = 3 x i + 1`, `S = Σ_{i<K} e i` and `T i = Σ_{l<i} e l`. If
`x i ≤ R · x j` for all `i, j`, `R ≤ 2^L` and `R · 2^S < 2^L · 3^K`, then some phase `i₀`
satisfies, for every `j`,
`K (T(i₀+j) - T i₀) ≤ j S < K (T(i₀+j) - T i₀ + L)`,
i.e. `⌊jS/K⌋ - (T(i₀+j) - T i₀) ∈ {0, …, L-1}`: the cycle follows an `L`-level template.

`lambda_of_min`: if every `x i ≥ m > 0`, then `2^S (3m)^K ≤ 3^K (3m+1)^K`. Hence
`R (3m+1)^K < 2^L (3m)^K` gives the hypothesis `R · 2^S < 2^L · 3^K`.

`levels_of_min_ratio` combines the two. This makes rigorous one direction of the level-count
scaling of n-2f84355760 (Rossi) and n-9089c7c6c2: a cycle with extremes `m, M = R m` and
`R (1 + 1/(3m))^K < 2^L` follows an `L`-level template. For `R = 3`, `L = 2` this is the
hypothesis of `TwoLevelNarrow.no_narrow_cycle`.
-/

namespace CollatzConjecture.LevelsOfRatio

open Finset

/-- The power inequality: `3^j ≤ R 2^a`, `R ≤ 2^L`, `R 2^S < 2^L 3^K`, `1 ≤ j ≤ K`
give `j S < K (a + L)`. -/
theorem pow_core {a j K S R L : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) (h1 : 3 ^ j ≤ R * 2 ^ a)
    (hRL : R ≤ 2 ^ L) (hΛ : R * 2 ^ S < 2 ^ L * 3 ^ K) : j * S < K * (a + L) := by
  have hR : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h] at h1; simp at h1
    · exact h
  -- (3^j)^K ≤ R^K 2^(aK)
  have hA : 3 ^ (K * j) ≤ R ^ K * 2 ^ (a * K) := by
    calc 3 ^ (K * j) = (3 ^ j) ^ K := by rw [mul_comm K j, pow_mul]
      _ ≤ (R * 2 ^ a) ^ K := Nat.pow_le_pow_left h1 K
      _ = R ^ K * 2 ^ (a * K) := by rw [mul_pow, ← pow_mul]
  -- (R 2^S)^j < (2^L 3^K)^j
  have hB : R ^ j * 2 ^ (S * j) < 2 ^ (L * j) * 3 ^ (K * j) := by
    have := Nat.pow_lt_pow_left hΛ (by omega : j ≠ 0)
    rwa [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at this
  -- 2^(Lj) R^K ≤ R^j 2^(LK)
  have hD : 2 ^ (L * j) * R ^ K ≤ R ^ j * 2 ^ (L * K) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjK
    have : R ^ r ≤ 2 ^ (L * r) := by rw [pow_mul]; exact Nat.pow_le_pow_left hRL r
    rw [pow_add, mul_add, pow_add]
    calc 2 ^ (L * j) * (R ^ j * R ^ r) = R ^ j * 2 ^ (L * j) * R ^ r := by ring
      _ ≤ R ^ j * 2 ^ (L * j) * 2 ^ (L * r) := Nat.mul_le_mul_left _ this
      _ = R ^ j * (2 ^ (L * j) * 2 ^ (L * r)) := by ring
  have hE : R ^ j * 2 ^ (S * j) < R ^ j * 2 ^ (L * K + a * K) := by
    calc R ^ j * 2 ^ (S * j) < 2 ^ (L * j) * 3 ^ (K * j) := hB
      _ ≤ 2 ^ (L * j) * (R ^ K * 2 ^ (a * K)) := Nat.mul_le_mul_left _ hA
      _ = (2 ^ (L * j) * R ^ K) * 2 ^ (a * K) := by ring
      _ ≤ (R ^ j * 2 ^ (L * K)) * 2 ^ (a * K) := Nat.mul_le_mul_right _ hD
      _ = R ^ j * 2 ^ (L * K + a * K) := by rw [pow_add]; ring
  have hF := Nat.lt_of_mul_lt_mul_left hE
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hF
  nlinarith [mul_comm S j]

/-- **L-level template from a ratio bound.** -/
theorem levels_of_ratio {K S R L : ℕ} {x e : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hpos : ∀ i, 0 < x i)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hS : ∑ i ∈ range K, e i = S)
    (hratio : ∀ i j, x i ≤ R * x j) (hRL : R ≤ 2 ^ L) (hΛ : R * 2 ^ S < 2 ^ L * 3 ^ K)
    (hK : 0 < K) (hL0 : 0 < L) :
    ∃ i0, ∀ j, K * (∑ l ∈ range (i0 + j), e l - ∑ l ∈ range i0, e l) ≤ j * S ∧
      j * S < K * (∑ l ∈ range (i0 + j), e l - ∑ l ∈ range i0, e l + L) := by
  have eper : ∀ i, e (i + K) = e i := fun i => by
    have h1 := hstep (i + K)
    rw [hx i, show i + K + 1 = (i + 1) + K by ring, hx (i + 1), ← hstep i] at h1
    exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right (hpos _) h1)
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
  have Lw : ∀ i j, 3 ^ j * x i ≤ 2 ^ (T (i + j) - T i) * x (i + j) := fun i j => by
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
  set T' : ℕ → ℕ := fun i => T (i0 + i) - T i0 with hT'd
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
      · subst h0
        have hL := hL0
        simp only [zero_mul]; positivity
      have hL := Lw i0 j
      have hr2 := hratio (i0 + j) i0
      have h1 : 3 ^ j ≤ R * 2 ^ (T' j) := by
        have : 3 ^ j * x i0 ≤ (R * 2 ^ (T' j)) * x i0 := by
          calc 3 ^ j * x i0 ≤ 2 ^ (T' j) * x (i0 + j) := hL
            _ ≤ 2 ^ (T' j) * (R * x i0) := Nat.mul_le_mul_left _ hr2
            _ = (R * 2 ^ (T' j)) * x i0 := by ring
        exact Nat.le_of_mul_le_mul_right this (hpos i0)
      exact pow_core h0 hj.le h1 hRL hΛ
    have kN := keyN (i % K) (Nat.mod_lt i hK)
    have kZ : ((i % K : ℕ) : ℤ) * (S : ℤ) < (K : ℤ) * ((T' (i % K) : ℕ) + L) := by
      exact_mod_cast kN
    have e1 := Ddiff i
    have e2 := Ddiff (i % K)
    rw [hr] at e1
    have h' : ((i * S : ℕ) : ℤ) < ((K * (T' i + L) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast h'
  exact ⟨i0, fun j => ⟨lowr j, upr j⟩⟩

/-- The product identity `2^S ∏ x = ∏ (3x+1)` over one period. -/
theorem prod_identity {K S : ℕ} {x e : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hpos : ∀ i, 0 < x i)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hS : ∑ i ∈ range K, e i = S) :
    2 ^ S * ∏ i ∈ range K, x i = ∏ i ∈ range K, (3 * x i + 1) := by
  have hshift : ∏ i ∈ range K, x (i + 1) = ∏ i ∈ range K, x i := by
    have h1 := prod_range_succ (fun i => x i) K
    have h2 := prod_range_succ' (fun i => x i) K
    have hK0 : x K = x 0 := by simpa using hx 0
    rw [h1, hK0] at h2
    exact (Nat.eq_of_mul_eq_mul_right (hpos 0) h2).symm
  calc 2 ^ S * ∏ i ∈ range K, x i = (∏ i ∈ range K, 2 ^ e i) * ∏ i ∈ range K, x (i + 1) := by
        rw [hshift, prod_pow_eq_pow_sum, hS]
    _ = ∏ i ∈ range K, (2 ^ e i * x (i + 1)) := prod_mul_distrib.symm
    _ = _ := prod_congr rfl fun i _ => hstep i

/-- From a lower bound `m` on the cycle: `2^S (3m)^K ≤ 3^K (3m+1)^K`. -/
theorem lambda_of_min {K S m : ℕ} {x e : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hm : 0 < m) (hmin : ∀ i, m ≤ x i)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hS : ∑ i ∈ range K, e i = S) :
    2 ^ S * (3 * m) ^ K ≤ 3 ^ K * (3 * m + 1) ^ K := by
  have hP := prod_identity hx (fun i => lt_of_lt_of_le hm (hmin i)) hstep hS
  have hpos : 0 < ∏ i ∈ range K, x i := prod_pos fun i _ => lt_of_lt_of_le hm (hmin i)
  -- termwise (3x+1)(3m) ≤ 3x(3m+1)
  have hterm : ∏ i ∈ range K, ((3 * x i + 1) * (3 * m)) ≤
      ∏ i ∈ range K, (3 * x i * (3 * m + 1)) :=
    prod_le_prod' fun i _ => by have := hmin i; nlinarith
  have e1 : ∏ i ∈ range K, ((3 * x i + 1) * (3 * m)) =
      (∏ i ∈ range K, (3 * x i + 1)) * (3 * m) ^ K := by
    rw [prod_mul_distrib, prod_const, card_range]
  have e2 : ∏ i ∈ range K, (3 * x i * (3 * m + 1)) =
      3 ^ K * (∏ i ∈ range K, x i) * (3 * m + 1) ^ K := by
    rw [prod_mul_distrib, prod_const, card_range, prod_mul_distrib, prod_const, card_range]
  rw [e1, e2, ← hP] at hterm
  have : (2 ^ S * (3 * m) ^ K) * ∏ i ∈ range K, x i ≤
      (3 ^ K * (3 * m + 1) ^ K) * ∏ i ∈ range K, x i := by
    calc (2 ^ S * (3 * m) ^ K) * ∏ i ∈ range K, x i
        = (2 ^ S * ∏ i ∈ range K, x i) * (3 * m) ^ K := by ring
      _ ≤ (3 ^ K * ∏ i ∈ range K, x i) * (3 * m + 1) ^ K := hterm
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

/-- **L-level template from the cycle extremes.** With minimum `m`, ratio `R` and
`R (3m+1)^K < 2^L (3m)^K`, the cycle follows an `L`-level template. -/
theorem levels_of_min_ratio {K S R L m : ℕ} {x e : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hm : 0 < m) (hmin : ∀ i, m ≤ x i)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hS : ∑ i ∈ range K, e i = S)
    (hratio : ∀ i j, x i ≤ R * x j) (hRL : R ≤ 2 ^ L)
    (hgap : R * (3 * m + 1) ^ K < 2 ^ L * (3 * m) ^ K) (hK : 0 < K) (hL0 : 0 < L) :
    ∃ i0, ∀ j, K * (∑ l ∈ range (i0 + j), e l - ∑ l ∈ range i0, e l) ≤ j * S ∧
      j * S < K * (∑ l ∈ range (i0 + j), e l - ∑ l ∈ range i0, e l + L) := by
  have hl := lambda_of_min hx hm hmin hstep hS
  have hΛ : R * 2 ^ S < 2 ^ L * 3 ^ K := by
    have h3m : 0 < (3 * m) ^ K := by positivity
    have : (R * 2 ^ S) * (3 * m) ^ K < (2 ^ L * 3 ^ K) * (3 * m) ^ K := by
      calc (R * 2 ^ S) * (3 * m) ^ K = R * (2 ^ S * (3 * m) ^ K) := by ring
        _ ≤ R * (3 ^ K * (3 * m + 1) ^ K) := Nat.mul_le_mul_left _ hl
        _ = 3 ^ K * (R * (3 * m + 1) ^ K) := by ring
        _ < 3 ^ K * (2 ^ L * (3 * m) ^ K) :=
            Nat.mul_lt_mul_of_pos_left hgap (by positivity)
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  exact levels_of_ratio hx (fun i => lt_of_lt_of_le hm (hmin i)) hstep hS hratio hRL hΛ hK hL0

/-- `TwoLevelNarrow.no_narrow_cycle` with its hypothesis `3 · 2^S < 4 · 3^K` derived from a
lower bound `m` on the cycle: `3 (3m+1)^K < 4 (3m)^K` suffices (for instance
`K < 0.86 m`). -/
theorem no_narrow_cycle_of_min {K S m : ℕ} {x e : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hS : ∑ i ∈ range K, e i = S)
    (hratio : ∀ i j, x i ≤ 3 * x j) (hm : 0 < m) (hmin : ∀ i, m ≤ x i)
    (hgap : 3 * (3 * m + 1) ^ K < 4 * (3 * m) ^ K)
    (hK1 : 10 ^ 10 ≤ K) (hK2 : K ≤ 10 ^ 2000) : False := by
  have hl := lambda_of_min hx hm hmin hstep hS
  have hΛ : 3 * 2 ^ S < 4 * 3 ^ K := by
    have : (3 * 2 ^ S) * (3 * m) ^ K < (4 * 3 ^ K) * (3 * m) ^ K := by
      calc (3 * 2 ^ S) * (3 * m) ^ K = 3 * (2 ^ S * (3 * m) ^ K) := by ring
        _ ≤ 3 * (3 ^ K * (3 * m + 1) ^ K) := Nat.mul_le_mul_left _ hl
        _ = 3 ^ K * (3 * (3 * m + 1) ^ K) := by ring
        _ < 3 ^ K * (4 * (3 * m) ^ K) := Nat.mul_lt_mul_of_pos_left hgap (by positivity)
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  exact TwoLevelNarrow.no_narrow_cycle hx hodd hinj hstep hS hratio hΛ hK1 hK2

end CollatzConjecture.LevelsOfRatio

#print axioms CollatzConjecture.LevelsOfRatio.levels_of_ratio
#print axioms CollatzConjecture.LevelsOfRatio.levels_of_min_ratio
#print axioms CollatzConjecture.LevelsOfRatio.no_narrow_cycle_of_min
