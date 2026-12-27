import Mathlib
import Collatz.Community.Ledger.ParityVectorCount

/-! # Few residues have a non-contracting parity word (Terras)

Call `n < 2^k` *bad* at level `k` if its first `k` shortcut steps contain `e` odd steps with
`2^k ≤ 3^e` (so the coefficient of `T^k` on the class `n + 2^k t` is not below `2^k`).
`3^e ≥ 2^k` forces `5k ≤ 8e` (`five_le_eight`, as `3^5 < 2^8`). Weighting each residue by
`3^e 2^(k-e)` gives total `5^k` (`weight_sum`, from `ParityVectorCount.card_odd_count` and the
binomial theorem), and a bad residue has `(3^e 2^(k-e))^8 ≥ 1944^k` (`weight_bad`). Hence
`bad_count`: `(#bad)^8 · 1944^k ≤ 390625^k`, i.e. `(#bad / 2^k)^8 ≤ (390625/497664)^k`, which
tends to `0`. -/

namespace CollatzConjecture.TerrasBadCount


open CollatzConjecture Finset

/-- Odd steps among the first `k` shortcut steps. -/
abbrev odd (k n : ℕ) : ℕ := ∑ i ∈ range k, shortcutStep^[i] n % 2

/-- The weight `3^e 2^(k-e)` of a residue with `e` odd steps. -/
abbrev weight (k n : ℕ) : ℕ := 3 ^ odd k n * 2 ^ (k - odd k n)

theorem odd_le (k n : ℕ) : odd k n ≤ k := by
  calc odd k n ≤ ∑ _i ∈ range k, 1 :=
        sum_le_sum fun i _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    _ = k := by simp

theorem weight_sum (k : ℕ) : ∑ n ∈ range (2 ^ k), weight k n = 5 ^ k := by
  rw [← sum_fiberwise_of_maps_to (g := fun n => odd k n) (t := range (k + 1))
    (fun n _ => mem_range.2 (Nat.lt_succ_of_le (odd_le k n)))]
  have h : ∀ e ∈ range (k + 1), ∑ n ∈ (range (2 ^ k)).filter (fun n => odd k n = e),
      weight k n = k.choose e * (3 ^ e * 2 ^ (k - e)) := by
    intro e _
    rw [sum_congr rfl (g := fun _ => 3 ^ e * 2 ^ (k - e))
      (fun n hn => by simp only [weight, (mem_filter.1 hn).2]), sum_const, smul_eq_mul]
    congr 1
    exact ParityVectorCount.card_odd_count k e
  rw [sum_congr rfl h, show (5 : ℕ) = 3 + 2 by norm_num, add_pow]
  exact sum_congr rfl fun e _ => by rw [Nat.cast_id]; ring

theorem five_le_eight {k e : ℕ} (h : 2 ^ k ≤ 3 ^ e) : 5 * k ≤ 8 * e := by
  by_contra hlt
  have h1 : (2 ^ k) ^ 8 ≤ (3 ^ e) ^ 8 := Nat.pow_le_pow_left h 8
  have h2 : (3 ^ e) ^ 8 < (2 ^ k) ^ 8 := calc
    (3 ^ e) ^ 8 = 3 ^ (e * 8) := (pow_mul 3 e 8).symm
    _ < 3 ^ (k * 5) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    _ = (3 ^ 5) ^ k := by rw [mul_comm, pow_mul]
    _ ≤ (2 ^ 8) ^ k := Nat.pow_le_pow_left (by norm_num) k
    _ = (2 ^ k) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
  omega

theorem weight_bad {k e : ℕ} (h : 5 * k ≤ 8 * e) (he : e ≤ k) :
    1944 ^ k ≤ (3 ^ e * 2 ^ (k - e)) ^ 8 := by
  obtain ⟨d, hd⟩ : ∃ d, 8 * e = 5 * k + d := ⟨8 * e - 5 * k, by omega⟩
  have e1 : 8 * (k - e) + d = 3 * k := by omega
  calc 1944 ^ k = 3 ^ (5 * k) * 2 ^ (3 * k) := by
        rw [pow_mul, pow_mul, ← mul_pow]; norm_num
    _ = 3 ^ (5 * k) * (2 ^ (8 * (k - e)) * 2 ^ d) := by rw [← pow_add, e1]
    _ ≤ 3 ^ (5 * k) * (2 ^ (8 * (k - e)) * 3 ^ d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) d))
    _ = 3 ^ (8 * e) * 2 ^ (8 * (k - e)) := by rw [hd, pow_add]; ring
    _ = (3 ^ e * 2 ^ (k - e)) ^ 8 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e 8, mul_comm (k - e) 8]

/-- **Terras count.** The bad residues at level `k` satisfy `(#bad)^8 · 1944^k ≤ 390625^k`. -/
theorem bad_count (k : ℕ) :
    ((range (2 ^ k)).filter (fun n => 2 ^ k ≤ 3 ^ odd k n)).card ^ 8 * 1944 ^ k ≤
      390625 ^ k := by
  set B := (range (2 ^ k)).filter (fun n => 2 ^ k ≤ 3 ^ odd k n)
  rcases B.eq_empty_or_nonempty with h | h
  · rw [h]
    simp
  obtain ⟨n₀, hn₀, hmin⟩ := B.exists_min_image (weight k) h
  have hsum : B.card * weight k n₀ ≤ 5 ^ k := calc
    B.card * weight k n₀ = ∑ _n ∈ B, weight k n₀ := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ n ∈ B, weight k n := sum_le_sum hmin
    _ ≤ ∑ n ∈ range (2 ^ k), weight k n := sum_le_sum_of_subset (filter_subset _ _)
    _ = 5 ^ k := weight_sum k
  have hw : 1944 ^ k ≤ weight k n₀ ^ 8 :=
    weight_bad (five_le_eight (mem_filter.1 hn₀).2) (odd_le k n₀)
  calc B.card ^ 8 * 1944 ^ k ≤ B.card ^ 8 * weight k n₀ ^ 8 := Nat.mul_le_mul_left _ hw
    _ = (B.card * weight k n₀) ^ 8 := (mul_pow _ _ _).symm
    _ ≤ (5 ^ k) ^ 8 := Nat.pow_le_pow_left hsum 8
    _ = 390625 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

end CollatzConjecture.TerrasBadCount
