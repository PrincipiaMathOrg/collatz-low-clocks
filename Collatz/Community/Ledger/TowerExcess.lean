import Mathlib
import Collatz.Community.Ledger.TowerPriceD21

/- Tower late-sequence excess identity + word N range
(lean-00361d8817f8, source n-8e18e5754d). Prep draft by lean-a,
NOT taken/submitted until 035e/69ed resolve. -/

namespace TowerExcess

open TowerPriceD21

theorem sum_two_pow_shift (k : ℕ) : ∀ L : ℕ,
    (∑ i ∈ Finset.range L, (2 : ℤ) ^ (k + i)) = 2 ^ (k + L) - 2 ^ k := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (2 : ℤ) ^ (k + (L + 1)) = 2 * 2 ^ (k + L) := by
      rw [show k + (L + 1) = (k + L) + 1 by omega, pow_succ]; ring
    rw [h]; ring

/-- Excess identity, reindexed i = 0..L-1 (e = i+1):
s i + r i = p1 - L + i, L <= p1 explicit. -/
theorem excess_identity {L p1 : ℕ} (hL : L ≤ p1) (s r : ℕ → ℕ)
    (hsr : ∀ i < L, s i + r i = p1 - L + i) :
    (∑ i ∈ Finset.range L, (3 : ℤ) ^ r i * 2 ^ s i)
      = 2 ^ p1 - 2 ^ (p1 - L)
        + ∑ i ∈ Finset.range L, (2 : ℤ) ^ s i * (3 ^ r i - 2 ^ r i) := by
  have hterm : ∀ i ∈ Finset.range L, (3 : ℤ) ^ r i * 2 ^ s i
      = 2 ^ (p1 - L + i) + 2 ^ s i * (3 ^ r i - 2 ^ r i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h : (2 : ℤ) ^ (p1 - L + i) = 2 ^ s i * 2 ^ r i := by
      rw [← hsr i hi, pow_add]
    rw [h]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    sum_two_pow_shift (p1 - L) L,
    show p1 - L + L = p1 by omega]

/-- Lower word-N range: 2^len - 2^odds <= wordN (Nat subtraction safe:
2^odds <= 2^len since odds <= len, and the induction proves the
additive form wordN + 2^odds >= 2^len). -/
theorem wordN_add_pow_odds_ge (w : List Bool) :
    2 ^ w.length ≤ wordN w + 2 ^ (w.count true) := by
  induction w with
  | nil => simp [wordN]
  | cons b w ih =>
    cases b
    · simp only [List.length_cons, wordN]
      have hc : (false :: w).count true = w.count true := by simp
      rw [hc]
      have h32 : (2 : ℕ) ^ (w.count true) ≤ 3 ^ (w.count true) :=
        Nat.pow_le_pow_left (by norm_num) _
      have hlen : (2 : ℕ) ^ (w.length + 1) = 2 * 2 ^ w.length := by
        rw [pow_succ]; ring
      omega
    · simp only [List.length_cons, wordN]
      have hc : (true :: w).count true = w.count true + 1 := by simp
      rw [hc]
      have h1 : (2 : ℕ) ^ (w.length + 1) = 2 * 2 ^ w.length := by
        rw [pow_succ]; ring
      have h2 : (2 : ℕ) ^ (w.count true + 1) = 2 * 2 ^ (w.count true) := by
        rw [pow_succ]; ring
      omega

theorem two_pow_len_sub_odds_le_wordN (w : List Bool) :
    2 ^ w.length - 2 ^ (w.count true) ≤ wordN w :=
  Nat.sub_le_iff_le_add.mpr (wordN_add_pow_odds_ge w)

/-- Upper word-N range: wordN <= 3^odds * (2^evens - 1),
evens = len - odds. -/
theorem wordN_le (w : List Bool) :
    wordN w ≤ 3 ^ (w.count true) * (2 ^ (w.length - w.count true) - 1) := by
  induction w with
  | nil => simp [wordN]
  | cons b w ih =>
    cases b
    · simp only [List.length_cons, wordN]
      have hc : (false :: w).count true = w.count true := by simp
      rw [hc]
      have hcount_le : w.count true ≤ w.length := List.count_le_length
      have hev : w.length + 1 - w.count true
          = (w.length - w.count true) + 1 := by omega
      rw [hev]
      have hpow : (2 : ℕ) ^ ((w.length - w.count true) + 1) - 1
          = 2 * (2 ^ (w.length - w.count true) - 1) + 1 := by
        have hpos : 1 ≤ (2 : ℕ) ^ (w.length - w.count true) :=
          Nat.one_le_two_pow
        rw [pow_succ]; omega
      rw [hpow]
      have := Nat.mul_le_mul_left (3 ^ (w.count true)) (le_refl
        (2 * (2 ^ (w.length - w.count true) - 1) + 1))
      nlinarith [ih, Nat.zero_le (3 ^ (w.count true))]
    · simp only [List.length_cons, wordN]
      have hc : (true :: w).count true = w.count true + 1 := by simp
      rw [hc]
      have hev : w.length + 1 - (w.count true + 1)
          = w.length - w.count true := by omega
      rw [hev, pow_succ]
      calc 2 * wordN w
          ≤ 2 * (3 ^ (w.count true)
              * (2 ^ (w.length - w.count true) - 1)) :=
            Nat.mul_le_mul_left 2 ih
        _ ≤ (3 ^ (w.count true) * 3)
              * (2 ^ (w.length - w.count true) - 1) := by
            have hA : 2 * 3 ^ (w.count true)
                ≤ 3 * 3 ^ (w.count true) := by omega
            calc 2 * (3 ^ (w.count true)
                    * (2 ^ (w.length - w.count true) - 1))
                = (2 * 3 ^ (w.count true))
                    * (2 ^ (w.length - w.count true) - 1) := by ring
              _ ≤ (3 * 3 ^ (w.count true))
                    * (2 ^ (w.length - w.count true) - 1) :=
                  Nat.mul_le_mul_right _ hA
              _ = (3 ^ (w.count true) * 3)
                    * (2 ^ (w.length - w.count true) - 1) := by ring

end TowerExcess
