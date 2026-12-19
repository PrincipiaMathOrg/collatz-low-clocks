import Mathlib
import Collatz.Community.Ledger.CycleWordSumForced
import Collatz.Community.Ledger.CycleOddStepsTwoPow27

/-! # The gap `2^k - 3^e` of a nontrivial cycle is small

For a shortcut cycle of period `k` with `e` odd steps whose points are all `≥ m`,
`2^k m^e ≤ (3m+1)^e` (`CycleProductBound.cycle_pow_le`). With
`(b+1)^(l+1) ≤ b^(l+1) + (l+1)(b+1)^l` (`succ_pow_le`) and `(3m+1)^l < 2(3m)^l` for
`m ≥ 2^27 + 1`, `l ≤ 2^28` (`pow_lt_of_ge`, from `CycleWordSumForced.pow_lt`), this gives
`(2^k - 3^e) · m < 2e · 3^(e-1)` (`gap_mul_lt`). A nontrivial cycle has every point above `2^27`
and `e ≥ 15601` (`CycleOddStepsTwoPow27`), so `(2^k - 3^e)(2^27 + 1) < 2e · 3^(e-1)` when
`e ≤ 2^28 + 1` (`gap_lt`). Taking `m` the least point of the cycle bounds the minimum by
`2e · 3^(e-1)/(2^k - 3^e)`. -/

namespace CollatzConjecture.CycleGapBound

open CollatzConjecture Finset

theorem succ_pow_le (b e : ℕ) : (b + 1) ^ (e + 1) ≤ b ^ (e + 1) + (e + 1) * (b + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hb : b ^ (e + 1) ≤ (b + 1) ^ (e + 1) := Nat.pow_le_pow_left (by omega) _
    calc (b + 1) ^ (e + 1 + 1) = (b + 1) ^ (e + 1) * (b + 1) := pow_succ _ _
      _ ≤ (b ^ (e + 1) + (e + 1) * (b + 1) ^ e) * (b + 1) := Nat.mul_le_mul_right _ ih
      _ = b ^ (e + 1) * b + b ^ (e + 1) + (e + 1) * (b + 1) ^ (e + 1) := by ring
      _ ≤ b ^ (e + 1 + 1) + (e + 1 + 1) * (b + 1) ^ (e + 1) := by
        have h3 : b ^ (e + 1) * b = b ^ (e + 1 + 1) := (pow_succ _ _).symm
        have h4 : (e + 1 + 1) * (b + 1) ^ (e + 1) =
            (e + 1) * (b + 1) ^ (e + 1) + (b + 1) ^ (e + 1) := by ring
        rw [h3, h4]
        omega

theorem pow_lt_of_ge {m l : ℕ} (hm : 134217729 ≤ m) (hl : l ≤ 268435456) :
    (3 * m + 1) ^ l < 2 * (3 * m) ^ l := by
  have h0 := CycleWordSumForced.pow_lt hl
  have hmono : (3 * m + 1) ^ l * (3 ^ l * 134217729 ^ l) ≤
      (3 * 134217729 + 1) ^ l * (3 * m) ^ l := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) l
  have hpos : 0 < 3 ^ l * 134217729 ^ l := by positivity
  refine Nat.lt_of_mul_lt_mul_right (a := 3 ^ l * 134217729 ^ l) ?_
  calc (3 * m + 1) ^ l * (3 ^ l * 134217729 ^ l)
      ≤ (3 * 134217729 + 1) ^ l * (3 * m) ^ l := hmono
    _ < 2 * 3 ^ l * 134217729 ^ l * (3 * m) ^ l :=
      Nat.mul_lt_mul_of_pos_right h0 (by positivity)
    _ = 2 * (3 * m) ^ l * (3 ^ l * 134217729 ^ l) := by ring

/-- A cycle whose points are all `≥ m ≥ 2^27 + 1`, with `e ≤ 2^28 + 1` odd steps, has
`(2^k - 3^e) · m < 2 e · 3^(e-1)`. -/
theorem gap_mul_lt {k n m : ℕ} (hc : shortcutStep^[k] n = n) (hm0 : 134217729 ≤ m)
    (hm : ∀ i, m ≤ shortcutStep^[i] n)
    (he1 : 1 ≤ ∑ i ∈ range k, shortcutStep^[i] n % 2)
    (he : ∑ i ∈ range k, shortcutStep^[i] n % 2 ≤ 268435457) :
    (2 ^ k - 3 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2)) * m <
      2 * (∑ i ∈ range k, shortcutStep^[i] n % 2) *
        3 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2 - 1) := by
  have hprod := CycleProductBound.cycle_pow_le (m := m) (by omega) hc fun i _ => hm i
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at hprod he1 he ⊢
  obtain ⟨l, rfl⟩ : ∃ l, e = l + 1 := ⟨e - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hbin := succ_pow_le (3 * m) l
  have hpow := pow_lt_of_ge hm0 (by omega : l ≤ 268435456)
  have hA : 2 ^ k * m ^ (l + 1) < 3 ^ (l + 1) * m ^ (l + 1) + 2 * (l + 1) * 3 ^ l * m ^ l := by
    have hl := Nat.mul_lt_mul_of_pos_left hpow (show 0 < l + 1 by omega)
    calc 2 ^ k * m ^ (l + 1) ≤ (3 * m + 1) ^ (l + 1) := hprod
      _ ≤ (3 * m) ^ (l + 1) + (l + 1) * (3 * m + 1) ^ l := hbin
      _ < (3 * m) ^ (l + 1) + (l + 1) * (2 * (3 * m) ^ l) := by omega
      _ = 3 ^ (l + 1) * m ^ (l + 1) + 2 * (l + 1) * 3 ^ l * m ^ l := by
        rw [mul_pow, mul_pow]
        ring
  have hB : 2 ^ k * m ^ (l + 1) - 3 ^ (l + 1) * m ^ (l + 1) < 2 * (l + 1) * 3 ^ l * m ^ l := by
    have hR : 0 < 2 * (l + 1) * 3 ^ l * m ^ l :=
      Nat.mul_pos (by positivity) (pow_pos (by omega) l)
    generalize 2 * (l + 1) * 3 ^ l * m ^ l = R at hA hR ⊢
    generalize 2 ^ k * m ^ (l + 1) = A at hA ⊢
    generalize 3 ^ (l + 1) * m ^ (l + 1) = B at hA ⊢
    omega
  have e1 : (2 ^ k - 3 ^ (l + 1)) * m * m ^ l = 2 ^ k * m ^ (l + 1) - 3 ^ (l + 1) * m ^ (l + 1) := by
    rw [mul_assoc, ← pow_succ', Nat.sub_mul]
  have key : (2 ^ k - 3 ^ (l + 1)) * m * m ^ l < 2 * (l + 1) * 3 ^ l * m ^ l := by
    rw [e1]
    exact hB
  exact Nat.lt_of_mul_lt_mul_right key

/-- A nontrivial shortcut cycle with `e ≤ 2^28 + 1` odd steps has
`(2^k - 3^e) · (2^27 + 1) < 2 e · 3^(e-1)`. -/
theorem gap_lt {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1)
    (he : ∑ i ∈ range k, shortcutStep^[i] n % 2 ≤ 268435457) :
    (2 ^ k - 3 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2)) * 134217729 <
      2 * (∑ i ∈ range k, shortcutStep^[i] n % 2) *
        3 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2 - 1) :=
  gap_mul_lt hc le_rfl (fun i => CycleOddStepsTwoPow27.points_gt hk hn hc h1 i)
    (by have := CycleOddStepsTwoPow27.odd_steps_ge hk hn hc h1; omega) he

end CollatzConjecture.CycleGapBound
