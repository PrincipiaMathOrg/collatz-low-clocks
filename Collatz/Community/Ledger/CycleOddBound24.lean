import Mathlib
import Collatz.Community.Ledger.CycleMinBound24
import Collatz.Community.Ledger.CycleOddBound

/-!
# A nontrivial cycle has at least 12276 odd steps and period at least 19457

As `CycleOddBound22`, with `CycleMinBound24.min_ge24` (`N = 2^24`): `crit (2^24) K` holds for all
`1 ≤ K < 12276` (`crit24_all`, four kernel checks). `K = 12276` is the first value not excluded.
-/

namespace CollatzConjecture.CycleOddBound24

open CollatzConjecture.SignedPrefixGate

open CollatzConjecture.CycleOddBound CollatzConjecture.CycleMinBound24

theorem c1 : (List.range' 1 3100).all (crit (2 ^ 24)) = true := by decide +kernel

theorem c2 : (List.range' 3101 3100).all (crit (2 ^ 24)) = true := by decide +kernel

theorem c3 : (List.range' 6201 3100).all (crit (2 ^ 24)) = true := by decide +kernel

theorem c4 : (List.range' 9301 2975).all (crit (2 ^ 24)) = true := by decide +kernel

theorem crit24_all (K : ℕ) (h1 : 1 ≤ K) (h2 : K < 12276) : crit (2 ^ 24) K = true := by
  have m : ∀ (s n : ℕ), (List.range' s n).all (crit (2 ^ 24)) = true → s ≤ K → K < s + n →
      crit (2 ^ 24) K = true := fun s n h a b =>
    List.all_eq_true.mp h K (List.mem_range'_1.mpr ⟨a, b⟩)
  rcases Nat.lt_or_ge K 3101 with h | h
  · exact m _ _ c1 h1 (by omega)
  rcases Nat.lt_or_ge K 6201 with h' | h'
  · exact m _ _ c2 h (by omega)
  rcases Nat.lt_or_ge K 9301 with h'' | h''
  · exact m _ _ c3 h' (by omega)
  · exact m _ _ c4 h'' (by omega)

theorem odd_ge24 {p x : ℕ} (hp : 1 ≤ p) (hx0 : 0 < x) (hx : shortcutStep^[p] x = x)
    (hnt : 2 < x) : 12276 ≤ oddCount p x := by
  by_contra hlt
  push Not at hlt
  have horb : ∀ i < p, 2 ^ 24 ≤ shortcutStep^[i] x := fun i _ => min_ge24 hp hx hnt i
  have hK1 := (CycleBounds.cycle_freq (2 ^ 24) (by norm_num) hp hx0 hx horb).1
  have hk := crit24_all _ hK1 hlt
  simp only [crit, decide_eq_true_eq] at hk
  have hu := CycleCriterion.nat_upper (2 ^ 24) (by norm_num) hp hx0 hx horb
  have h3 := (CycleBounds.cycle_freq (2 ^ 24) (by norm_num) hp hx0 hx horb).2.1
  obtain ⟨hq, hc⟩ := hk
  generalize qK (oddCount p x) = q at hq hc
  have hqp : q + 1 ≤ p := by
    by_contra hn
    push Not at hn
    have : 2 ^ p ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4 : (2 ^ 24) ^ oddCount p x * 2 ^ (q + 1) ≤ (2 ^ 24) ^ oddCount p x * 2 ^ p :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hqp)
  exact absurd (hc.trans_le (h4.trans hu)) (lt_irrefl _)

theorem period_ge24 {p x : ℕ} (hp : 1 ≤ p) (hx0 : 0 < x) (hx : shortcutStep^[p] x = x)
    (hnt : 2 < x) : 19457 ≤ p := by
  have hK := odd_ge24 hp hx0 hx hnt
  have horb : ∀ i < p, 2 ^ 24 ≤ shortcutStep^[i] x := fun i _ => min_ge24 hp hx hnt i
  have h3 := (CycleBounds.cycle_freq (2 ^ 24) (by norm_num) hp hx0 hx horb).2.1
  by_contra hlt
  push Not at hlt
  have a : 2 ^ p ≤ 2 ^ 19456 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b : 3 ^ 12276 ≤ 3 ^ oddCount p x := Nat.pow_le_pow_right (by norm_num) hK
  have c : (2 : ℕ) ^ 19456 < 3 ^ 12276 := by decide +kernel
  exact lt_irrefl _ (((h3.trans_le a).trans c).trans_le b)

end CollatzConjecture.CycleOddBound24
