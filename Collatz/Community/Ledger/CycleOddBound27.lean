import Mathlib
import Collatz.Community.Ledger.CycleMinBound27
import Collatz.Community.Ledger.CycleOddBound

/-!
# A nontrivial cycle has at least 15601 odd steps and period at least 24727

As `CycleOddBound26`, with `CycleMinBound27.min_ge27` (`N = 2^27`): `crit (2^27) K` holds for all
`1 ≤ K < 15601` (`crit27_all`, six kernel checks). `K = 15601` is the first value not excluded.
-/

namespace CollatzConjecture.CycleOddBound27

open CollatzConjecture.SignedPrefixGate

open CollatzConjecture.CycleOddBound CollatzConjecture.CycleMinBound27

theorem c1 : (List.range' 1 3000).all (crit (2 ^ 27)) = true := by decide +kernel

theorem c2 : (List.range' 3001 3000).all (crit (2 ^ 27)) = true := by decide +kernel

theorem c3 : (List.range' 6001 3000).all (crit (2 ^ 27)) = true := by decide +kernel

theorem c4 : (List.range' 9001 3000).all (crit (2 ^ 27)) = true := by decide +kernel

theorem c5 : (List.range' 12001 3000).all (crit (2 ^ 27)) = true := by decide +kernel

theorem c6 : (List.range' 15001 600).all (crit (2 ^ 27)) = true := by decide +kernel

theorem crit27_all (K : ℕ) (h1 : 1 ≤ K) (h2 : K < 15601) : crit (2 ^ 27) K = true := by
  have m : ∀ (s n : ℕ), (List.range' s n).all (crit (2 ^ 27)) = true → s ≤ K → K < s + n →
      crit (2 ^ 27) K = true := fun s n h a b =>
    List.all_eq_true.mp h K (List.mem_range'_1.mpr ⟨a, b⟩)
  rcases Nat.lt_or_ge K 3001 with h | h
  · exact m _ _ c1 h1 (by omega)
  rcases Nat.lt_or_ge K 6001 with h' | h'
  · exact m _ _ c2 h (by omega)
  rcases Nat.lt_or_ge K 9001 with h'' | h''
  · exact m _ _ c3 h' (by omega)
  rcases Nat.lt_or_ge K 12001 with h''' | h'''
  · exact m _ _ c4 h'' (by omega)
  rcases Nat.lt_or_ge K 15001 with h4 | h4
  · exact m _ _ c5 h''' (by omega)
  · exact m _ _ c6 h4 (by omega)

theorem odd_ge27 {p x : ℕ} (hp : 1 ≤ p) (hx0 : 0 < x) (hx : shortcutStep^[p] x = x)
    (hnt : 2 < x) : 15601 ≤ oddCount p x := by
  by_contra hlt
  push Not at hlt
  have horb : ∀ i < p, 2 ^ 27 ≤ shortcutStep^[i] x := fun i _ => min_ge27 hp hx hnt i
  have hK1 := (CycleBounds.cycle_freq (2 ^ 27) (by norm_num) hp hx0 hx horb).1
  have hk := crit27_all _ hK1 hlt
  simp only [crit, decide_eq_true_eq] at hk
  have hu := CycleCriterion.nat_upper (2 ^ 27) (by norm_num) hp hx0 hx horb
  have h3 := (CycleBounds.cycle_freq (2 ^ 27) (by norm_num) hp hx0 hx horb).2.1
  obtain ⟨hq, hc⟩ := hk
  generalize qK (oddCount p x) = q at hq hc
  have hqp : q + 1 ≤ p := by
    by_contra hn
    push Not at hn
    have : 2 ^ p ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4 : (2 ^ 27) ^ oddCount p x * 2 ^ (q + 1) ≤ (2 ^ 27) ^ oddCount p x * 2 ^ p :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hqp)
  exact absurd (hc.trans_le (h4.trans hu)) (lt_irrefl _)

theorem period_ge27 {p x : ℕ} (hp : 1 ≤ p) (hx0 : 0 < x) (hx : shortcutStep^[p] x = x)
    (hnt : 2 < x) : 24727 ≤ p := by
  have hK := odd_ge27 hp hx0 hx hnt
  have horb : ∀ i < p, 2 ^ 27 ≤ shortcutStep^[i] x := fun i _ => min_ge27 hp hx hnt i
  have h3 := (CycleBounds.cycle_freq (2 ^ 27) (by norm_num) hp hx0 hx horb).2.1
  by_contra hlt
  push Not at hlt
  have a : 2 ^ p ≤ 2 ^ 24726 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b : 3 ^ 15601 ≤ 3 ^ oddCount p x := Nat.pow_le_pow_right (by norm_num) hK
  have c : (2 : ℕ) ^ 24726 < 3 ^ 15601 := by decide +kernel
  exact lt_irrefl _ (((h3.trans_le a).trans c).trans_le b)

end CollatzConjecture.CycleOddBound27
