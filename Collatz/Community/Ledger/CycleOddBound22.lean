import Mathlib
import Collatz.Community.Ledger.CycleMinBound22
import Collatz.Community.Ledger.CycleOddBound

/-!
# A nontrivial cycle has at least 7621 odd steps and period at least 12079

As `CycleOddBound`, with `CycleMinBound22.min_ge22` (`N = 2^22`): `crit (2^22) K` holds for all
`1 ≤ K < 7621` (`crit22_all`, split in two kernel checks).
-/

namespace CollatzConjecture.CycleOddBound22

open CollatzConjecture.SignedPrefixGate

open CollatzConjecture.CycleOddBound CollatzConjecture.CycleMinBound22

theorem lo : (List.range' 1 3800).all (crit (2 ^ 22)) = true := by decide +kernel

theorem hi : (List.range' 3801 3820).all (crit (2 ^ 22)) = true := by decide +kernel

theorem crit22_all (K : ℕ) (h1 : 1 ≤ K) (h2 : K < 7621) : crit (2 ^ 22) K = true := by
  rcases Nat.lt_or_ge K 3801 with h | h
  · exact List.all_eq_true.mp lo K (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  · exact List.all_eq_true.mp hi K (List.mem_range'_1.mpr ⟨h, by omega⟩)

theorem odd_ge22 {p x : ℕ} (hp : 1 ≤ p) (hx0 : 0 < x) (hx : shortcutStep^[p] x = x)
    (hnt : 2 < x) : 7621 ≤ oddCount p x := by
  by_contra hlt
  push Not at hlt
  have horb : ∀ i < p, 2 ^ 22 ≤ shortcutStep^[i] x := fun i _ => min_ge22 hp hx hnt i
  have hK1 := (CycleBounds.cycle_freq (2 ^ 22) (by norm_num) hp hx0 hx horb).1
  have hk := crit22_all _ hK1 hlt
  simp only [crit, decide_eq_true_eq] at hk
  have hu := CycleCriterion.nat_upper (2 ^ 22) (by norm_num) hp hx0 hx horb
  have h3 := (CycleBounds.cycle_freq (2 ^ 22) (by norm_num) hp hx0 hx horb).2.1
  obtain ⟨hq, hc⟩ := hk
  generalize qK (oddCount p x) = q at hq hc
  have hqp : q + 1 ≤ p := by
    by_contra hn
    push Not at hn
    have : 2 ^ p ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4 : (2 ^ 22) ^ oddCount p x * 2 ^ (q + 1) ≤ (2 ^ 22) ^ oddCount p x * 2 ^ p :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hqp)
  exact absurd (hc.trans_le (h4.trans hu)) (lt_irrefl _)

theorem period_ge22 {p x : ℕ} (hp : 1 ≤ p) (hx0 : 0 < x) (hx : shortcutStep^[p] x = x)
    (hnt : 2 < x) : 12079 ≤ p := by
  have hK := odd_ge22 hp hx0 hx hnt
  have horb : ∀ i < p, 2 ^ 22 ≤ shortcutStep^[i] x := fun i _ => min_ge22 hp hx hnt i
  have h3 := (CycleBounds.cycle_freq (2 ^ 22) (by norm_num) hp hx0 hx horb).2.1
  by_contra hlt
  push Not at hlt
  have a : 2 ^ p ≤ 2 ^ 12078 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b : 3 ^ 7621 ≤ 3 ^ oddCount p x := Nat.pow_le_pow_right (by norm_num) hK
  have c : (2 : ℕ) ^ 12078 < 3 ^ 7621 := by decide +kernel
  exact lt_irrefl _ (((h3.trans_le a).trans c).trans_le b)

end CollatzConjecture.CycleOddBound22
