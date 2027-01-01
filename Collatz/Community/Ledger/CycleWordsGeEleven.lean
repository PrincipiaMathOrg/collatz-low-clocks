import Collatz.Community.Ledger.CycleWordsGeTen
import Collatz.Community.Ledger.CycleWordDecide
import Collatz.Community.Ledger.CycleWordCheck10a
import Collatz.Community.Ledger.CycleWordCheck10b
import Collatz.Community.Ledger.CycleWordCheck10c

/-!
# The Cycle Arithmetic open step is needed only for words of length at least eleven

Length ten is settled by the kernel checks `check 10 s` for `s ∈ {16,17,18,19}` (all
positive words of length ten in the range `3^10 < 2^s`, `s < 20`).
-/

namespace CollatzConjecture.CycleWordsGeEleven

open CollatzConjecture.CycleWordDecide

theorem cycleRoot_ten (w : List ℕ) (hlen : w.length = 10) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 := by
  by_contra hroot
  have hr := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
  have hpow : (3 : ℕ) ^ 10 < 2 ^ w.sum := by
    have hpow' : (3 : ℤ) ^ 10 < 2 ^ w.sum := by
      simpa [cycleDenominator, hlen] using (sub_pos.mp hd)
    exact_mod_cast hpow'
  have h16 : 16 ≤ w.sum := by
    by_contra! hn
    have hh : (2 : ℕ) ^ w.sum ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow hh
    omega
  rw [hlen] at hr
  have hcases : w.sum = 16 ∨ w.sum = 17 ∨ w.sum = 18 ∨ w.sum = 19 := by omega
  rcases hcases with h | h | h | h
  · exact of_check check_10_16 w ha hlen h hd hi
  · exact of_check CollatzConjecture.CycleWordCheck10a.check_10_17 w ha hlen h hd hi
  · exact of_check CollatzConjecture.CycleWordCheck10b.check_10_18 w ha hlen h hd hi
  · exact of_check CollatzConjecture.CycleWordCheck10c.check_10_19 w ha hlen h hd hi

theorem integralCycleWordExclusion_of_words_ge_eleven
    (hlong : ∀ w : List ℕ, 11 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply CollatzConjecture.CycleWordsGeTen.integralCycleWordExclusion_of_words_ge_ten
  intro w hlen ha hlo hhi hd hi
  by_cases h10 : w.length = 10
  · exact cycleRoot_ten w h10 ha hd hi
  · exact hlong w (by omega) ha hlo hhi hd hi

theorem noNontrivialCycle_of_words_ge_eleven
    (hlong : ∀ w : List ℕ, 11 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    NoNontrivialCycle :=
  noNontrivialCycle_of_integralCycleWordExclusion
    (integralCycleWordExclusion_of_words_ge_eleven hlong)

end CollatzConjecture.CycleWordsGeEleven
