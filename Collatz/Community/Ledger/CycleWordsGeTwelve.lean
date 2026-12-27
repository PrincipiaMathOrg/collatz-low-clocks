import Collatz.Community.Ledger.CycleWordsGeEleven
import Collatz.Community.Ledger.CycleWordCheck11a
import Collatz.Community.Ledger.CycleWordCheck11b
import Collatz.Community.Ledger.CycleWordCheck11c
import Collatz.Community.Ledger.CycleWordCheck11d
import Collatz.Community.Ledger.CycleWordCheck11e
import Collatz.Community.Ledger.CycleWordCheck11f
import Collatz.Community.Ledger.CycleWordCheck11g
import Collatz.Community.Ledger.CycleWordCheck11h

/-!
# The Cycle Arithmetic open step is needed only for words of length at least twelve

Length eleven is settled by kernel checks for sums `18..21` (sums 20 and 21 split by prefix).
-/

namespace CollatzConjecture.CycleWordsGeTwelve

open CollatzConjecture.CycleWordDecide CollatzConjecture.CycleWordDecideSplit

theorem check_11_20 : check 11 20 = true := by
  apply check_of_checkFrom_nil
  apply checkFrom_succ
  intro a ha
  have ha' : a < 20 := by simpa using ha
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · exact CollatzConjecture.CycleWordCheck11c.check_11_20_h1
  · exact CollatzConjecture.CycleWordCheck11d.check_11_20_h2 a ha' hpos

theorem check_11_21 : check 11 21 = true := by
  apply check_of_checkFrom_nil
  apply checkFrom_succ
  intro a ha
  have ha' : a < 21 := by simpa using ha
  rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | h2
  · apply checkFrom_succ
    intro b hb
    have hb' : b < 20 := by simpa using hb
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · exact CollatzConjecture.CycleWordCheck11e.check_11_21_h11
    · exact CollatzConjecture.CycleWordCheck11f.check_11_21_h12 b hb' hbpos
  · exact CollatzConjecture.CycleWordCheck11g.check_11_21_h2
  · exact CollatzConjecture.CycleWordCheck11h.check_11_21_h3 a ha' h2

theorem cycleRoot_eleven (w : List ℕ) (hlen : w.length = 11) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 := by
  by_contra hroot
  have hr := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
  have hpow : (3 : ℕ) ^ 11 < 2 ^ w.sum := by
    have hpow' : (3 : ℤ) ^ 11 < 2 ^ w.sum := by
      simpa [cycleDenominator, hlen] using (sub_pos.mp hd)
    exact_mod_cast hpow'
  have h18 : 18 ≤ w.sum := by
    by_contra! hn
    have hh : (2 : ℕ) ^ w.sum ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow hh
    omega
  rw [hlen] at hr
  have hcases : w.sum = 18 ∨ w.sum = 19 ∨ w.sum = 20 ∨ w.sum = 21 := by omega
  rcases hcases with h | h | h | h
  · exact of_check CollatzConjecture.CycleWordCheck11a.check_11_18 w ha hlen h hd hi
  · exact of_check CollatzConjecture.CycleWordCheck11b.check_11_19 w ha hlen h hd hi
  · exact of_check check_11_20 w ha hlen h hd hi
  · exact of_check check_11_21 w ha hlen h hd hi

theorem integralCycleWordExclusion_of_words_ge_twelve
    (hlong : ∀ w : List ℕ, 12 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply CollatzConjecture.CycleWordsGeEleven.integralCycleWordExclusion_of_words_ge_eleven
  intro w hlen ha hlo hhi hd hi
  by_cases h11 : w.length = 11
  · exact cycleRoot_eleven w h11 ha hd hi
  · exact hlong w (by omega) ha hlo hhi hd hi

theorem noNontrivialCycle_of_words_ge_twelve
    (hlong : ∀ w : List ℕ, 12 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    NoNontrivialCycle :=
  noNontrivialCycle_of_integralCycleWordExclusion
    (integralCycleWordExclusion_of_words_ge_twelve hlong)

end CollatzConjecture.CycleWordsGeTwelve
