import Collatz.Community.Ledger.CycleWordsGeThirteen
import Collatz.Community.Ledger.CycleWordStateFive
import Collatz.Community.Ledger.CycleWordCheck13a
import Collatz.Community.Ledger.CycleWordCheck13b
import Collatz.Community.Ledger.CycleWordCheck14a
import Collatz.Community.Ledger.CycleWordCheck14b
import Collatz.Community.Ledger.CycleWordCheck14c
import Collatz.Community.Ledger.CycleWordCheck14d
import Collatz.Community.Ledger.CycleWordCheck14e
import Collatz.Community.Ledger.CycleWordCheck14f
import Collatz.Community.Ledger.CycleWordCheck14g
import Collatz.Community.Ledger.CycleWordCheck14h

/-!
# The Cycle Arithmetic open step is needed only for words of length at least fifteen

Every state of a nontrivial integral cycle is `≥ 5` (`CycleWordStateFive`), so
`3^L < 2^S ≤ (16/5)^L`. For `L = 13` this forces `S = 21`, for `L = 14` it forces `S = 23`.
Those two sums are settled for words beginning with `1` by the kernel chunks
`CycleWordCheck13a/b` and `CycleWordCheck14a`–`h`; `CycleWordRotation` removes the first-letter
assumption.
-/

namespace CollatzConjecture.CycleWordsGeFifteen

open CollatzConjecture.CycleWordDecide CollatzConjecture.CycleWordDecideSplit
open CollatzConjecture.CycleWordsGeThirteen

theorem cf13 : checkFrom [1] 12 21 = true := by
  apply checkFrom_succ
  intro a ha
  have ha' : a < 20 := by simpa using ha
  rcases Nat.eq_zero_or_pos a with rfl | h
  · exact CollatzConjecture.CycleWordCheck13a.chunk
  · exact CollatzConjecture.CycleWordCheck13b.chunk a ha' h

theorem cf14 : checkFrom [1] 13 23 = true := by
  apply checkFrom_succ
  intro a ha
  have ha' : a < 22 := by simpa using ha
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | rfl | h3
  · apply checkFrom_succ
    intro b hb
    have hb' : b < 21 := by simpa using hb
    rcases (show b = 0 ∨ b = 1 ∨ 2 ≤ b by omega) with rfl | rfl | h2
    · apply checkFrom_succ
      intro c hc
      have hc' : c < 20 := by simpa using hc
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · exact CollatzConjecture.CycleWordCheck14a.chunk
      · exact CollatzConjecture.CycleWordCheck14b.chunk c hc' hc0
    · exact CollatzConjecture.CycleWordCheck14c.chunk
    · exact CollatzConjecture.CycleWordCheck14d.chunk b hb' h2
  · apply checkFrom_succ
    intro b hb
    have hb' : b < 20 := by simpa using hb
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · exact CollatzConjecture.CycleWordCheck14e.chunk
    · exact CollatzConjecture.CycleWordCheck14f.chunk b hb' hb0
  · exact CollatzConjecture.CycleWordCheck14g.chunk
  · exact CollatzConjecture.CycleWordCheck14h.chunk a ha' h3

theorem cycleRoot_head_one_13_14 (t : List ℕ) (hlen : t.length = 12 ∨ t.length = 13)
    (ha : ∀ a ∈ 1 :: t, 0 < a) (hd : 0 < cycleDenominator (1 :: t))
    (hi : (cycleRoot (1 :: t)).den = 1) : cycleRoot (1 :: t) = 1 := by
  by_contra hroot
  have hb := CollatzConjecture.CycleWordStateFive.pow_bound_five (1 :: t) ha
    (List.cons_ne_nil _ _) hd hi hroot
  have hpow' : (3 : ℤ) ^ (1 :: t).length < 2 ^ (1 :: t).sum := sub_pos.mp hd
  have hpow : (3 : ℕ) ^ (1 :: t).length < 2 ^ (1 :: t).sum := by exact_mod_cast hpow'
  have htpos : ∀ a ∈ t, 0 < a := fun a hm => ha a (List.mem_cons_of_mem 1 hm)
  have hs : (1 :: t).sum = 1 + t.sum := List.sum_cons
  rcases hlen with h | h
  · have hwl : (1 :: t).length = 13 := by simp [h]
    rw [hwl, show (5 : ℕ) ^ 13 = 1220703125 by norm_num,
      show (16 : ℕ) ^ 13 = 4503599627370496 by norm_num] at hb
    rw [hwl, show (3 : ℕ) ^ 13 = 1594323 by norm_num] at hpow
    have hS : (1 :: t).sum = 21 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h20 : (2 : ℕ) ^ (1 :: t).sum ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num] at h20
        omega
      · have h22 : (2 : ℕ) ^ 22 ≤ 2 ^ (1 :: t).sum := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [show (2 : ℕ) ^ 22 = 4194304 by norm_num] at h22
        omega
    exact of_checkFrom cf13 t htpos h (by simp; omega) hd hi
  · have hwl : (1 :: t).length = 14 := by simp [h]
    rw [hwl, show (5 : ℕ) ^ 14 = 6103515625 by norm_num,
      show (16 : ℕ) ^ 14 = 72057594037927936 by norm_num] at hb
    rw [hwl, show (3 : ℕ) ^ 14 = 4782969 by norm_num] at hpow
    have hS : (1 :: t).sum = 23 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h22 : (2 : ℕ) ^ (1 :: t).sum ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [show (2 : ℕ) ^ 22 = 4194304 by norm_num] at h22
        omega
      · have h24 : (2 : ℕ) ^ 24 ≤ 2 ^ (1 :: t).sum := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [show (2 : ℕ) ^ 24 = 16777216 by norm_num] at h24
        omega
    exact of_checkFrom cf14 t htpos h (by simp; omega) hd hi

theorem integralCycleWordExclusion_of_words_ge_fifteen
    (hlong : ∀ w : List ℕ, 15 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply integralCycleWordExclusion_of_words_ge_thirteen
  intro w hlen ha _ _ hd hi
  refine CollatzConjecture.CycleWordRotation.long_words_of_head_one 13 ?_ w hlen ha hd hi
  intro t ht hta htd hti
  by_cases h1 : t.length = 12 ∨ t.length = 13
  · exact cycleRoot_head_one_13_14 t h1 hta htd hti
  · by_contra hroot
    have hr := cycleWord_sum_range_of_nontrivial_integral_root htd hti hroot
    exact hroot (hlong _ (by simp only [List.length_cons]; omega) hta hr.1 hr.2 htd hti)

theorem noNontrivialCycle_of_words_ge_fifteen
    (hlong : ∀ w : List ℕ, 15 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    NoNontrivialCycle :=
  noNontrivialCycle_of_integralCycleWordExclusion
    (integralCycleWordExclusion_of_words_ge_fifteen hlong)

end CollatzConjecture.CycleWordsGeFifteen
