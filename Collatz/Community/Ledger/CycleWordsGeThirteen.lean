import Collatz.Community.Ledger.CycleWordsGeTwelve
import Collatz.Community.Ledger.CycleWordRotation
import Collatz.Community.Ledger.CycleWordCheck12a
import Collatz.Community.Ledger.CycleWordCheck12b
import Collatz.Community.Ledger.CycleWordCheck12c
import Collatz.Community.Ledger.CycleWordCheck12d
import Collatz.Community.Ledger.CycleWordCheck12e
import Collatz.Community.Ledger.CycleWordCheck12f
import Collatz.Community.Ledger.CycleWordCheck12g
import Collatz.Community.Ledger.CycleWordCheck12h
import Collatz.Community.Ledger.CycleWordCheck12i
import Collatz.Community.Ledger.CycleWordCheck12j
import Collatz.Community.Ledger.CycleWordCheck12k
import Collatz.Community.Ledger.CycleWordCheck12l
import Collatz.Community.Ledger.CycleWordCheck12m
import Collatz.Community.Ledger.CycleWordCheck12n
import Collatz.Community.Ledger.CycleWordCheck12o

/-!
# The Cycle Arithmetic open step is needed only for words of length at least thirteen

Length twelve is settled for words beginning with `1` by fifteen kernel-check chunks
(`CycleWordCheck12a`–`o`, sums `20..23`); `CycleWordRotation` removes the first-letter
assumption.
-/

namespace CollatzConjecture.CycleWordsGeThirteen

open CollatzConjecture.CycleWordDecide CollatzConjecture.CycleWordDecideSplit

theorem of_checkFrom {p : List ℕ} {L s : ℕ} (h : checkFrom p L s = true) (v : List ℕ)
    (hpos : ∀ a ∈ v, 0 < a) (hlen : v.length = L) (hsum : p.sum + v.sum = s)
    (hd : 0 < cycleDenominator (p ++ v)) : (cycleRoot (p ++ v)).den ≠ 1 := by
  intro hi
  have hdvd := (cycleRoot_den_eq_one_iff_dvd (p ++ v) hd).mp hi
  have hm := mem_comps v hpos
  rw [hlen, show v.sum = s - p.sum by omega] at hm
  unfold checkFrom at h
  have h1 := List.all_eq_true.mp h v hm
  rw [Nat.mod_eq_zero_of_dvd hdvd] at h1
  simp at h1

theorem cf20 : checkFrom [1] 11 20 = true := CollatzConjecture.CycleWordCheck12a.chunk

theorem cf21 : checkFrom [1] 11 21 = true := by
  apply checkFrom_succ
  intro a ha
  have ha' : a < 20 := by simpa using ha
  rcases Nat.eq_zero_or_pos a with rfl | h
  · exact CollatzConjecture.CycleWordCheck12b.chunk
  · exact CollatzConjecture.CycleWordCheck12c.chunk a ha' h

theorem cf22 : checkFrom [1] 11 22 = true := by
  apply checkFrom_succ
  intro a ha
  have ha' : a < 21 := by simpa using ha
  rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | h2
  · apply checkFrom_succ
    intro b hb
    have hb' : b < 20 := by simpa using hb
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · exact CollatzConjecture.CycleWordCheck12d.chunk
    · exact CollatzConjecture.CycleWordCheck12e.chunk b hb' hb0
  · exact CollatzConjecture.CycleWordCheck12f.chunk
  · exact CollatzConjecture.CycleWordCheck12g.chunk a ha' h2

theorem cf23 : checkFrom [1] 11 23 = true := by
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
      · exact CollatzConjecture.CycleWordCheck12h.chunk
      · exact CollatzConjecture.CycleWordCheck12i.chunk c hc' hc0
    · exact CollatzConjecture.CycleWordCheck12j.chunk
    · exact CollatzConjecture.CycleWordCheck12k.chunk b hb' h2
  · apply checkFrom_succ
    intro b hb
    have hb' : b < 20 := by simpa using hb
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · exact CollatzConjecture.CycleWordCheck12l.chunk
    · exact CollatzConjecture.CycleWordCheck12m.chunk b hb' hb0
  · exact CollatzConjecture.CycleWordCheck12n.chunk
  · exact CollatzConjecture.CycleWordCheck12o.chunk a ha' h3

theorem cycleRoot_twelve_head_one (t : List ℕ) (hlen : t.length = 11)
    (ha : ∀ a ∈ 1 :: t, 0 < a) (hd : 0 < cycleDenominator (1 :: t))
    (hi : (cycleRoot (1 :: t)).den = 1) : cycleRoot (1 :: t) = 1 := by
  by_contra hroot
  have hr := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
  have hwlen : (1 :: t).length = 12 := by simp [hlen]
  have hpow : (3 : ℕ) ^ 12 < 2 ^ (1 :: t).sum := by
    have hpow' : (3 : ℤ) ^ 12 < 2 ^ (1 :: t).sum := by
      have h0 := sub_pos.mp hd
      rw [hwlen] at h0
      exact h0
    exact_mod_cast hpow'
  have h20 : 20 ≤ (1 :: t).sum := by
    by_contra! hn
    have hh : (2 : ℕ) ^ (1 :: t).sum ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow hh
    omega
  rw [hwlen] at hr
  have htpos : ∀ a ∈ t, 0 < a := fun a hm => ha a (List.mem_cons_of_mem 1 hm)
  have hs : (1 :: t).sum = 1 + t.sum := List.sum_cons
  have hcases : (1 :: t).sum = 20 ∨ (1 :: t).sum = 21 ∨ (1 :: t).sum = 22 ∨
      (1 :: t).sum = 23 := by omega
  rcases hcases with h | h | h | h
  · exact of_checkFrom cf20 t htpos hlen (by simp; omega) hd hi
  · exact of_checkFrom cf21 t htpos hlen (by simp; omega) hd hi
  · exact of_checkFrom cf22 t htpos hlen (by simp; omega) hd hi
  · exact of_checkFrom cf23 t htpos hlen (by simp; omega) hd hi

theorem integralCycleWordExclusion_of_words_ge_thirteen
    (hlong : ∀ w : List ℕ, 13 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply CollatzConjecture.CycleWordsGeTwelve.integralCycleWordExclusion_of_words_ge_twelve
  intro w hlen ha _ _ hd hi
  refine CollatzConjecture.CycleWordRotation.long_words_of_head_one 12 ?_ w hlen ha hd hi
  intro t ht hta htd hti
  by_cases h11 : t.length = 11
  · exact cycleRoot_twelve_head_one t h11 hta htd hti
  · by_contra hroot
    have hr := cycleWord_sum_range_of_nontrivial_integral_root htd hti hroot
    exact hroot (hlong _ (by simp only [List.length_cons]; omega) hta hr.1 hr.2 htd hti)

theorem noNontrivialCycle_of_words_ge_thirteen
    (hlong : ∀ w : List ℕ, 13 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    NoNontrivialCycle :=
  noNontrivialCycle_of_integralCycleWordExclusion
    (integralCycleWordExclusion_of_words_ge_thirteen hlong)

end CollatzConjecture.CycleWordsGeThirteen
