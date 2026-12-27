import Collatz.Community.Ledger.CycleWordFive
import Collatz.Community.Ledger.CycleWordSix
import Collatz.Community.Ledger.CycleWordSeven

/-!
# The Cycle Arithmetic open step is needed only for words of length at least eight

With `CycleWordFive`, `CycleWordSix`, `CycleWordSeven` (and the ledger's length-3/4 cases),
`IntegralCycleWordExclusion`, hence `NoNontrivialCycle`, follows from the exclusion of
nontrivial integral roots for positive words of length `≥ 8` in the range
`length < sum < 2 * length`.
-/

namespace CollatzConjecture.CycleWordsGeEight

theorem integralCycleWordExclusion_of_words_ge_eight
    (hlong : ∀ w : List ℕ, 8 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply CollatzConjecture.CycleWordFive.integralCycleWordExclusion_of_words_ge_six
  intro w hlen ha hlo hhi hd hi
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, w⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · exact CollatzConjecture.CycleWordSix.cycleRoot_six_den_one a b c d e f (ha a (by simp))
      (ha b (by simp)) (ha c (by simp)) (ha d (by simp)) (ha e (by simp)) (ha f (by simp)) hd hi
  · exact CollatzConjecture.CycleWordSeven.cycleRoot_seven_den_one a b c d e f g
      (ha a (by simp)) (ha b (by simp)) (ha c (by simp)) (ha d (by simp)) (ha e (by simp))
      (ha f (by simp)) (ha g (by simp)) hd hi
  · exact hlong _ (by simp) ha hlo hhi hd hi

theorem noNontrivialCycle_of_words_ge_eight
    (hlong : ∀ w : List ℕ, 8 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    NoNontrivialCycle :=
  noNontrivialCycle_of_integralCycleWordExclusion (integralCycleWordExclusion_of_words_ge_eight hlong)

end CollatzConjecture.CycleWordsGeEight
