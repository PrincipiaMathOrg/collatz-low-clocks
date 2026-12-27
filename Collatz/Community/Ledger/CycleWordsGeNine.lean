import Collatz.Community.Ledger.CycleWordsGeEight
import Collatz.Community.Ledger.CycleWordEight

/-!
# The Cycle Arithmetic open step is needed only for words of length at least nine

With `CycleWordEight` and `CycleWordsGeEight`, `NoNontrivialCycle` follows from the exclusion of
nontrivial integral roots for positive words of length `≥ 9` in the range
`length < sum < 2 * length`.
-/

namespace CollatzConjecture.CycleWordsGeNine

theorem integralCycleWordExclusion_of_words_ge_nine
    (hlong : ∀ w : List ℕ, 9 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply CollatzConjecture.CycleWordsGeEight.integralCycleWordExclusion_of_words_ge_eight
  intro w hlen ha hlo hhi hd hi
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, _ | ⟨i, w⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · exact CollatzConjecture.CycleWordEight.cycleRoot_eight_den_one a b c d e f g h
      (ha a (by simp)) (ha b (by simp)) (ha c (by simp)) (ha d (by simp)) (ha e (by simp))
      (ha f (by simp)) (ha g (by simp)) (ha h (by simp)) hd hi
  · exact hlong _ (by simp) ha hlo hhi hd hi

theorem noNontrivialCycle_of_words_ge_nine
    (hlong : ∀ w : List ℕ, 9 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    NoNontrivialCycle :=
  noNontrivialCycle_of_integralCycleWordExclusion (integralCycleWordExclusion_of_words_ge_nine hlong)

end CollatzConjecture.CycleWordsGeNine
