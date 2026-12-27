import Collatz.Community.Ledger.CycleWordsGeNine
import Collatz.Community.Ledger.CycleWordRotation
import Collatz.Community.Ledger.CycleWordNineP11
import Collatz.Community.Ledger.CycleWordNineP12
import Collatz.Community.Ledger.CycleWordNineP2
import Collatz.Community.Ledger.CycleWordNineP3

/-!
# The Cycle Arithmetic open step is needed only for words of length at least ten

Length nine is settled for words beginning with `1` by the four pieces `CycleWordNineP*`;
`CycleWordRotation` removes the assumption on the first letter.
-/

namespace CollatzConjecture.CycleWordsGeTen

theorem cycleRoot_nine_head_one (b c d e f g h i : ℕ)
    (ha : ∀ x ∈ [1, b, c, d, e, f, g, h, i], 0 < x)
    (hd : 0 < cycleDenominator [1, b, c, d, e, f, g, h, i])
    (hi : (cycleRoot [1, b, c, d, e, f, g, h, i]).den = 1) :
    cycleRoot [1, b, c, d, e, f, g, h, i] = 1 := by
  have hb : 0 < b := ha b (by simp)
  have hc : 0 < c := ha c (by simp)
  have hd' : 0 < d := ha d (by simp)
  have he : 0 < e := ha e (by simp)
  have hf : 0 < f := ha f (by simp)
  have hg : 0 < g := ha g (by simp)
  have hh : 0 < h := ha h (by simp)
  have hi0 : 0 < i := ha i (by simp)
  rcases (show b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with rfl | rfl | hb3
  · rcases (show c = 1 ∨ 2 ≤ c by omega) with rfl | hc2
    · exact CollatzConjecture.CycleWordNineP11.cycleRoot_nine_p11 1 1 1 d e f g h i rfl rfl rfl
        hd' he hf hg hh hi0 hd hi
    · exact CollatzConjecture.CycleWordNineP12.cycleRoot_nine_p12 1 1 c d e f g h i rfl rfl hc2
        hd' he hf hg hh hi0 hd hi
  · exact CollatzConjecture.CycleWordNineP2.cycleRoot_nine_p2 1 2 c d e f g h i rfl rfl hc
      hd' he hf hg hh hi0 hd hi
  · exact CollatzConjecture.CycleWordNineP3.cycleRoot_nine_p3 1 b c d e f g h i rfl hb3 hc
      hd' he hf hg hh hi0 hd hi

theorem integralCycleWordExclusion_of_words_ge_ten
    (hlong : ∀ w : List ℕ, 10 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply CollatzConjecture.CycleWordsGeNine.integralCycleWordExclusion_of_words_ge_nine
  intro w hlen ha _ _ hd hi
  refine CollatzConjecture.CycleWordRotation.long_words_of_head_one 9 ?_ w hlen ha hd hi
  intro t ht hta htd hti
  rcases t with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, _ | ⟨i, _ | ⟨j, t⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at ht
  · simp at ht
  · simp at ht
  · simp at ht
  · simp at ht
  · simp at ht
  · simp at ht
  · simp at ht
  · exact cycleRoot_nine_head_one b c d e f g h i hta htd hti
  · by_contra hroot
    have hr := cycleWord_sum_range_of_nontrivial_integral_root htd hti hroot
    exact hroot (hlong _ (by simp only [List.length_cons]; omega) hta hr.1 hr.2 htd hti)

theorem noNontrivialCycle_of_words_ge_ten
    (hlong : ∀ w : List ℕ, 10 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    NoNontrivialCycle :=
  noNontrivialCycle_of_integralCycleWordExclusion (integralCycleWordExclusion_of_words_ge_ten hlong)

end CollatzConjecture.CycleWordsGeTen
