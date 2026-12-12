import Collatz.Ledger.MixedResiduesMore

/-! # Ordinary source merger on the original offset progression

The source word has 39 odd steps in 60. The companion has four odd
steps in succession. Their affine endpoints agree for every parameter,
and the companion is a smaller positive ternary unit. The retained-source
induction uses this comparison before inspecting the source's row gates.

313 supplied the source clock, the coordinating root supplied the companion,
and the paired and constructive audits checked the arithmetic and its use
in the retained-source reductions of Adrien Deliège and Mohammad Steitieh.
-/

namespace CollatzConjecture.TriplingOriginalOffsetSourceMeet

/-- Every source on this progression meets a smaller positive ternary unit. -/
theorem original_offset_source_meet (j : ℕ) :
    let x := 1079428281107955455 + 2^60*j
    let v := 749476379949104527 + 16*3^35*j
    (shortcutStep^[60] x = shortcutStep^[4] v) ∧
      0 < v ∧ v < x ∧ ¬ 3 ∣ v := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have source := shortcutIterate_add_pow 60 1079428281107955455 j
    rw [show shortcutStep^[60] 1079428281107955455=3794224173492341672 by decide +kernel,
        show shortcutSlope 60 1079428281107955455=3^39 by decide +kernel] at source
    have companion := shortcutIterate_add_pow 4 15 (46842273746819032+3^35*j)
    rw [show shortcutStep^[4] 15=80 by decide +kernel,
        show shortcutSlope 4 15=81 by decide +kernel,
        show 15+2^4*(46842273746819032+3^35*j)=749476379949104527+16*3^35*j by ring] at companion
    rw [source,companion]
    ring
  · positivity
  · norm_num1
    omega
  · rintro ⟨q,hq⟩
    norm_num1 at hq
    omega

#print axioms original_offset_source_meet

end CollatzConjecture.TriplingOriginalOffsetSourceMeet
