import Collatz.Community.Ledger.Row314B01Called17Contact29
import Collatz.Community.Ledger.Row314B01Called17Graph
import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314B01Called17Original
open Row314B01Called17Contact29 (buyer phase)
open Row314CriticalOriginal (old L)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open ThreeHeightSixGateCertificates (value)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

private abbrev carry (j : ℕ) := 1051266+4194304*j
private abbrev parentSix (j : ℕ) := 567730+373248*carry j

/-- The named b81_42 Carry receives an actual CheapSix helper at parameter 19+81j. -/
theorem shield (j : ℕ) : Shield (buyer j) := by
  have six : CheapSix (parentSix j) := by
    apply Or.inl
    refine ⟨by dsimp [parentSix,carry]; omega,
      Row314IndependentOwnOne.replace729_220, .breplace729_220,
      Row314IndependentOwnOne.replace729_220[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 19+81*j, ?_⟩
    change parentSix j = 25163795890+19327352832*(19+81*j)
    dsimp [parentSix,carry]; omega
  have edge : Row314CarrySix.Edge (parentSix j) (buyer j) := by
    refine ⟨⟨567730,373248⟩, Row314FootRank.b81_42, .b81_42,
      Row314FootRank.b81_42[28]'(by decide +kernel), List.getElem_mem (by decide +kernel),
      carry j, rfl, ?_⟩
    change buyer j = 183944530+120932352*carry j
    dsimp [buyer,carry]; omega
  have legacy : Row314RebookCompSix.LegacyH1 (buyer j) := by
    refine ⟨by dsimp [buyer]; omega, Row314FootRank.b81_42, .of81_42,
      by decide +kernel, Row314FootRank.b81_42[28]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), ?_⟩
    change buyer j % 120932352 = 183944530 % 120932352
    dsimp [buyer]; omega
  exact .seed (.seed (Or.inl legacy)) (Or.inr ⟨_,six,edge⟩)

/-- The 4,865-node terminal graph has no primitive origin on this entire licence. -/
theorem no_terminal (j h : ℕ) : ¬Row314CostedPointed.terminal h (buyer j) := by
  rintro ⟨z,_,path,_⟩
  exact Row314B01Called17Graph.no_endpoint path j rfl

/-- The exact literal buyer weight, on the entire licence before the binary contact is imposed. -/
theorem price (j : ℕ) : old (buyer j) = L*buyer j := by
  apply Row314CriticalOriginal.at_shield (by dsimp [buyer]; omega) (shield j)
  rintro ⟨_,h,_,_,_,hit,_⟩
  exact no_terminal j h hit

/-- The two Floor gates at one original Below settle the full named subprogression. -/
theorem original {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P) (v : ℕ)
    (below : Row314CommonRank.Below old P (buyer (phase v))) : ThreeLowPairRank.Q P (buyer (phase v)) :=
  Row314B01Called17Contact29.paid inv v below (price (phase v)).ge

end CollatzConjecture.Row314B01Called17Original
