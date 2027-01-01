import Collatz.Community.Ledger.Row314Exact31ChargeBuyer
import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314Exact31TenthFinal
open Row314Exact31ChargeBuyer (source original_of_witness)
open Row314Exact31ThirdCharge (buyer)
open Row314RunOneSourceOriginalClient (Witness)
open Row314RunOneSourceOriginal (stock)
open Row314AffineWordReplay (sound)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling

set_option maxHeartbeats 3500000
set_option maxRecDepth 13000


namespace interior
abbrev parameter (j : ℕ) := 1157554+129140163*j
abbrev donor (j : ℕ) := 857851607157817713165014354772136498+95704415696513942849074108340184809472*j

theorem wallet (j : ℕ) : stock (donor j)=donor j := by
  apply stock_floor (by dsimp [donor]; omega) (by unfold Row314OwnThreeFourFive.Raised; dsimp [donor]; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,Row314JointInterior.b41472_12772[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (857851607157817713165014354772136498+95704415696513942849074108340184809472*j)%1207959552=1579979314%1207959552
  omega

theorem witness (j : ℕ) : Witness (source (parameter j)) := by
  refine ⟨donor j,by dsimp [donor]; omega,by dsimp [donor]; omega,?_,Or.inl ⟨?_,?_⟩⟩
  · rw [wallet]; dsimp [source,parameter,donor]; omega
  · refine ⟨43,123,?_⟩
    have src : source (parameter j)=601234487297895834666802+67075464827861024737591296*j := by unfold source parameter; omega
    have dst : donor j=857851607157817713165014354772136498+95704415696513942849074108340184809472*j := by unfold donor; omega
    rw [src,dst]
    exact (sound 43 601234487297895834666802 67075464827861024737591296 714990744081729588905 79766443076872509863361 (by decide +kernel) j).trans
      (sound 123 857851607157817713165014354772136498 95704415696513942849074108340184809472 714990744081729588905 79766443076872509863361 (by decide +kernel) j).symm
  · refine ⟨43,123,?_⟩
    have src : 9*source (parameter j)-1=5411110385681062512001217+603679183450749222638321664*j := by unfold source parameter; omega
    have dst : 9*donor j-1=7720664464420359418485129192949228481+861339741268625485641666975061663285248*j := by unfold donor; omega
    rw [src,dst]
    exact (sound 43 5411110385681062512001217 603679183450749222638321664 19304750090206698900098 2153693963075557766310747 (by decide +kernel) j).trans
      (sound 123 7720664464420359418485129192949228481 861339741268625485641666975061663285248 19304750090206698900098 2153693963075557766310747 (by decide +kernel) j).symm

theorem original (t : ℕ)
    (test : Row314CofactorCharge.reading 4036138705162619529490 39 21 1157554 0 17 (buyer t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) := by
  obtain ⟨j,eq⟩ := (Row314Exact31ThirdCharge.read_address t 1157554 17).mp test
  apply original_of_witness t _ inv prior
  rw [eq]
  exact witness j

#print axioms original
end interior


namespace firstCalled
abbrev parameter (j : ℕ) := 67974238+3486784401*j
abbrev donor (j : ℕ) := 5597221436040935672818842904865067826+287113247089541828547222325020554428416*j

theorem wallet (j : ℕ) : stock (donor j)=donor j := by
  apply stock_floor (by dsimp [donor]; omega) (by unfold Row314OwnThreeFourFive.Raised; dsimp [donor]; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨237970,419904⟩,Row314JointCheap.book729_413,.of729_413,Row314JointCheap.book729_413[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(197700975066324010524708885788+10141204801825835211973625643008*j),?_,?_⟩
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (237970+419904*(197700975066324010524708885788+10141204801825835211973625643008*j))%147456=198802%147456
    omega
  · change (5597221436040935672818842904865067826+287113247089541828547222325020554428416*j)=16044850+28311552*(197700975066324010524708885788+10141204801825835211973625643008*j)
    omega

theorem witness (j : ℕ) : Witness (source (parameter j)) := by
  refine ⟨donor j,by dsimp [donor]; omega,by dsimp [donor]; omega,?_,Or.inr ⟨?_,?_⟩⟩
  · rw [wallet]; dsimp [source,parameter,donor]; omega
  · refine ⟨43,123,?_⟩
    have src : source (parameter j)=35305853355994108381710130+1811037550352247667914964992*j := by unfold source parameter; omega
    have dst : 9*donor j-1=50374992924368421055369586143785610433+2584019223805876456925000925184989855744*j := by unfold donor; omega
    rw [src,dst]
    exact (sound 43 35305853355994108381710130 1811037550352247667914964992 41985878878792990560653 2153693963075557766310747 (by decide +kernel) j).trans
      (sound 123 50374992924368421055369586143785610433 2584019223805876456925000925184989855744 41985878878792990560653 2153693963075557766310747 (by decide +kernel) j).symm
  · refine ⟨43,123,?_⟩
    have src : 9*source (parameter j)-1=317752680203946975435391169+16299337953170229011234684928*j := by unfold source parameter; omega
    have dst : donor j=5597221436040935672818842904865067826+287113247089541828547222325020554428416*j := by unfold donor; omega
    rw [src,dst]
    exact (sound 43 317752680203946975435391169 16299337953170229011234684928 1133618729727410745137294 58149737003040059690390169 (by decide +kernel) j).trans
      (sound 123 5597221436040935672818842904865067826 287113247089541828547222325020554428416 1133618729727410745137294 58149737003040059690390169 (by decide +kernel) j).symm

theorem original (t : ℕ)
    (test : Row314CofactorCharge.reading 4036138705162619529490 39 21 67974238 0 20 (buyer t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) := by
  obtain ⟨j,eq⟩ := (Row314Exact31ThirdCharge.read_address t 67974238 20).mp test
  apply original_of_witness t _ inv prior
  rw [eq]
  exact witness j

#print axioms original
end firstCalled


namespace secondCalled
abbrev parameter (j : ℕ) := 1230235705+3486784401*j
abbrev donor (j : ℕ) := 101301637132554878521892951245049877298+287113247089541828547222325020554428416*j

theorem wallet (j : ℕ) : stock (donor j)=donor j := by
  apply stock_floor (by dsimp [donor]; omega) (by unfold Row314OwnThreeFourFive.Raised; dsimp [donor]; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨517906,419904⟩,Row314JointCheap.book729_170,.of729_170,Row314JointCheap.book729_170[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(3578102575674935747849250766790+10141204801825835211973625643008*j),?_,?_⟩
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (517906+419904*(3578102575674935747849250766790+10141204801825835211973625643008*j))%147456=198802%147456
    omega
  · change (101301637132554878521892951245049877298+287113247089541828547222325020554428416*j)=34919218+28311552*(3578102575674935747849250766790+10141204801825835211973625643008*j)
    omega

theorem witness (j : ℕ) : Witness (source (parameter j)) := by
  refine ⟨donor j,by dsimp [donor]; omega,by dsimp [donor]; omega,?_,Or.inr ⟨?_,?_⟩⟩
  · rw [wallet]; dsimp [source,parameter,donor]; omega
  · refine ⟨43,123,?_⟩
    have src : source (parameter j)=638985036806743331020031794+1811037550352247667914964992*j := by unfold source parameter; omega
    have dst : 9*donor j-1=911714734192993906697036561205448895681+2584019223805876456925000925184989855744*j := by unfold donor; omega
    rw [src,dst]
    exact (sound 43 638985036806743331020031794 1811037550352247667914964992 759883866570645579330902 2153693963075557766310747 (by decide +kernel) j).trans
      (sound 123 911714734192993906697036561205448895681 2584019223805876456925000925184989855744 759883866570645579330902 2153693963075557766310747 (by decide +kernel) j).symm
  · refine ⟨43,123,?_⟩
    have src : 9*source (parameter j)-1=5750865331260689979180286145+16299337953170229011234684928*j := by unfold source parameter; omega
    have dst : donor j=101301637132554878521892951245049877298+287113247089541828547222325020554428416*j := by unfold donor; omega
    rw [src,dst]
    exact (sound 43 5750865331260689979180286145 16299337953170229011234684928 20516864397407430641934017 58149737003040059690390169 (by decide +kernel) j).trans
      (sound 123 101301637132554878521892951245049877298 287113247089541828547222325020554428416 20516864397407430641934017 58149737003040059690390169 (by decide +kernel) j).symm

theorem original (t : ℕ)
    (test : Row314CofactorCharge.reading 4036138705162619529490 39 21 1230235705 0 20 (buyer t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) := by
  obtain ⟨j,eq⟩ := (Row314Exact31ThirdCharge.read_address t 1230235705 20).mp test
  apply original_of_witness t _ inv prior
  rw [eq]
  exact witness j

#print axioms original
end secondCalled

end CollatzConjecture.Row314Exact31TenthFinal
