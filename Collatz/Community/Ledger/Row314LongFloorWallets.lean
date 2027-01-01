import Collatz.Community.Ledger.Row314Shared54Source
namespace CollatzConjecture.Row314LongFloorWallets
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem w3601140 (k : ℕ) : stock (4294915204085898479415323430706 + 17113283103081096920205493272576 * k) = (4294915204085898479415323430706 + 17113283103081096920205493272576 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨205714,419904⟩,Row314JointCheap.book729_357,.of729_357,Row314JointCheap.book729_357[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(37925465937772490178349 + 151115727451828646838272 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_223,.of243_223,Row314FootRank.b243_223[19]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (205714+419904*(37925465937772490178349 + 151115727451828646838272 * k)) % 42467328 = 81475282 % 42467328
    omega
  · change (4294915204085898479415323430706 + 17113283103081096920205493272576 * k) = 55480114+113246208*(37925465937772490178349 + 151115727451828646838272 * k)
    omega


theorem w5943293 (k : ℕ) : stock (295345568237489208781784884018 + 713053462628379038341895553024 * k) = (295345568237489208781784884018 + 713053462628379038341895553024 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inr
  apply Or.inl
  have addr : (295345568237489208781784884018 + 713053462628379038341895553024 * k) = 132185465650+77309411328*(3820305486280693681 + 9223372036854775808 * k) := by omega
  rw [addr]
  exact Row314DirectSupport.Donors.gate3 _


theorem w6182795 (k : ℕ) : stock (19663831161644001932152739399986 + 45635421608216258453881315393536 * k) = (19663831161644001932152739399986 + 45635421608216258453881315393536 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[3]'(by decide +kernel), List.getElem_mem (by decide +kernel),(32557101980917986783968 + 75557863725914323419136 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_27,.of243_27,Row314FootRank.b243_27[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(32557101980917986783968 + 75557863725914323419136 * k)) % 4718592 = 5246866 % 4718592
    omega
  · change (19663831161644001932152739399986 + 45635421608216258453881315393536 * k) = 786368818+603979776*(32557101980917986783968 + 75557863725914323419136 * k)
    omega


theorem w8384109 (k : ℕ) : stock (9999342905112930786150487854898 + 17113283103081096920205493272576 * k) = (9999342905112930786150487854898 + 17113283103081096920205493272576 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨485650,419904⟩,Row314JointCheap.book729_114,.of729_114,Row314JointCheap.book729_114[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(88297375088382039124439 + 151115727451828646838272 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_223,.of243_223,Row314FootRank.b243_223[19]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (485650+419904*(88297375088382039124439 + 151115727451828646838272 * k)) % 42467328 = 81475282 % 42467328
    omega
  · change (9999342905112930786150487854898 + 17113283103081096920205493272576 * k) = 130977586+113246208*(88297375088382039124439 + 151115727451828646838272 * k)
    omega


#print axioms w3601140
#print axioms w5943293
#print axioms w6182795
#print axioms w8384109
end CollatzConjecture.Row314LongFloorWallets
