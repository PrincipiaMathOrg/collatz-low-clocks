import Collatz.Community.Ledger.Cell28FloorTable
import Collatz.Community.Ledger.Cell28InteriorPrice
namespace CollatzConjecture.Cell28MiddleRows
open Cell28FloorTable (row helper buyer)
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 2048

theorem in_ticket (i : Fin 29) (n : ℕ) (congruence : n%(row i).stride=(row i).gate%(row i).stride) : Row314JointInterior.Donors n := by
  fin_cases i
  · exact ⟨Row314JointInterior.b41472_18610,.b41472_18610Path,Row314JointInterior.b41472_18610[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_37042,.b41472_37042Path,Row314JointInterior.b41472_37042[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b124416_46258,.b124416_46258Path,Row314JointInterior.b124416_46258[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_22194,.b41472_22194Path,Row314JointInterior.b41472_22194[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,Row314JointInterior.b4608_1202[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b4608_2738,.b4608_2738Path,Row314JointInterior.b4608_2738[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,Row314JointInterior.b13824_12978[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_9394,.b41472_9394Path,Row314JointInterior.b41472_9394[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b124416_33970,.b124416_33970Path,Row314JointInterior.b124416_33970[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_19684,.b41472_19684Path,Row314JointInterior.b41472_19684[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b13824_12466,.b13824_12466Path,Row314JointInterior.b13824_12466[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_17586,.b41472_17586Path,Row314JointInterior.b41472_17586[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b124416_6322,.b124416_6322Path,Row314JointInterior.b124416_6322[19]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_6834,.b41472_6834Path,Row314JointInterior.b41472_6834[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_34660,.b41472_34660Path,Row314JointInterior.b41472_34660[17]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b124416_79026,.b124416_79026Path,Row314JointInterior.b124416_79026[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b124416_49842,.b124416_49842Path,Row314JointInterior.b124416_49842[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b124416_79026,.b124416_79026Path,Row314JointInterior.b124416_79026[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_41138,.b41472_41138Path,Row314JointInterior.b41472_41138[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_31204,.b41472_31204Path,Row314JointInterior.b41472_31204[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_9394,.b41472_9394Path,Row314JointInterior.b41472_9394[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b124416_103090,.b124416_103090Path,Row314JointInterior.b124416_103090[9]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b13824_4274,.b13824_4274Path,Row314JointInterior.b13824_4274[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_40420,.b41472_40420Path,Row314JointInterior.b41472_40420[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_34660,.b41472_34660Path,Row314JointInterior.b41472_34660[10]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b124416_60594,.b124416_60594Path,Row314JointInterior.b124416_60594[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b124416_113842,.b124416_113842Path,Row314JointInterior.b124416_113842[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b41472_30052,.b41472_30052Path,Row314JointInterior.b41472_30052[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩
  · exact ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,Row314JointInterior.b124416_106674[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),congruence⟩


theorem unit (L n : ℕ) (five : n%2304=2098) (good : ¬Row314OwnThreeFourFive.Raised n)
    (low : LowDonors n) : Row314MiddleFootprints.weight L n=n :=
  (Row314MiddleRaise.weight_eq (fun pr => pr.2.2.2.1 (Or.inl low)) L).trans
    (Cell28InteriorPrice.unit_price _ _ _ L n five good low)

theorem buyer_unit (L t : ℕ) : Row314MiddleFootprints.weight L (TwoHelperCatalog.B 4 t)=TwoHelperCatalog.B 4 t := by
  have num : (TwoHelperCatalog.B 4 t)%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised (TwoHelperCatalog.B 4 t) := by
    change (19051242651603663922+504857282956046106624*t)%2304=2098 ∧
      ¬Row314OwnThreeFourFive.Raised (19051242651603663922+504857282956046106624*t)
    unfold Row314OwnThreeFourFive.Raised
    omega
  exact unit L _ num.1 num.2 (Or.inl (Cell28InteriorPrice.to_called (Cell28InteriorPrice.reverse_edge t)))

def Registered (r : Cell28FloorTable.Row) := ∃ i : Fin 29,r.gate=(row i).gate ∧ r.stride=(row i).stride

theorem prices (L : ℕ) (r : Cell28FloorTable.Row) (ok : Cell28FloorTable.Accept r) (reg : Registered r) (v : ℕ) :
    Row314MiddleFootprints.weight L (helper r v)=helper r v ∧
    Row314MiddleFootprints.weight L (buyer r v)=buyer r v ∧
    Row314MiddleFootprints.weight L (helper r v)<Row314MiddleFootprints.weight L (buyer r v) := by
  obtain ⟨i,gate,step⟩:=reg
  obtain ⟨_,five,special,hit,small⟩:=Cell28FloorTable.geometry r ok v
  rw [gate,step] at hit
  have donor:=unit L _ five (by unfold Row314OwnThreeFourFive.Raised;omega)
    (Or.inr (Or.inl (in_ticket i _ hit)))
  have fee : Row314MiddleFootprints.weight L (buyer r v)=buyer r v := buyer_unit L _
  exact ⟨donor,fee,by rw [donor,fee];omega⟩

theorem buy (L : ℕ) (r : Cell28FloorTable.Row) (ok : Cell28FloorTable.Accept r) (reg : Registered r)
    (v : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (buyer r v)) :
    TwoHelperRankReplay.Q P (buyer r v) :=
  Cell28FloorTable.buy r ok v inv (prices L r ok reg v).2.2 below

theorem paid (L k : ℕ) (r : Cell28FloorTable.Row) (ok : Cell28FloorTable.Accept r) (reg : Registered r)
    (v : ℕ) (direct : r.ordinary=true) (e : Row314CommonRank.parent k=buyer r v) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) k := by
  obtain ⟨pos,five,_⟩:=Cell28FloorTable.geometry r ok v
  obtain ⟨lo,hi⟩:=Cell28FloorTable.contacts r ok v
  simp only [direct,Bool.not_true,Cell28FloorTable.end0,Bool.false_eq_true,ite_false,ite_true] at lo hi
  refine Or.inr (Or.inr (Or.inl ⟨helper r v,pos,by omega,?_,?_,?_⟩))
  · rw [e];exact (prices L r ok reg v).2.2
  · rw [e];exact ⟨r.clock,0,lo⟩
  · rw [e];exact ⟨r.clock,0,hi⟩

#print axioms prices
#print axioms buy
#print axioms paid
end CollatzConjecture.Cell28MiddleRows
