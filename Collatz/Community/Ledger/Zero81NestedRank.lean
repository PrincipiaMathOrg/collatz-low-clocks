import Collatz.Community.Ledger.Zero81NestedWords
import Collatz.Community.Ledger.Zero81ExtendedDigits
namespace CollatzConjecture.Zero81NestedRank
open Zero81HeightThreeCells Zero81RankPurchases TriplingNineStackedThree
open TriplingAffineRoute (Form value)
open private cheap303_price from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private low224 from Collatz.Community.Ledger.ThreeSharedEndpointRank
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

theorem price303 (x : ℕ) (p : x%1152∈Zero81NestedWords.residues) (safe : Safe x) :
    ThreeHeightSixRank.W x=81*x := by
  simp only [Zero81NestedWords.residues,List.mem_cons,List.not_mem_nil,or_false] at p
  obtain ⟨m,nine⟩:=safe
  have row : x%144=91 := by omega
  have n64 : ¬64∣3*x-1 := by rintro ⟨i,e⟩;omega
  have n7 : ¬2^7∣3*x-1 := fun h=>n64 ((by decide : 64∣2^7).trans h)
  have n12 : ¬2^12∣3*x-1 := fun h=>n64 ((by decide : 64∣2^12).trans h)
  have n21 : ¬2^21∣3*x-1 := fun h=>n64 ((by decide : 64∣2^21).trans h)
  have h6 : ¬ThreeHeightSixGateCertificates.Height6 x := fun h=>n64 h.2.1
  have c7 : ThreeCompanionSevenRank.Cheap7 x := Or.inr (Or.inl ⟨row,n7,m,nine⟩)
  have deep : ThreeDeepShiftRank.Cheap x := Or.inr (Or.inl ⟨row,n7,m,nine⟩)
  delta ThreeHeightSixRank.W
  rw [ite_eq_left ⟨c7,h6⟩]
  delta ThreeCompanionSevenRank.W
  rw [ite_eq_left c7]
  delta ThreeDeepShiftRank.W
  rw [ite_eq_left deep]
  delta ThreeAllRowsDropRank.W
  rw [ite_eq_left (Or.inr (Or.inl ⟨row,n12,m,nine⟩))]
  let i:=x/144
  have e : x=91+144*i := by unfold i;omega
  have lo : ¬2^21∣272+432*i := by
    have h : 272+432*i=3*x-1 := by omega
    rw [h];exact n21
  have fee : i%8≠5 := by unfold i;omega
  rw [e] at m nine ⊢
  exact cheap303_price i lo m nine fee

theorem price224 (x : ℕ) (p : x%576=244) : ThreeHeightSixRank.W x=81*(57*x) := by
  let k:=x/576
  have e : x=244+288*(2*k) := by unfold k;omega
  have row : x%288=244 := by omega
  have not303 : x%144≠91 := by omega
  have n8 : ¬2^8∣56+72*(x/288) := by rintro ⟨v,h⟩;omega
  have n13 : ¬2^13∣56+72*(x/288) := fun h=>n8 ((by decide : 2^8∣2^13).trans h)
  have n21 : ¬2^21∣x-20 := by rintro ⟨v,h⟩;omega
  have c7 : ThreeCompanionSevenRank.Cheap7 x := Or.inl ⟨row,n8⟩
  have cd : ThreeDeepShiftRank.Cheap x := Or.inl ⟨row,n8⟩
  have h6 : ¬ThreeHeightSixGateCertificates.Height6 x := fun h=>not303 h.1
  have prime : ¬(x%144=91 ∧ ¬2^21∣3*x-1 ∧ x%82944≠11035) := fun h=>not303 h.1
  have k19 : ¬2^19∣56+72*(2*k) := by rintro ⟨v,h⟩;omega
  delta ThreeHeightSixRank.W
  rw [ite_eq_left ⟨c7,h6⟩]
  delta ThreeCompanionSevenRank.W
  rw [ite_eq_left c7]
  delta ThreeDeepShiftRank.W
  rw [ite_eq_left cd]
  delta ThreeAllRowsDropRank.W
  rw [ite_eq_left (Or.inl ⟨row,n13⟩)]
  delta ThreeHeightFourNineRank.W
  rw [ite_eq_left (Or.inl ⟨row,n21⟩)]
  delta ThreeHeightFourTransferRank.W
  rw [ite_eq_right prime,       e,low224 (2*k) k19,residueRank_224,ite_eq_right (by omega : (2*k)%12≠9)]
  ring

def parent (w : Cell) (j : ℕ) : Form := (B w j,db w*27)
def donor (w : Cell) (j : ℕ) : Form := (C w j,w.dc*27)

theorem paid {w : Cell} (ok : good w=true) {j : ℕ} {word : List ℕ}
    (wordOK : Zero81NestedWords.good (parent w j) (donor w j) word=true)
    {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (n : ℕ)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B w (j+27*n))) :
    P (B w (j+27*n))↔P (9*B w (j+27*n)-1) := by
  have pe : value (parent w j) n=B w (j+27*n) := by unfold value parent B;dsimp;ring
  have de : value (donor w j) n=C w (j+27*n) := by unfold value donor C;dsimp;ring
  have cap : 81*(57*value (parent w j) n)≤ThreeHeightSixRank.W (B w (j+27*n)) := by
    rw [pe,physical];exact Zero81MarkedTransfers.budget57 _
  apply transfer ok inv _
  rw [←de]
  apply Zero81NestedWords.useWord wordOK inv
  · intro g pos unit row small m nine
    apply below g pos unit
    rw [price303 _ row ⟨m,nine⟩];exact (Nat.mul_lt_mul_of_pos_left small (by decide)).trans_le cap
  · intro g pos unit row small
    apply below g pos unit
    rw [price224 _ row]
    exact (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left small (by decide)) (by decide)).trans_le cap
#print axioms price303
#print axioms price224
#print axioms paid
end CollatzConjecture.Zero81NestedRank
