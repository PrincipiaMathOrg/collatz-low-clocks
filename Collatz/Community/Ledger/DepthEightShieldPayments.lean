import Collatz.Community.Ledger.DepthEightShieldContacts
import Collatz.Community.Ledger.MersenneAdjacentPrice
import Collatz.Community.Ledger.TernaryRow82Book
import Collatz.Community.Ledger.Cell28MiddleRows
import Collatz.Community.Ledger.Original54HeightOneRank
namespace CollatzConjecture.DepthEightShieldPayments
open Function DepthEightShieldContacts
open private lab from Collatz.Community.Ledger.MersenneFiveWords
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TariffBottom (parent Goal)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

private theorem h1_fee (E : ℕ→Prop) (L n : ℕ) (one : n%576=82) (held : Shield n) :
    Row314MiddleRaise.weight E L n=2^30*n := by
  have off : ¬Row314MiddleRaise.Promoted E n := fun h=>by have five:=h.1;omega
  rw [Row314MiddleRaise.weight_eq off]
  let fee:=Row314TwoFamilyPrice.price Row314TwoFamilyIndependentFootprints.CheapSix Shield
    Row314LocalizedFootprints.LowDonors Row314TwoFamilyIndependentFootprints.Donors Row314OwnOneFullGradeTable.grade
  have exactFee : fee n=2^30 := by
    dsimp only [fee]
    rw [Row314TwoFamilyPrice.off_six Row314OwnOneFullGradeTable.grade (by omega : n%4608≠946)]
    exact Row314FlexiblePrice.at_low _ one held
  have eq : n=82+576*(n/576) := by omega
  have live : ThreeRow224Price.Live n := by rw [eq];exact Original54HeightOneRank.live _
  change ThreeRow314Price.weight L fee _ n=_
  rw [ThreeRow314Price.at_open314 live (by omega),exactFee]

private theorem unit (E : ℕ→Prop) (L n : ℕ) (i : Fin 29) (five : n%2304=2098)
    (off : n%9437184≠6010930) (ticketHit : n%(Cell28FloorTable.row i).stride=(Cell28FloorTable.row i).gate%(Cell28FloorTable.row i).stride) :
    Row314MiddleRaise.weight E L n=n := by
  have low : Row314LocalizedFootprints.LowDonors n:=Or.inr (Or.inl (Cell28MiddleRows.in_ticket i n ticketHit))
  have old:=Cell28MiddleRows.unit L n five (by unfold Row314OwnThreeFourFive.Raised;omega) low
  have fixed:=Row314MiddleRaise.weight_eq (E:=E) (b:=n) (fun h=>h.2.2.2.1 (Or.inl low)) L
  have middle:=Row314MiddleRaise.weight_eq (E:=Row314MiddleFootprints.Allowed) (b:=n) (fun h=>h.2.2.2.1 (Or.inl low)) L
  exact fixed.trans (middle.symm.trans old)

namespace ProofA
open A
def h (q : ℕ) := (b q-82)/288

theorem demand (q : ℕ) : parent (h q)=b q ∧ h q%2=0 ∧ Shield (b q) := by
  refine ⟨?_,?_,?_⟩
  · change 82+288*((b q-82)/288)=b q
    unfold b;omega
  · unfold h b;omega
  rw [direct q]
  exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray4 _)

theorem original {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (origin q)) :
    EvenCoverActualParent.W (origin q)=81000*origin q ∧
    EvenCoverActualParent.W (b q)=243000*b q ∧ EvenCoverActualParent.W (b q)<EvenCoverActualParent.W (origin q) ∧
    (P (81*v q-1) ↔ P (v q-1)) := by
  obtain ⟨_,_,_,even,pos,row,sm,_⟩:=shape q
  have norm : MersenneFiveWords.normal (origin q) := by
    left;unfold origin k;refine ⟨by omega,?_,by omega⟩;rintro ⟨n,hn⟩;omega
  have outer:=MersenneAdjacentPrice.exact_fee norm
  have inner:=TernaryRow82Book.fee82 row
  have strict : EvenCoverActualParent.W (b q)<EvenCoverActualParent.W (origin q) := by rw [outer,inner];omega
  have paid:=below (b q) pos (by omega) strict
  obtain ⟨hi,lo⟩:=heads q
  have i:=lab inv 22 (81*v q-1)
  have j:=lab inv 22 (v q-1)
  rw [hi] at i;rw [lo] at j
  exact ⟨outer,inner,strict,i.trans (paid.trans j.symm)⟩

theorem fees (E : ℕ→Prop) (L q : ℕ) :
    Row314MiddleRaise.weight E L (b q)=2^30*b q ∧ Row314MiddleRaise.weight E L (c q)=c q ∧
    Row314MiddleRaise.weight E L (c q)<Row314MiddleRaise.weight E L (b q) := by
  obtain ⟨_,_,_,_,_,one,_,_,five,off,ticketHit,_,sm⟩:=shape q
  have bp:=h1_fee E L _ one (demand q).2.2
  have cp:=unit E L _ 4 five off ticketHit
  exact ⟨bp,cp,by rw [bp,cp];exact sm⟩

theorem paid (E : ℕ→Prop) (L q : ℕ) : Row314CommonRank.Paid (Row314MiddleRaise.weight E L) (h q) := by
  obtain ⟨_,_,_,_,_,_,_,pos,five,_⟩:=shape q
  have e : Row314CommonRank.parent (h q)=b q := (demand q).1
  obtain ⟨lower,upper⟩:=floor q
  apply Or.inr;apply Or.inr;apply Or.inl
  rw [e]
  exact ⟨c q,pos,by omega,(fees E L q).2.2,
    ⟨0,46,lower.symm⟩,⟨0,46,upper.symm⟩⟩

theorem current (E : ℕ→Prop) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (L q : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (b q)) :
    (P (b q) ↔ P (9*b q-1)) ∧ (P (81*v q-1) ↔ P (v q-1)) := by
  obtain ⟨_,_,_,_,_,_,_,pos,five,_⟩:=shape q
  have gate:=below (c q) pos (by omega) (fees E L q).2.2
  obtain ⟨lo,hi⟩:=floor q
  have x:=lab inv 46 (c q)
  have y:=lab inv 46 (9*c q-1)
  rw [lo] at x;rw [hi] at y
  have endpoint:=x.symm.trans (gate.trans y)
  obtain ⟨head,tail'⟩:=heads q
  have p:=lab inv 22 (81*v q-1)
  have z:=lab inv 22 (v q-1)
  rw [head] at p;rw [tail'] at z
  exact ⟨endpoint,p.trans (endpoint.trans z.symm)⟩

#print axioms original
#print axioms demand
#print axioms fees
#print axioms current
#print axioms paid
end ProofA

namespace ProofB
open B
def h (q : ℕ) := (b q-82)/288

theorem demand (q : ℕ) : parent (h q)=b q ∧ h q%2=0 ∧ Shield (b q) := by
  refine ⟨?_,?_,?_⟩
  · change 82+288*((b q-82)/288)=b q
    unfold b;omega
  · unfold h b;omega
  rw [direct q]
  exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray4 _)

theorem original {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (origin q)) :
    EvenCoverActualParent.W (origin q)=81000*origin q ∧
    EvenCoverActualParent.W (b q)=243000*b q ∧ EvenCoverActualParent.W (b q)<EvenCoverActualParent.W (origin q) ∧
    (P (81*v q-1) ↔ P (v q-1)) := by
  obtain ⟨_,_,_,even,pos,row,sm,_⟩:=shape q
  have norm : MersenneFiveWords.normal (origin q) := by
    left;unfold origin k;refine ⟨by omega,?_,by omega⟩;rintro ⟨n,hn⟩;omega
  have outer:=MersenneAdjacentPrice.exact_fee norm
  have inner:=TernaryRow82Book.fee82 row
  have strict : EvenCoverActualParent.W (b q)<EvenCoverActualParent.W (origin q) := by rw [outer,inner];omega
  have paid:=below (b q) pos (by omega) strict
  obtain ⟨hi,lo⟩:=heads q
  have i:=lab inv 22 (81*v q-1)
  have j:=lab inv 22 (v q-1)
  rw [hi] at i;rw [lo] at j
  exact ⟨outer,inner,strict,i.trans (paid.trans j.symm)⟩

theorem fees (E : ℕ→Prop) (L q : ℕ) :
    Row314MiddleRaise.weight E L (b q)=2^30*b q ∧ Row314MiddleRaise.weight E L (c q)=c q ∧
    Row314MiddleRaise.weight E L (c q)<Row314MiddleRaise.weight E L (b q) := by
  obtain ⟨_,_,_,_,_,one,_,_,five,off,ticketHit,_,sm⟩:=shape q
  have bp:=h1_fee E L _ one (demand q).2.2
  have cp:=unit E L _ 14 five off ticketHit
  exact ⟨bp,cp,by rw [bp,cp];exact sm⟩

theorem paid (E : ℕ→Prop) (L q : ℕ) : Row314CommonRank.Paid (Row314MiddleRaise.weight E L) (h q) := by
  obtain ⟨_,_,_,_,_,_,_,pos,five,_⟩:=shape q
  have e : Row314CommonRank.parent (h q)=b q := (demand q).1
  obtain ⟨lower,upper⟩:=floor q
  apply Or.inr;apply Or.inr;apply Or.inl
  rw [e]
  exact ⟨c q,pos,by omega,(fees E L q).2.2,
    ⟨0,44,lower.symm⟩,⟨0,44,upper.symm⟩⟩

theorem current (E : ℕ→Prop) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (L q : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (b q)) :
    (P (b q) ↔ P (9*b q-1)) ∧ (P (81*v q-1) ↔ P (v q-1)) := by
  obtain ⟨_,_,_,_,_,_,_,pos,five,_⟩:=shape q
  have gate:=below (c q) pos (by omega) (fees E L q).2.2
  obtain ⟨lo,hi⟩:=floor q
  have x:=lab inv 44 (c q)
  have y:=lab inv 44 (9*c q-1)
  rw [lo] at x;rw [hi] at y
  have endpoint:=x.symm.trans (gate.trans y)
  obtain ⟨head,tail'⟩:=heads q
  have p:=lab inv 22 (81*v q-1)
  have z:=lab inv 22 (v q-1)
  rw [head] at p;rw [tail'] at z
  exact ⟨endpoint,p.trans (endpoint.trans z.symm)⟩

#print axioms original
#print axioms demand
#print axioms fees
#print axioms current
#print axioms paid
end ProofB
end CollatzConjecture.DepthEightShieldPayments
