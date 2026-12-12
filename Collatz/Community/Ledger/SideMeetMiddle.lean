import Collatz.Community.Ledger.SideMeetReturn
import Collatz.Community.Ledger.SideWordsTickets
import Collatz.Community.Ledger.SideDoubleTickets
import Collatz.Community.Ledger.Row314MiddleCrossed2533

namespace CollatzConjecture.SideMeetMiddle
open SideMeetReturn SideMeetGuards KeptPairLanguage KeptPairTile
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314MiddleFootprints (weight Explicit)
open Row314CommonRank (parent Paid)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem explicit {i : ℕ} (good : Free i) (hit : Shield (parent i)) : Explicit i := by
  obtain ⟨even,named,six,a,b,c⟩:=good
  refine ⟨Or.inl ⟨even,hit⟩,named,six,?_⟩
  rintro (m|m|m|⟨v,eq,_⟩)
  · exact a m
  · exact b m
  · exact c m
  omega

theorem single (b : SideMeetWords.Row) (mem : b∈SideMeetWords.rows) (z L : ℕ) :
    Explicit (SideMeetWords.idx b z) ∧ Paid (weight L) (SideMeetWords.idx b z) := by
  obtain ⟨fr,⟨legacy,y,donor,edge⟩,pay⟩:=SideWordsTickets.complete b mem z (weight L)
  exact ⟨explicit fr (.seed (.seed (Or.inl legacy)) (Or.inr ⟨y,.inl donor,edge⟩)),pay⟩

theorem double (b : SideMeetDouble.Row) (mem : b∈SideMeetDouble.rows) (z L : ℕ) :
    Explicit (SideMeetDouble.idx b z) ∧ Paid (weight L) (SideMeetDouble.idx b z) := by
  obtain ⟨fr,⟨legacy,y,donor,edge⟩,pay⟩:=SideDoubleTickets.complete b mem z (weight L)
  exact ⟨explicit fr (.seed (.seed (Or.inl legacy)) (Or.inr ⟨y,.inl donor,edge⟩)),pay⟩

theorem fee (L : ℕ) {x : ℕ} (row : x%576=82) (im : Row314RepriceLower.DirectImages x) :
    weight L x=2^30*x := by
  have live : ThreeRow224Price.Live x := by
    rw [show x=82+576*(x/576) by omega];exact Original54HeightOneRank.live _
  have charge := Row314MiddleCrossed2533.helper_fee row (Row314CarrySixShield.direct im)
  change ThreeRow314Price.weight L _ _ x=_
  rw [ThreeRow314Price.at_open314 live (by omega),charge]

theorem family {p : Port} (mem : p∈ports) (w : List Tile) (hw : ∀ t∈w,t∈loops)
    {f : Tile} (hf : f∈exits) :
    ∃ r, r<2^bits (w++[f]) ∧ ∀ i L : ℕ,
      let u:=v p (r+2^bits (w++[f])*i)
      Explicit (h p.lane u) ∧ Paid (weight L) (h p.lane u) := by
  obtain ⟨r,sm,ans⟩:=words mem w hw hf
  refine ⟨r,sm,?_⟩
  intro i L
  let u:=v p (r+2^bits (w++[f])*i)
  let j:=bits (w++[f])+p.j
  obtain ⟨fr,hi⟩:=ans i
  obtain ⟨ci,gi,lt,eq,co,go,_⟩:=geometry p.lane u
  have form : C p.lane u=parent (h p.lane u) := eq
  have sh : Shield (parent (h p.lane u)) := by rw [←form];exact Row314CarrySixShield.direct ci
  refine ⟨explicit fr sh,Or.inr (Or.inr (Or.inl ?_))⟩
  change ∃ a, 0<a ∧ a%9=1 ∧ weight L a<weight L (parent (h p.lane u)) ∧
    Row314SmallerTransfers.Meets (parent (h p.lane u)) a ∧
    Row314SmallerTransfers.Meets (9*parent (h p.lane u)-1) (9*a-1)
  rw [←form]
  refine ⟨G p.lane u,by omega,by omega,?_,⟨8,4,(original ..).1⟩,⟨j+9,j+5,hi⟩⟩
  rw [fee L go gi,fee L co ci]
  exact Nat.mul_lt_mul_of_pos_left lt (by decide)

#print axioms single
#print axioms double
#print axioms family
end CollatzConjecture.SideMeetMiddle
