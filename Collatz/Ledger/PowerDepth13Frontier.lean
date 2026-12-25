import Collatz.Ledger.PowerDepth13Single

/-!
# A single residual price and the depth-13 exceptions

The index of an actual depth-13 buyer determines its H5 owner.
Each positive single-comparison certificate discharges that owner
before a discount can be assigned. The sparse assertion uses the
original address even for a displaced request.
-/
namespace CollatzConjecture.PowerDepth13Frontier
open PowerDepth13Mask (ownerA ownerB buyerA buyerB)
open PowerDepth13Single (Cheaper rayA rayB Sound)
open Row314CommonRank (parent Below Guard)
open Row314ResidualBuyerRank (Source rank)
open Row314PrepaidFrontier (old)
open Row314CommonSparse (cost)
open Row314CriticalTransfer (Valid Link Inv)
open ThreeLowPairRank (Q)
open PowerDirectForest (Outside)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 50000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 4096
variable {h t b d : ℕ} {P : ℕ → Prop}

def Two (S T : ℕ → Prop) (x b : ℕ) :=
  (∃ n, x=ownerA n ∧ b=buyerA n ∧ ¬S n) ∨ (∃ n, x=ownerB n ∧ b=buyerB n ∧ ¬T n)

def Left (S T : ℕ → Prop) (b : ℕ) :=
  ∃ k, Guard k ∧ Row314NestedSiblingRule.Base Extra k ∧ k%8=7 ∧
    ¬Row314OwnerFloorDiscount.Floor (parent k) ∧ ¬Cheaper (parent k) ∧ Two S T (parent k) b

def Off (S T : ℕ → Prop) (h : ℕ) :=
  Outside (parent h) ∧ ¬(2:ℕ)^14 ∣ h ∧
    ((2:ℕ)^13 ∣ h → old (parent h)=parent h ∧ Left S T (parent h))

def Original (S T : ℕ → Prop) (P : ℕ → Prop) :=
  ∀ h, Source h → Off S T h → Below rank P (parent h) → Q P (parent h)

variable {S T : ℕ → Prop}

theorem at_unit (s : Source (2^13*t)) : old (parent (2^13*t))=parent (2^13*t) := by
  classical
  rcases s.stalled with ⟨_,sh⟩|⟨m,_⟩
  · exact ((PowerDirectForty.separated_iff.mpr s).2 (PowerDepth13Mask.on_shield sh)).elim
  exact Row314CostlyTerminalLift.at_discount m

theorem narrow (a : Sound rayA S) (b : Sound rayB T) (s : Source (2^13*t)) :
    Left S T (parent (2^13*t)) := by
  obtain ⟨k,g,base,five,cases,high⟩ := PowerDepth13Mask.of_source s
  have no:=PowerDepth13Single.block base five high
  refine ⟨k,g,base,five,high,no,?_⟩
  rcases cases with ⟨n,eq,addr⟩|⟨n,eq,addr⟩
  · exact .inl ⟨n,eq,addr,fun hit => no (eq.symm ▸ (show Cheaper (ownerA n) from a n hit))⟩
  exact .inr ⟨n,eq,addr,fun hit => no (eq.symm ▸ (show Cheaper (ownerB n) from b n hit))⟩

theorem cut (a : Sound rayA S) (b : Sound rayB T) (s : Source h) : Off S T h := by
  refine ⟨PowerDirectForest.outside s,?_,?_⟩
  · rintro ⟨t,rfl⟩
    exact PowerDepth13Mask.no_even t s
  rintro ⟨t,rfl⟩
  exact ⟨at_unit s,narrow a b s⟩

theorem separate (n m : ℕ) : buyerA n ≠ buyerB m := by
  have left : buyerA n%286654464=274858066 := by unfold buyerA;omega
  have right : buyerB m%286654464=246546514 := by unfold buyerB;omega
  omega

theorem hits_A (q : Left S T (buyerA t)) : ¬S t := by
  obtain ⟨_,_,_,_,_,_,⟨n,_,e,neg⟩|⟨n,_,e,_⟩⟩:=q
  · have equal : t=n := by unfold buyerA at e;omega
    exact equal.symm ▸ neg
  exact (separate _ _ e).elim

theorem hits_B (q : Left S T (buyerB t)) : ¬T t := by
  obtain ⟨_,_,_,_,_,_,⟨n,_,e,_⟩|⟨n,_,e,neg⟩⟩:=q
  · exact (separate _ _ e.symm).elim
  have equal : t=n := by unfold buyerB at e;omega
  exact equal.symm ▸ neg

def On (S T : ℕ → Prop) (b : ℕ) :=
  (∃ t, S t ∧ b=buyerA t) ∨ (∃ t, T t ∧ b=buyerB t)

theorem no_source (a : Sound rayA S) (c : Sound rayB T) (on : On S T (parent h)) :
    ¬Source h := by
  intro src
  have dvd : (2:ℕ)^13 ∣ h := by
    rcases on with ⟨n,_,e⟩|⟨n,_,e⟩
    · unfold parent buyerA at e;omega
    unfold parent buyerB at e;omega
  have left := ((cut a c src).2.2 dvd).2
  rcases on with ⟨n,yes,e⟩|⟨n,yes,e⟩
  · exact hits_A (e ▸ left) yes
  exact hits_B (e ▸ left) yes

theorem no_link (a : Sound rayA S) (c : Sound rayB T) (on : On S T b) :
    ¬Link cost d old b := by
  intro l
  obtain ⟨k,rfl,s,_⟩ := Row314CriticalHead.guards l.flip.active
  exact no_source a c on s

theorem paid (a : Sound rayA S) (c : Sound rayB T) (on : On S T b)
    (inv : Inv P) : Below old P b → Q P b := by
  intro low
  by_contra bad
  have vb : Valid b := by
    rcases on with ⟨n,_,rfl⟩|⟨n,_,rfl⟩
    · unfold Valid buyerA; omega
    unfold Valid buyerB; omega
  obtain ⟨d,l,_⟩:=Row314CommonSparse.forward (b:=b) ⟨vb,P,inv,low,bad⟩
  exact no_link a c on l.flip

theorem at_rank (a : Sound rayA S) (c : Sound rayB T) (on : On S T b)
    (inv : Inv P) : Below rank P b → Q P b :=
  (Row314CriticalHead.step inv _).mp (paid a c on inv)

theorem sparse (a : Sound rayA S) (c : Sound rayB T) (on : On S T b)
    (inv : Inv P) : Below cost P b → Q P b := by
  have prot : b%144≠10 := by
    rcases on with ⟨n,_,rfl⟩|⟨n,_,rfl⟩
    · unfold buyerA;omega
    unfold buyerB;omega
  exact Row314CommonSparse.replay prot inv (at_rank a c on inv)

theorem original (a : Sound rayA S) (b : Sound rayB T) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Original S T ReachesOne := by
  refine PowerDirectForest.original_iff.trans ?_
  exact ⟨fun f h s o => f h s o.1,fun f h s _ => f h s (cut a b s)⟩

theorem transfer (a : Sound rayA S) (b : Sound rayB T) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ PowerDirectMatch.Remaining (Off S T) :=
  PowerDirectMatch.carry (fun _ => cut a b)

#print axioms at_unit
#print axioms narrow
#print axioms cut
#print axioms separate
#print axioms hits_A
#print axioms hits_B
#print axioms no_source
#print axioms no_link
#print axioms paid
#print axioms at_rank
#print axioms sparse
#print axioms original
#print axioms transfer
end CollatzConjecture.PowerDepth13Frontier
