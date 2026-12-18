import Collatz.Community.Ledger.Row314RelayLow
import Collatz.Community.Ledger.Row314RelayPins
import Collatz.Community.Ledger.Row314RelaySplice

/-!
Eighteen comparisons on the first path and seven on the second
before erasing equal intervals. Two progressions at clock 72 replace
every higher level. Each physical position carries just one direction.
-/
namespace CollatzConjecture.Row314RelayFew
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F AtE)
open Row314RelayTag (UnitBase)
open Row314RelayBeam (One point price)
open Row314RelayClose (Link Backward Forward Given)
open Row314RelaySplice (Kept)
open Row314RelayLow (A Z Seeds eighteen seven)
open Row314RelaySwitch (down)
open Row314RelayDrop (Down jump)
open Row314RelayArrows (Active Below Arrow)
open Row314RelayPins (paidAt Enough Earlier Remaining)
open ThreeHeightSixGateCertificates (value)
set_option maxHeartbeats 16000000
set_option maxRecDepth 62000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {x y j k u n b : ℕ} {s r : Bool} {e : Link}

def layer (e : Link) (n : ℕ) :=
  (Backward e ∧ n=18) ∨ (Forward e ∧ n=7)

def site (x j : ℕ) :=
  ∃ e n t, layer e n ∧ x=value e.base t ∧ Kept e n j

def Pick (u : ℕ) (s : Bool) :=
  (∃ v, u=A v ∧ s=false) ∨ (∃ v, u=Z v ∧ s=true) ∨
  ∃ x j, UnitBase x ∧ site x j ∧ u=point x j ∧ s=down x

abbrev Law := Row314RelayPins.Given Pick
abbrev plan := paidAt Pick
noncomputable abbrev rank := Row314RelayArrows.rank plan

theorem height (a : site x j) : j<18 := by
  obtain ⟨e,n,t,h,_,p⟩:=a
  have l:=p.1
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega

def away (u : ℕ) := u%512≠91 ∧ u%512≠421

def good (e : Link) : Bool :=
  decide (e.base.slope%512=0) &&
    (List.range 18).all (fun j =>
      decide (point e.base.constant j%512≠91 ∧ point e.base.constant j%512≠421))

private theorem partGood (a : layer e n) : good e=true := by
  rcases a with ⟨(h|h|h|h),_⟩|⟨(h|h|h),_⟩
  · exact (List.all_eq_true.mp (show Row314RelayClose.back0.all good=true by decide +kernel)) e h.1
  · exact (List.all_eq_true.mp (show Row314RelayClose.back1.all good=true by decide +kernel)) e h.1
  · exact (List.all_eq_true.mp (show Row314RelayClose.back2.all good=true by decide +kernel)) e h.1
  · exact (List.all_eq_true.mp (show Row314RelayClose.back3.all good=true by decide +kernel)) e h.1
  · exact (List.all_eq_true.mp (show Row314RelayClose.out0.all good=true by decide +kernel)) e h.1
  · exact (List.all_eq_true.mp (show Row314RelayClose.out1.all good=true by decide +kernel)) e h.1
  · exact (List.all_eq_true.mp (show Row314RelayClose.out2.all good=true by decide +kernel)) e h.1

theorem separate (a : site x j) : away (point x j) := by
  have l:=height a
  obtain ⟨e,n,t,z,rfl,_⟩:=a
  have h:=partGood z
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  have w:=of_decide_eq_true (List.all_eq_true.mp h.2 j (List.mem_range.mpr l))
  have m : value e.base t %512=e.base.constant%512 := by
    unfold value
    rw [Nat.add_mod,Nat.mul_mod,h.1,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  have q : point (value e.base t) j%512=point e.base.constant j%512 := by
    unfold point
    split
    · rw [Nat.mul_mod,m,← Nat.mul_mod]
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_mod,m,← Nat.mul_mod]
  unfold away
  rw [q]
  exact w

theorem same (g : Pick u s) (h : Pick u r) : s=r := by
  rcases g with ⟨v,rfl,rfl⟩|⟨v,rfl,rfl⟩|⟨x,j,p,a,rfl,rfl⟩ <;>
    rcases h with ⟨w,l,rfl⟩|⟨w,l,rfl⟩|⟨y,k,q,c,l,rfl⟩
  · rfl
  · unfold A Z at l;omega
  · have z:=separate c;unfold away at z;unfold A at l;omega
  · unfold A Z at l;omega
  · rfl
  · have z:=separate c;unfold away at z;unfold Z at l;omega
  · have z:=separate a;unfold away at z;unfold A at l;omega
  · have z:=separate a;unfold away at z;unfold Z at l;omega
  · rw [Row314RelayBeam.base (j:=j) (k:=k) p q l]

theorem canon (g : Pick u s) : u%4≠0 := by
  rcases g with ⟨v,rfl,_⟩|⟨v,rfl,_⟩|⟨x,j,p,_,rfl,_⟩
  · unfold A;omega
  · unfold Z;omega
  exact Row314RelayBeam.canonical p j

theorem seed (h : Law P) : Seeds P :=
  ⟨fun v => h (A v) false (.inl ⟨v,rfl,rfl⟩),
   fun v => h (Z v) true (.inr (.inl ⟨v,rfl,rfl⟩))⟩

theorem grant (i : Inv P) (h : Law P) (t : ℕ) (l : layer e n)
    (last : ∀ x, x%3≠0 → (P x ↔ F P (point x n))) :
    Given P (value e.base t) := by
  intro o p
  apply Row314RelaySplice.send (e:=e) (n:=n) i t (last _ p)
  intro j a
  exact h _ _ (.inr (.inr ⟨_,j,⟨o,p⟩,⟨e,n,t,l,rfl,a⟩,rfl,rfl⟩))

theorem drop (i : Inv P) (h : Law P) : Down P := by
  intro t
  apply Row314RelayClose.drop i t
  intro e z
  apply grant (e:=e) (n:=18) i h t (.inl ⟨z,rfl⟩)
  intro x p
  exact eighteen i (seed h) p

theorem rise (i : Inv P) (h : Law P) (t : ℕ) : F P t → F P (6*t) := by
  have d:=drop i h
  apply Row314RelayClose.rise i t (fun _ p => jump i d p)
  intro e z
  apply grant (e:=e) (n:=7) i h t (.inr ⟨z,rfl⟩)
  intro x p
  exact seven i d p

theorem enough : Enough Pick where
  canon := fun _ _ a => canon a
  same := fun _ _ _ a b => same a b
  full := fun _ i h t => ⟨rise i h t,drop i h t⟩

theorem cover : Row314RelayArrows.Cover plan := Row314RelayPins.cover enough

theorem only (h : Active plan b s) :
    Row314RelayCenters.Ask b ∧ ∃ u, Pick u s ∧ b=price u := by
  have g:=Row314RelayArrows.selected cover h
  exact ⟨Row314RelayPins.subset enough g,g⟩

theorem paid (i : Inv P) (v : Row314CriticalTransfer.Valid b)
    (g : ¬plan b s) (h : Below plan P b s) : Arrow P b s :=
  Row314RelayArrows.paid cover i v g h

theorem budget (i : Inv P) (a : Pick u s) :
    Below plan P (price u) s ↔ Earlier Pick P u :=
  Row314RelayPins.budget enough i a

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining Pick ReachesOne :=
  Row314RelayPins.open_steps_iff enough

#print axioms height
#print axioms separate
#print axioms same
#print axioms canon
#print axioms seed
#print axioms grant
#print axioms drop
#print axioms rise
#print axioms enough
#print axioms cover
#print axioms only
#print axioms paid
#print axioms budget
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayFew
