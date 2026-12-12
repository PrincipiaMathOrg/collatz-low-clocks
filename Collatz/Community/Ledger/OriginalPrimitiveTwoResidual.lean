import Collatz.Community.Ledger.OriginalCenteredReturnFamily
import Collatz.Community.Ledger.OriginalJointReturnResidual
import Collatz.Community.Ledger.OriginalPrimitiveTwoBlock

/-! # Two successive direct reductions with all three original labels in the fourth residual

The three lower trajectories reach one value at clocks 45, 56 and 67.
The upper trajectories return in the opposite direction at clocks 11
and 22. The common lower value fits in the smallest original wallet.
-/
namespace CollatzConjecture.OriginalPrimitiveTwoResidual

open Function Filter
open OriginalPrimitiveTwoContacts (B C D Edge common)
open OriginalPrimitiveTwoCenter (center)
open OriginalCenteredReturnFamily (Block members)
open OriginalTwelveJointResidual (NoUpper)
open OriginalSinglePairReduction (upper Q Invariant Coupled)
open OriginalParentReturnWords (Meet)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
open WidePaidEnumeration (count)
local notation "T" => shortcutStep
set_option Elab.async false

def Physical (P : ℕ) : Prop := ∃ v, P=B v ∧ Edge (B v) (C v) 45 ∧ Edge (C v) (D v) 56

def Joint (P : ℕ) : Prop := ∃ v, P=B v ∧ Edge (B v) (C v) 45 ∧ Edge (C v) (D v) 56 ∧
    Residual4 (B v) ∧ Residual4 (C v) ∧ Residual4 (D v)

private theorem blocks : ∀ᶠ m in atTop, Block center Physical m := by
  filter_upwards [eventually_ge_atTop (10:ℕ)] with m hm
  exact OriginalPrimitiveTwoBlock.block hm

private theorem outer {v} (first : Edge (B v) (C v) 45) (second : Edge (C v) (D v) 56) :
    T^[22] (upper (D v))=upper (B v) := by
  rw [show 22=11+11 by decide,iterate_add_apply,second.upper_return,first.upper_return]

private theorem rule : ∀ᶠ m in atTop, ∀ P : ℕ,
    P.log2+1 ≤ 1251*m → Physical P → NoUpper P (2000*m) → Joint P := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
  rintro P cap ⟨v,rfl,first,second⟩ no
  apply Exists.intro v
  refine ⟨rfl,first,second,?_,?_,?_⟩
  · exact OriginalJointReturnResidual.scaled (first.large.trans first.smaller.le) le_rfl
      first.parent_profile first.parent_live cap (D:=0) (by omega) rfl no
  · exact OriginalJointReturnResidual.scaled first.large first.smaller.le first.child_profile
      first.child_live cap (by omega) first.upper_return no
  · exact OriginalJointReturnResidual.scaled second.large (second.smaller.trans first.smaller).le
      second.child_profile second.child_live cap (by omega) (outer first second) no

theorem share (cz : CZRational23) :
    Tendsto (fun m=>((members center Physical Joint m).card:ℝ)/count m) atTop (nhds 1) :=
  OriginalCenteredReturnFamily.share cz (by decide +kernel) OriginalPrimitiveTwoCenter.transient
    OriginalPrimitiveTwoCenter.seed_free blocks rule

/-- Both reductions can be used as one callback at the strictly smaller
terminal rank, with the same truth value for every invariant predicate. -/
theorem terminal_callback {v} (first : Edge (B v) (C v) 45) (second : Edge (C v) (D v) 56)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P (B v)) : Q P (B v) := by
  have coupled : Coupled (B v) (D v) := first.coupled.trans second.coupled
  have low:=second.large
  have phase:=second.child_profile
  exact (coupled.agreement inv).mpr (below (D v) (by omega) (by omega) (second.rank.trans first.rank))

private theorem twice {B C : ℕ} (balance : 2187*C+482=2048*B) (large : 154 ≤ C) : B ≤ 2*C := by
  have slack:=Nat.mul_le_mul_left 1909 large
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2048)
  rw [←balance]
  clear balance
  omega

private theorem bound_terminal {B C D L : ℕ} (big : 4*L<B) (first : B ≤ 2*C) (second : C ≤ 2*D) : L<D := by omega

set_option maxHeartbeats 1200000 in
theorem cofinal (cz : CZRational23) (L : ℕ) : ∃ v,
    L < D v ∧ D v < C v ∧ C v < B v ∧ S (B v) ∧ S (C v) ∧ S (D v) ∧
    Residual4 (B v) ∧ Residual4 (C v) ∧ Residual4 (D v) ∧ V (D v) < V (C v) ∧ V (C v) < V (B v) ∧
    T^[45] (B v)=common v ∧ T^[56] (C v)=common v ∧ T^[67] (D v)=common v ∧
    0<common v ∧ 196609*common v < D v ∧ T^[11] (upper (D v))=upper (C v) ∧
    T^[11] (upper (C v))=upper (B v) ∧ T^[22] (upper (D v))=upper (B v) ∧
    (Meet (B v) (upper (B v)) ↔ Meet (D v) (upper (D v))) := by
  have outside : ∃ P>4*L, Joint P := OriginalCenteredReturnFamily.cofinal cz
    (a:=center) (W:=Physical) (G:=Joint) (by decide +kernel) OriginalPrimitiveTwoCenter.transient
    OriginalPrimitiveTwoCenter.seed_free blocks rule (4*L)
  obtain ⟨P,big,v,eqn,first,second,rb,rc,rd⟩:=outside
  rw [eqn] at big
  have left:=first.balance
  have right:=second.balance
  change 2187*C v+482=2048*B v at left
  change 2187*D v+482=2048*C v at right
  have large:=second.large
  obtain ⟨x,y,z⟩:=OriginalPrimitiveTwoContacts.clocks v
  obtain ⟨pos,cost⟩:=OriginalPrimitiveTwoContacts.smallest_wallet v
  exact ⟨v,bound_terminal big (twice left first.large) (twice right large),second.smaller,first.smaller,first.parent_sparse,first.child_sparse,second.child_sparse,
    rb,rc,rd,second.rank,first.rank,x,y,z,pos,cost,second.upper_return,first.upper_return,
    outer first second,(first.coupled.trans second.coupled).meeting⟩

#print axioms share
#print axioms terminal_callback
#print axioms cofinal
end CollatzConjecture.OriginalPrimitiveTwoResidual
