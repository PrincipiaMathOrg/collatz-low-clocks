import Collatz.Community.Ledger.OriginalOddTowerObservation
import Collatz.Community.Ledger.OriginalGateSubstitution

/-! # Which earlier original gate can supply a short upper contact?

On the delayed inputs a bounded-delay first leg from the upper side of
an arbitrary finite gate certificate must use a strictly smaller sparse
parent. Its contacted endpoint must also exceed the fee cutoff. The
continuation from the other endpoint can still use all earlier gates.
-/
namespace CollatzConjecture.OriginalOddTowerSparseGateEntry

open Function
open OriginalFiniteGateReduction (Earlier Linked original tip)
open OriginalSinglePairReduction (upper Q Invariant)
open OriginalTwoDonorInterval (Affordable)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false

def Entry (B x : ℕ) : Prop := ∃ j s, 4*s≤3*(B.log2+1) ∧
  126*j≤126*s+(B.log2+1) ∧ T^[j] x=T^[s] (upper B)

def Delayed (F B : ℕ) : Prop := ∀ {s y j : ℕ}, 4*s≤3*(B.log2+1) → 0<y → F*y≤B →
  T^[j] y=T^[s] (upper B) → B.log2+1+126*s<126*shortcutOddCount j y

private theorem cost {B F x : ℕ} (delayed : Delayed F B) (xp : 0<x) (ent : Entry B x) : B<F*x := by
  obtain ⟨j,s,scope,lag,hit⟩:=ent
  by_contra! cheap
  have high:=delayed scope xp cheap hit
  have count:=shortcutOddCount_le j x
  omega

private theorem tips (a : Bool) {C : ℕ} (pos : 0<C) : 0<tip original a C ∧ tip original a C≤9*C := by
  cases a <;> simp only [tip,original,upper,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- The original rank of a nonsparse earlier gate pays for either tip.
This forces any shorter entry to come from a sparse gate. -/
theorem sparse_gate {B C F : ℕ} (sparse : S B) (fee : F≤196609) (delayed : Delayed F B)
    (allowed : Earlier V B C) {a : Bool} (ent : Entry B (tip original a C)) :
    S C ∧ C<B ∧ B<F*tip original a C := by
  have bounds:=tips a allowed.1
  have cash:=cost delayed bounds.1 ent
  have priced : V C<B := (TriplingOneFamilySparseRequests.rank_at_sparse sparse) ▸ allowed.2.2
  have child : S C := by
    by_contra nonsparse
    have rc : V C=9*196609*C := by unfold V TriplingOneFamilySparseRequests.rank;exact ite_eq_right nonsparse
    rw [rc] at priced
    have span:=Nat.mul_le_mul fee bounds.2
    rw [show 196609*(9*C)=9*196609*C by ring] at span
    omega
  exact ⟨child,(TriplingOneFamilySparseRequests.rank_at_sparse child) ▸ priced,cash⟩

def LocalCertificate (B : ℕ) := Entry B B ∨ ∃ C a, Earlier V B C ∧
  Entry B (tip original a C) ∧ Linked original (Earlier V B) (tip original (!a) C) B

/-- This equivalence works for any number of subsequent gate crossings.
The first crossing is restricted in scale and strictly descends in B. -/
theorem certificate_iff {B F : ℕ} (physical : OriginalSharedTowerInputs.Physical B)
    (fee : F≤196609) (delayed : Delayed F B) : LocalCertificate B ↔
    ∃ C a, 0<C ∧ C%9=1 ∧ C<B ∧ S C ∧ B<F*tip original a C ∧ Entry B (tip original a C) ∧
      Linked original (Earlier V B) (tip original (!a) C) B := by
  constructor
  · rintro (⟨j,s,scope,lag,hit⟩|⟨C,a,allowed,ent,tail⟩)
    · exact ((physical.separated (i:=j) (j:=s) (by omega) (by omega)).ne hit).elim
    · obtain ⟨sp,sm,cash⟩:=sparse_gate physical.sparse fee delayed allowed ent
      exact ⟨C,a,allowed.1,allowed.2.1,sm,sp,cash,ent,tail⟩
  · rintro ⟨C,a,pos,phase,sm,sp,_,ent,tail⟩
    have cp : V C=C := TriplingOneFamilySparseRequests.rank_at_sparse sp
    have bp : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse physical.sparse
    exact .inr ⟨C,a,⟨pos,phase,by rwa [cp,bp]⟩,ent,tail⟩

/-- One such smaller sparse callback settles the gate if its opposite
tip already has an affordable representative. -/
theorem one_crossing {B C : ℕ} (sparse : S B) (allowed : Earlier V B C) {a : Bool}
    (ent : Entry B (tip original a C)) (other : Affordable B (tip original (!a) C))
    (lower : Affordable B B) {I : ℕ→Prop} (inv : Invariant I)
    (below : TriplingAgreementBelowWith V I B) : Q I B := by
  obtain ⟨j,s,_,_,hit⟩:=ent
  have arrive:=of_meet inv (show OriginalParentReturnWords.Meet (tip original a C) (upper B) from ⟨j,s,hit⟩)
  have cross:=below C allowed.1 allowed.2.1 allowed.2.2
  have pay:=other.label sparse inv below
  have home:=lower.label sparse inv below
  change I B ↔ I (upper B)
  cases a with
  | false => exact home.trans (pay.symm.trans (cross.symm.trans arrive))
  | true => exact home.trans (pay.symm.trans (cross.trans arrive))

#print axioms sparse_gate
#print axioms certificate_iff
#print axioms one_crossing
end CollatzConjecture.OriginalOddTowerSparseGateEntry
