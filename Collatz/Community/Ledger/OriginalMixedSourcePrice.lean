import Collatz.Community.Ledger.OriginalPrimitiveFourResidual
import Collatz.Community.Ledger.OriginalPrimitiveRankOwnership
import Collatz.Community.Ledger.TauRankReduction
import Collatz.Community.Ledger.OriginalGateSubstitution

/-!
# The three physical reductions at either induction rank

The first three labels have least live source `4*P-1`. Row zero itself
supplies an upper bound for the fourth price. These facts make each
ordinary two-arm comparison strictly descending at both the original
paper rank and the least-live-source rank. The last theorem substitutes
the earlier comparisons in finite proofs at each chosen rank.
-/
namespace CollatzConjecture.OriginalMixedSourcePrice

open TriplingOneFamilySparseRequests (source parent drops rank_at_sparse)
open TriplingMersenneSupport (S paperRequests)
open LeastLiveSourceRank (LiveFor tau)
open OriginalPrimitiveRankOwnership (Class zeroRay tau_eq)
open OriginalPrimitiveTwoContacts (B C D)
open OriginalPrimitiveFourResidual (Four)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalSinglePairReduction (Coupled Invariant Q upper)
open OneFamilyChainEndToEnd (V)
open OriginalFiniteGateReduction (original Earlier Linked)
open OriginalGateSubstitution (Admitted Before)
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
open private child_phase from Collatz.Community.Ledger.OriginalPrimitiveThirdContact

noncomputable abbrev sourcePrice := TauRankReduction.Vtau Nat.size paperRequests

/-- The literal row-zero request, at every physical label on the ray and any fuel. -/
theorem row_zero_live {fuel : ℕ → ℕ} {P : ℕ} (lo : 154≤P) (phase : P%144=10)
    (live : drops (rowSource P) (fuel (rowSource P)) (rowSource P)=false) :
    LiveFor fuel paperRequests P (rowSource P) := by
  let t := (P-154)/144
  have par : parent zeroRay t=P := by change 154+144*((P-154)/144)=P; omega
  have src : source zeroRay t=rowSource P := by
    change 154+144*t=P at par
    change 615+576*t=4*P-1
    omega
  have mem := List.mem_of_getElem? (show paperRequests[0]?=some zeroRay from rfl)
  exact ⟨zeroRay,mem,t,src,par,src.symm ▸ live⟩

theorem tau_le_row_zero {fuel : ℕ → ℕ} {P : ℕ} (lo : 154≤P) (phase : P%144=10)
    (live : drops (rowSource P) (fuel (rowSource P)) (rowSource P)=false) :
    tau fuel paperRequests P ≤ rowSource P :=
  Nat.sInf_le (s:={x | LiveFor fuel paperRequests P x}) (row_zero_live lo phase live)

theorem price_le_row_zero {P : ℕ} (lo : 154≤P) (phase : P%144=10) (live : RowLive P) :
    sourcePrice P ≤ rowSource P := by
  rw [sourcePrice, TauRankReduction.vtau_sparse (membership lo phase live)]
  exact tau_le_row_zero lo phase live

/-- Ownership is only required at the parent of the step. -/
theorem source_drop {P X : ℕ} (owned : sourcePrice P=rowSource P) (smaller : X<P)
    (lo : 154≤X) (phase : X%144=10) (live : RowLive X) : sourcePrice X<sourcePrice P := by
  rw [owned]
  exact (price_le_row_zero lo phase live).trans_lt (by unfold rowSource;omega)

/-- Admission of the fourth label supplies the five ternary digits needed
for the third ownership class. -/
theorem outer_phase {v E : ℕ} (edge : OriginalPrimitiveThirdContact.Edge v E) :
    B v ≡ OriginalPrimitiveTwoCenter.center [MOD 3^21] := by
  have index := (OriginalPrimitiveThirdContact.admitted_iff edge.balance).mp edge.admitted
  have low : v ≡ 308571 [MOD 243] := index.of_dvd (by decide)
  have lift : 3^16*v ≡ 3^16*308571 [MOD 3^21] := low.mul_left' (3^16)
  have outer : B v ≡ B 308571 [MOD 3^21] := by
    simpa only [B,Nat.mul_assoc] using
      (lift.mul_left (2^45)).add_left OriginalPrimitiveTwoContacts.b₀
  exact outer.trans (by decide +kernel)

theorem ownership {v E : ℕ} (edge : OriginalPrimitiveThirdContact.Edge v E) :
    Class (B v) ∧ Class (C v) ∧ Class (D v) := by
  obtain ⟨b,c⟩ := OriginalPrimitiveTwoAddresses.fixed v
  exact ⟨Or.inl b,Or.inr (Or.inl c),Or.inr (Or.inr (OriginalPrimitiveTwoAddresses.inner (outer_phase edge)))⟩

theorem prices {v E : ℕ} (top : RowLive (B v)) (edge : OriginalPrimitiveThirdContact.Edge v E) :
    sourcePrice (B v)=rowSource (B v) ∧ sourcePrice (C v)=rowSource (C v) ∧
    sourcePrice (D v)=rowSource (D v) ∧ sourcePrice E≤rowSource E := by
  obtain ⟨first,_⟩ := OriginalPrimitiveTwoContacts.edges v top
  obtain ⟨b,c,d⟩ := ownership edge
  have owner {x : ℕ} (phase : Class x) (s : S x) : sourcePrice x=rowSource x :=
    (TauRankReduction.vtau_sparse s).trans (tau_eq phase s)
  exact ⟨owner b first.parent_sparse,owner c first.child_sparse,owner d edge.parent_sparse,
    price_le_row_zero (OriginalPrimitiveThirdContact.smaller edge.balance).1
      (child_phase edge.balance edge.admitted) edge.child_live⟩

/-- The very same ordinary comparison and child are available at either price. -/
structure Reduction (P X : ℕ) : Prop where
  coupled : Coupled P X
  admitted : Admitted X
  physical : V X<V P
  source : sourcePrice X<sourcePrice P

theorem Reduction.callback {P X : ℕ} (h : Reduction P X) {R : ℕ → ℕ}
    (choice : R=V ∨ R=sourcePrice) {A : ℕ→Prop} (inv : Invariant A)
    (below : TriplingAgreementBelowWith R A P) : Q A P := by
  have cheaper : R X<R P := choice.elim (fun e => e ▸ h.physical) (fun e => e ▸ h.source)
  exact (h.coupled.agreement inv).mpr (below X h.admitted.1 h.admitted.2 cheaper)

theorem Reduction.trans {P X Y : ℕ} (h : Reduction P X) (k : Reduction X Y) : Reduction P Y :=
  ⟨h.coupled.trans k.coupled,k.admitted,k.physical.trans h.physical,k.source.trans h.source⟩

theorem reductions {v E : ℕ} (top : RowLive (B v)) (edge : OriginalPrimitiveThirdContact.Edge v E) :
    Reduction (B v) (C v) ∧ Reduction (C v) (D v) ∧ Reduction (D v) E := by
  obtain ⟨first,second⟩ := OriginalPrimitiveTwoContacts.edges v top
  obtain ⟨b,c,d,e⟩ := prices top edge
  have ab := first.smaller
  have bc := second.smaller
  have cd := edge.smaller
  have cLo := first.large
  have dLo := second.large
  have eLo := (OriginalPrimitiveThirdContact.smaller edge.balance).1
  have cPhase := first.child_profile
  have dPhase := second.child_profile
  unfold rowSource at b c d e
  exact ⟨⟨first.coupled,⟨by omega,by omega⟩,first.rank,by omega⟩,
    ⟨second.coupled,⟨by omega,by omega⟩,second.rank,by omega⟩,
    ⟨edge.coupled,⟨by omega,edge.admitted⟩,edge.rank,by omega⟩⟩

theorem four {v E : ℕ} (h : Four v E) :
    Reduction (B v) (C v) ∧ Reduction (C v) (D v) ∧ Reduction (D v) E :=
  reductions h.first.parent_live h.third

def FourParent (P : ℕ) : Prop := ∃ v E, Four v E ∧ (P=B v ∨ P=C v ∨ P=D v)

/-- Any finite ordinary-and-gate proof may eliminate every nonterminal
position of these chains, with admission and all prices evaluated at the
chosen rank throughout. -/
theorem substitute {R : ℕ→ℕ} (choice : R=V ∨ R=sourcePrice) (k x y : ℕ) :
    Linked original (Before Admitted R k) x y ↔
      Linked original (fun c=>Before Admitted R k c ∧ ¬FourParent c) x y := by
  apply OriginalGateSubstitution.substitute
  intro p _ hp
  have equal : Earlier R p=Before Admitted R (R p) := by
    funext q
    apply propext
    unfold Earlier Before Admitted
    tauto
  change Linked original (Before Admitted R (R p)) p (upper p)
  rw [←equal,←OriginalFiniteGateReduction.ranked_iff]
  intro A inv below
  obtain ⟨v,E,h,site⟩ := hp
  obtain ⟨a,b,c⟩ := four h
  rcases site with rfl|rfl|rfl
  · exact a.callback choice inv below
  · exact b.callback choice inv below
  · exact c.callback choice inv below

#print axioms tau_le_row_zero
#print axioms source_drop
#print axioms outer_phase
#print axioms prices
#print axioms four
#print axioms substitute
end CollatzConjecture.OriginalMixedSourcePrice
