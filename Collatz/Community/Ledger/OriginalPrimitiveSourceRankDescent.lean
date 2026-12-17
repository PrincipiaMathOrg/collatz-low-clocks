import Collatz.Community.Ledger.OriginalPrimitiveTwoAddresses
import Collatz.Community.Ledger.OriginalPrimitiveTerminalCenter
import Collatz.Community.Ledger.OriginalPrimitiveRankOwnership
import Collatz.Community.Ledger.TauRankReduction

/-! # A single smaller ordinary source at each of three successive residual pairs

The first two sources admit the next row-zero source as a partner. A twenty-four
step word gives a different smaller positive partner at the last source.
The complete paper table gives the required least-source prices at all three.
-/
namespace CollatzConjecture.OriginalPrimitiveSourceRankDescent

open Function OriginalPrimitiveTwoContacts
open OriginalPrimitiveTwoAddresses (AtCenter child_phase)
open OriginalPrimitiveRankOwnership (Class tau_eq)
open OriginalPrimitiveTerminalPartner (center terminal)
open OriginalRowZeroInheritedCallback (rowSource source_upper)
open TriplingOneFamilySparseRequests (SourceRule RayBounds)
open TriplingMersenneSupport (S paperRequests)
open OriginalSinglePairReduction (Invariant Q)
open WidePaidDiophantine (CZRational23)
local notation "T" => shortcutStep
set_option Elab.async false

noncomputable abbrev price := TauRankReduction.Vtau Nat.size paperRequests

structure Receipt (P : ℕ) : Prop where
  sparse : S P
  owner : LeastLiveSourceRank.tau Nat.size paperRequests P=rowSource P
  partner : ∃ y i j : ℕ, 0<y ∧ y<rowSource P ∧ T^[i] (rowSource P)=T^[j] y

/-- The paper source rule and bounds are exactly the hypotheses of the
published least-live-source reduction. -/
theorem Receipt.step {P K : ℕ} (h : Receipt P) (raw : SourceRule paperRequests)
    (bounds : RayBounds paperRequests K) (pos : 0<P) {A : ℕ→Prop} (inv : Invariant A)
    (below : TriplingAgreementBelowWith price A P) : Q A P := by
  obtain ⟨y,i,j,yp,small,hit⟩:=h.partner
  exact TauRankReduction.step_tau_meeting raw bounds inv pos h.sparse yp small h.owner.ge below hit

theorem Receipt.exact_rank {P : ℕ} (h : Receipt P) : price P=rowSource P :=
  (TauRankReduction.vtau_sparse h.sparse).trans h.owner

private theorem from_edge {P X i : ℕ} (edge : Edge P X i) (phase : Class P) : Receipt P := by
  have low:=edge.large
  have strict:=edge.smaller
  refine ⟨edge.parent_sparse,tau_eq phase edge.parent_sparse,rowSource X,2,13,?_,?_,?_⟩
  · unfold rowSource;omega
  · unfold rowSource;omega
  · rw [show 13=11+2 by decide,iterate_add_apply,source_upper,source_upper,edge.upper_return]

/-- These are fixed source clocks on every point of the selected refinement. -/
theorem receipts {v} (h : AtCenter v center 26) : Receipt (B v) ∧ Receipt (C v) ∧ Receipt (D v) := by
  have outer : B v ≡ OriginalPrimitiveTwoCenter.center [MOD 3^21] :=
    (h.address.of_dvd (pow_dvd_pow 3 (by decide : 21≤26))).trans (by decide +kernel)
  have middle : C v ≡ 78432315418 [MOD 3^19] := child_phase h.first.balance (by decide +kernel) h.address
  have inside : D v ≡ terminal [MOD 3^12] := child_phase h.second.balance (by decide +kernel) middle
  have ab:=OriginalPrimitiveTwoAddresses.fixed v
  have dc:=OriginalPrimitiveTwoAddresses.inner outer
  obtain ⟨y,pos,sm,_,hit⟩:=OriginalPrimitiveTerminalPartner.at_D inside
  exact ⟨from_edge h.first (Or.inl ab.1),from_edge h.second (Or.inr (Or.inl ab.2)),
    ⟨h.second.child_sparse,tau_eq (Or.inr (Or.inr dc)) h.second.child_sparse,y,5,24,pos,sm,hit.symm⟩⟩

theorem cofinal (cz : CZRational23) (L : ℕ) : ∃ v, L<D v ∧ AtCenter v center 26 ∧
    Receipt (B v) ∧ Receipt (C v) ∧ Receipt (D v) := by
  obtain ⟨v,big,h⟩:=OriginalPrimitiveTwoAddresses.cofinal_at (a:=center) (k₀:=12759)
    (by decide +kernel) (by decide +kernel) OriginalPrimitiveTerminalCenter.transient
    OriginalPrimitiveTerminalCenter.seed_free cz L 26
  exact ⟨v,big,h,receipts h⟩

#print axioms Receipt.step
#print axioms receipts
#print axioms cofinal
end CollatzConjecture.OriginalPrimitiveSourceRankDescent
