import Collatz.Community.Ledger.OriginalGate54Contacts
import Collatz.Community.Ledger.FundedPopulationCompanionDonor
namespace CollatzConjecture.OriginalGate54Payment
open Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open AllDyadicPhysicalGates (gate)
open private cheap_actual224 from Collatz.Community.Ledger.ThreeExtendedSkipRank
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem donor_price (z : ℕ) : W (OriginalGate54Contacts.donor z)=81000*OriginalGate54Contacts.donor z := by
  obtain ⟨k,shape⟩:=OriginalGate54Contacts.row z
  have eq : OriginalGate54Contacts.donor z=244+288*(2*k) := by rw [shape];ring
  have low : ¬2^39∣56+72*(2*k) := by rintro ⟨t,ht⟩;omega
  rw [eq,show W (244+288*(2*k))=ThreeLow224RankWindow.W 1 (244+288*(2*k)) from rfl,
    scaled224 1 _ low,cheap_actual224 _ (by omega) (by omega)]
  ring

theorem exact_donor {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {B z : ℕ}
    (cost : 81000*OriginalGate54Contacts.donor z<W B)
    (below : TriplingAgreementBelowWith W P B) : Q P (OriginalGate54Contacts.w z) := by
  have fee : W (OriginalGate54Contacts.donor z)<W B := by rwa [donor_price]
  obtain ⟨k,eq⟩:=OriginalGate54Contacts.row z
  have h : Q P (OriginalGate54Contacts.donor z) := below _ (by rw [eq];omega) (by rw [eq];omega) fee
  exact (OriginalGate54Contacts.comparison inv z).2 h

def Buy (B w : ℕ) : Prop :=
  let q:=((w+1430)/243).log2
  w=gate q ∧ 24≤q ∧ 81000*(54*2^q-332)<W B
instance (B w : ℕ) : Decidable (Buy B w) := by unfold Buy;infer_instance

theorem power_donor {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {B p : ℕ}
    (large : 24≤p) (cash : 81000*(54*2^p-332)<W B)
    (below : TriplingAgreementBelowWith W P B) : Q P (gate p) := by
  obtain ⟨z,rep⟩:=OriginalGate54Contacts.phase large
  have ident : gate p=OriginalGate54Contacts.w z := by
    unfold gate OriginalGate54Contacts.w;rw [rep]
  have pay : 81000*OriginalGate54Contacts.donor z<W B := by
    unfold OriginalGate54Contacts.donor;rw [rep];exact cash
  exact ident.symm ▸ exact_donor inv pay below

theorem funded {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {B w : ℕ}
    (below : TriplingAgreementBelowWith W P B) (hit : Buy B w) : Q P w := by
  let p:=((w+1430)/243).log2
  change w=gate p ∧ 24≤p ∧ 81000*(54*2^p-332)<W B at hit
  obtain ⟨eq,large,cash⟩:=hit
  have h : Q P (gate p) := power_donor (B:=B) (p:=p) inv large cash below
  exact (congrArg (Q P) eq).mpr h

theorem gate_index {p : ℕ} (large : 24≤p) : ((gate p+1430)/243).log2=p := by
  have k:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) large
  have non : 1430≤243*2^p := by omega
  unfold gate
  rw [Nat.sub_add_cancel non,Nat.mul_div_cancel_left _ (by decide : 0<243),Nat.log2_two_pow]

theorem covered {B p : ℕ} (large : 24≤p) (price : W B=81000*B)
    (within : gate p<2*B+1430) : Buy B (gate p) := by
  unfold Buy;rw [gate_index large]
  obtain ⟨z,rep⟩:=OriginalGate54Contacts.phase large
  have sh : OriginalGate54Contacts.w z=gate p := by unfold OriginalGate54Contacts.w gate;rw [rep]
  rw [←sh] at within
  have paid:=OriginalGate54Contacts.price_window within
  unfold OriginalGate54Contacts.donor at paid
  rw [rep] at paid
  exact ⟨rfl,large,by rw [price];exact Nat.mul_lt_mul_of_pos_left paid (by decide)⟩

def frontier (B : ℕ) := (FundedPopulationCompanion.frontier B).filter fun w=>¬Buy B w

theorem refines : IndependentParentFrontier.Refines FundedPopulationCompanion.frontier frontier := by
  apply IndependentParentFrontier.filter_paid _ Buy
  intro P inv B below w hit
  exact funded inv below hit

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
      (∀ B,Bottom B → TriplingAgreementBelowWith W P B → ∀ w∈frontier B,Q P w) := by
  constructor
  · intro all B bot below w mem
    exact (FundedPopulationCompanion.criterion inv).mp all B bot below w (refines.1 B mem)
  · intro all
    apply (FundedPopulationCompanion.criterion inv).mpr
    intro B bot below w mem
    exact refines.2 inv below mem (all B bot below w)
#print axioms donor_price
#print axioms exact_donor
#print axioms covered
#print axioms criterion
end CollatzConjecture.OriginalGate54Payment
