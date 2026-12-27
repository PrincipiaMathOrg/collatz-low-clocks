import Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # Discharging the original induction step from two affordable components

The paper's initial interval gives every positive value x with
196609*x ≤ B the same invariant label as 1. Each arm may reach this
interval at independent forward clocks, or may have an affordable
ordinary ancestor. No comparison of the two ancestors is required.
-/
namespace CollatzConjecture.OriginalTwoDonorInterval

open Function
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (Invariant Q upper Coupled)
open OriginalPositiveCenterTwoDonors (Donors)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallIterationTariff (tariff)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private refl sym trans of_meet component from Collatz.Community.Ledger.OriginalSinglePairReduction
open private clock from Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
local notation "T" => shortcutStep

def Affordable (B x : ℕ) : Prop := ∃ a>0, 196609*a≤B ∧ Meet a x

theorem Affordable.transport {B x y : ℕ} (a : Affordable B x) (xy : Meet x y) :
    Affordable B y := by
  obtain ⟨n,pos,cash,h⟩ := a
  exact ⟨n,pos,cash,trans h xy⟩

theorem Affordable.label {B x : ℕ} (h : Affordable B x) (sB : S B)
    {P : ℕ → Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) :
    P x ↔ P 1 := by
  obtain ⟨a,pos,cash,h⟩ := h
  exact (of_meet inv h).symm.trans (OneFamilyStepBridge.labels_of_sparse_below inv sB below pos cash)

theorem transport_pair {B X Y : ℕ} (link : Coupled X Y)
    (left : Affordable B Y) (right : Affordable B (upper Y)) :
    Affordable B X ∧ Affordable B (upper X) := by
  rcases link with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨left.transport (sym a),right.transport (sym b)⟩
  · exact ⟨right.transport (sym a),left.transport (sym b)⟩

/-- Two scalar inverses on the same terminal fund both original orbit
components against the literal sparse parent. -/
theorem original_affordable {d k₀ w B C₀ Z r k m l n Y A D C E : ℕ}
    (start : ExactChain d k₀ w B C₀ Z) (terminal : TerminalRun r Z Y)
    (h : Donors k m l n Y A D C E) : Affordable B B ∧ Affordable B (upper B) := by
  have yb := (terminal.run.le.trans start.run.le).trans_lt start.first.same_pair.smaller
  have pay {a : ℕ} (cost : tariff*a<Y) : 196609*a≤B :=
    ((Nat.mul_le_mul_right a (by decide : 196609≤tariff)).trans cost.le).trans yb.le
  apply transport_pair (terminal.original start).1
  · exact ⟨A,by have := h.lower.admitted;omega,pay h.lower.lower_price,
      ⟨3*k+m,0,clock h.lower⟩⟩
  · exact ⟨C,by have := h.upper_donor.admitted;omega,pay h.upper_price,
      ⟨3*l+n,0,clock h.upper_donor⟩⟩

/-- The full paper induction step on every such genuine sparse parent. -/
theorem callback {d k₀ w B C₀ Z r k m l n Y A D C E : ℕ}
    (start : ExactChain d k₀ w B C₀ Z) (terminal : TerminalRun r Z Y)
    (h : Donors k m l n Y A D C E) {P : ℕ → Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P B) :
    (P B ↔ P 1) ∧ (P (upper B) ↔ P 1) ∧ Q P B := by
  obtain ⟨l,r⟩ := original_affordable start terminal h
  have low := l.label start.first.parent_sparse inv below
  have high := r.label start.first.parent_sparse inv below
  exact ⟨low,high,low.trans high.symm⟩

/-- Ordinary meetings at the strictly cheaper admitted gates force an
ordinary meeting at B. Both components in fact meet the orbit of 1. -/
theorem ordinary {B : ℕ} (sB : S B) (left : Affordable B B) (right : Affordable B (upper B))
    (earlier : ∀ a, 0<a → a%9=1 → V a<V B → Meet a (upper a)) :
    Meet 1 B ∧ Meet 1 (upper B) ∧ Meet B (upper B) := by
  have below : TriplingAgreementBelowWith V (Meet 1) B :=
    fun a pos phase price => of_meet (component 1) (earlier a pos phase price)
  have lo := (left.label sB (component 1) below).mpr (refl 1)
  have hi := (right.label sB (component 1) below).mpr (refl 1)
  exact ⟨lo,hi,trans (sym lo) hi⟩

#print axioms original_affordable
#print axioms callback
#print axioms ordinary
end CollatzConjecture.OriginalTwoDonorInterval
