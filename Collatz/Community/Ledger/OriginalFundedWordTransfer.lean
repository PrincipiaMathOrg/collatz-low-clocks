import Collatz.Community.Ledger.OriginalBoundedInverseWords
import Collatz.Community.Ledger.OriginalTwoDonorInterval

/-! # Transferring finite ordinary certificates on both original arms

A positive route into a ternary center lifts to every positive target in
its residue class. The source keeps its residue modulo nine. If the two
word slopes pay the interval price, every genuine sparse parent in that
class reduces to the earlier original comparisons.
-/
namespace CollatzConjecture.OriginalFundedWordTransfer

open Function
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper Invariant Q)
open OriginalTwoDonorInterval (Affordable)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open TriplingPhysicalBitHorizonWords (Route odds offset itinerary route_iff)
open TriplingInverseWordFirstAddress (Address address_iff_source positive_source)
open OneFamilyChainEndToEnd (V)
open private upper_phase from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private slope_price from Collatz.Community.Ledger.OriginalBoundedInverseWords

/-- Transport a positive ordinary word, preserving its source modulo nine. -/
theorem push {b Y v : ℕ} {w : List Bool} (bp : 0<b) (yp : 0<Y) (vp : 0<v)
    (path : Route w v b) (near : Y ≡ b [MOD 3^(odds w+2)]) :
    ∃ c>0, Route w c Y ∧ c ≡ v [MOD 9] := by
  have small := near.of_dvd (pow_dvd_pow 3 (by omega : odds w≤odds w+2))
  have address : Address w Y := (small.mul_left (2^w.length)).trans
    ((address_iff_source w bp).mpr ⟨v,vp,path⟩)
  obtain ⟨c,cp,target⟩ := positive_source w yp address
  have eqn := near.mul_left (2^w.length)
  rw [(route_iff w c Y).mp target,(route_iff w v b).mp path,
    show 3^(odds w+2)=3^(odds w)*9 by rw [pow_add];norm_num] at eqn
  exact ⟨c,cp,target,Nat.ModEq.mul_left_cancel' (by positivity : 3^(odds w)≠0)
    (Nat.ModEq.add_right_cancel' (offset w) eqn)⟩

/-- A single pair of positive center words is a certificate for the full
original induction step on its entire ternary neighborhood. -/
theorem pair {d k w B C Z r b Y a e : ℕ} {l u : List Bool}
    (start : ExactChain d k w B C Z) (terminal : TerminalRun r Z Y)
    (bp : 0<b) (wide : b≤Y) (ap : 0<a) (ep : 0<e)
    (lo : Route l a b) (hi : Route u e (upper b))
    (left : 196609*2^l.length≤3^odds l) (right : (9*196609)*2^u.length≤3^odds u)
    (near : Y ≡ b [MOD 3^(max (odds l) (odds u)+2)]) :
    (∃ c e' : ℕ, 0<e' ∧ 0<c ∧ Route l c Y ∧ Route u e' (upper Y) ∧
      c ≡ a [MOD 9] ∧ e' ≡ e [MOD 9] ∧ 196609*c≤Y ∧ 196609*e'≤Y) ∧
    Affordable B B ∧ Affordable B (upper B) ∧
    ∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith V P B → Q P B := by
  have yp := bp.trans_le wide
  have high : 0<upper b := by unfold upper;omega
  have scope : 0<upper Y := by unfold upper;omega
  have nearL := near.of_dvd (pow_dvd_pow 3
    (Nat.add_le_add_right (le_max_left (odds l) (odds u)) 2))
  have nearU := (upper_phase bp wide near).of_dvd (pow_dvd_pow 3
    (Nat.add_le_add_right (le_max_right (odds l) (odds u)) 2))
  obtain ⟨c,cp,lc,lphase⟩ := push bp yp ap lo nearL
  obtain ⟨f,fp,uf,fphase⟩ := push high scope ep hi nearU
  have lcPay : 196609*c≤Y := by simpa using slope_price (F:=1) lc (by simpa using left)
  have ufPay : (9*196609)*f≤upper Y := by simpa using slope_price (F:=1) uf (by simpa using right)
  have pay : 196609*f≤Y := by unfold upper at ufPay;omega
  have yb := (terminal.run.le.trans start.run.le).trans_lt start.first.same_pair.smaller
  have smallL : Affordable B Y := ⟨c,cp,lcPay.trans yb.le,l.length,0,(itinerary lc).1⟩
  have smallU : Affordable B (upper Y) := ⟨f,fp,pay.trans yb.le,u.length,0,(itinerary uf).1⟩
  obtain ⟨low,upperA⟩ := OriginalTwoDonorInterval.transport_pair (terminal.original start).1 smallL smallU
  exact ⟨⟨c,f,fp,cp,lc,uf,lphase,fphase,lcPay,pay⟩,low,upperA,fun _ inv below =>
    (low.label start.first.parent_sparse inv below).trans (upperA.label start.first.parent_sparse inv below).symm⟩

#print axioms push
#print axioms pair
end CollatzConjecture.OriginalFundedWordTransfer
