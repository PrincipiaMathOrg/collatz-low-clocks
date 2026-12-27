import Collatz.Community.Ledger.MixedSecondPhysical
import Collatz.Community.Ledger.MixedPhaseSixFinal

namespace CollatzConjecture.MixedSecondOrbitTransfer
open Function TriplingNineStackedThree
open MixedNamedEvenHelper (a B)
open MixedSecondTrajectory (m d)
open EvenCoverActualParent (W)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre

set_option maxRecDepth 26000
set_option maxHeartbeats 2200000

def small (t : ℕ) := 27*2^(m t-6)-5

private theorem splitPower (t k : ℕ) (fit : k ≤ m t) :
    (2:ℕ)^(m t)=2^k*2^(m t-k) := by
  rw [←pow_add,Nat.add_sub_of_le fit]

private theorem parent_shape (t : ℕ) : B t=2*2^(m t)-12 := by
  unfold B
  rw [show a t=m t+1 by unfold a m;omega,pow_succ]
  ring

theorem lower_contact (t : ℕ) :
    shortcutStep^[19] (d t)=shortcutStep^[20] (9*B t-1) := by
  let u := (2:ℕ)^(m t-20)
  have up : 0 < u := Nat.two_pow_pos _
  have fq := splitPower t 20 (by unfold m;omega)
  change 2^(m t)=1048576*u at fq
  have form : 9*B t-1=1048467+2^20*(18*u-1) := by
    rw [parent_shape,fq]
    change 9*(2*(1048576*u)-12)-1=1048467+1048576*(18*u-1)
    omega
  have next : 2^(m t-19)=2*u := by
    dsimp [u]
    rw [show m t-19=1+(m t-20) by unfold m;omega,pow_add]
    rfl
  rw [MixedSecondTrajectory.lower19,form,shortcutIterate_add_pow,next,
    show shortcutStep^[20] 1048467=177130 by decide +kernel,
    show shortcutSlope 20 1048467=177147 by decide +kernel]
  omega

theorem upper_contact (t : ℕ) :
    shortcutStep^[24] (9*d t-1)=shortcutStep^[18] (small t) := by
  let v := (2:ℕ)^(m t-24)
  have vp : 0<v := Nat.two_pow_pos _
  have form : small t=262139+2^18*(27*v-1) := by
    unfold small
    rw [show m t-6=18+(m t-24) by unfold m;omega,pow_add]
    change 27*(262144*v)-5=262139+262144*(27*v-1)
    omega
  rw [MixedSecondTrajectory.upper24,form,shortcutIterate_add_pow,
    show shortcutStep^[18] 262139=531436 by decide +kernel,
    show shortcutSlope 18 262139=531441 by decide +kernel]
  change 14348907*v-5=531436+531441*(27*v-1)
  omega

theorem small_bound (t : ℕ) : 0<small t ∧ 4*small t<B t := by
  have split := splitPower t 6 (by unfold m;omega)
  change 2^(m t)=64*2^(m t-6) at split
  have pos : 0 < (2:ℕ)^(m t-6) := Nat.two_pow_pos _
  rw [parent_shape,split]
  unfold small
  omega

private theorem label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem of_contact {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {i j x y : ℕ} (hit : shortcutStep^[i] x=shortcutStep^[j] y) : P x ↔ P y := by
  have first := label inv i x
  rw [hit] at first
  exact first.trans (label inv j y).symm

/-- The second callback is exactly one positive label comparison between the original
upper arm and a constructive representative below one quarter of the original caller. -/
theorem compare {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (d t) ↔ P (9*d t-1)) ↔ (P (9*B t-1) ↔ P (small t)) := by
  have low := of_contact inv (lower_contact t)
  have high := of_contact inv (upper_contact t)
  exact ⟨fun h => low.symm.trans (h.trans high),fun h => low.trans (h.trans high.symm)⟩

/-- Once the original input is paid, both inputs in the new label comparison
are at most the original physical caller. The one missing mixed label remains explicit. -/
theorem of_parent {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ}
    (paid : P (B t) ↔ P (9*B t-1)) :
    (P (d t) ↔ P (9*d t-1)) ↔ (P (B t) ↔ P (small t)) := by
  rw [compare inv]
  exact ⟨fun h => paid.trans h,fun h => paid.symm.trans h⟩

theorem original_paid_cells {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ}
    (cover : MixedPhaseSixCriterion.Covered (B t))
    (below : TriplingAgreementBelowWith W P (B t)) :
    (P (d t) ↔ P (9*d t-1)) ↔ (P (B t) ↔ P (small t)) := by
  obtain ⟨i,k,e⟩ := cover
  apply of_parent inv
  rw [←e] at below ⊢
  exact MixedPhaseSixPurchase.family_original inv i k below

#print axioms lower_contact
#print axioms upper_contact
#print axioms small_bound
#print axioms compare
#print axioms of_parent
#print axioms original_paid_cells
end CollatzConjecture.MixedSecondOrbitTransfer
