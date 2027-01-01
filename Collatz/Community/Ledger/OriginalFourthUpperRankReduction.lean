import Collatz.Community.Ledger.OriginalFourthUpperOutside
import Collatz.Community.Ledger.OriginalTerminalNativeLiveness
import Collatz.Community.Ledger.OriginalRepeatableChainRanks

/-! # Induction from the smaller ordinary partner

The positive donor is larger than the halved lower arm. A least live
source above this one explicit integer settles the whole gate. On the
binary ownership class this comparison follows from the paper table,
including at cofinally many sparse inputs with no repeatable child.
-/
namespace CollatzConjecture.OriginalFourthUpperRankReduction

open Function
open TriplingOneFamilySparseRequests (SourceRule RayBounds)
open OriginalFourthUpperPartner (parent donor p0 stride y0 arithmetic endpoint)
open OriginalRepeatableChainRanks (least price)
open OriginalSinglePairReduction (upper Q)
open TriplingMersenneSupport (paperRequests S)
open OriginalTerminalRankOwnership (Mixed modulus)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option exponentiation.threshold 1600

private theorem half (t : ℕ) : T (parent t)=parent t/2 ∧ 0<parent t/2 ∧ parent t/2<donor t := by
  have even : Even (parent t) := by
    rw [Nat.even_iff];unfold parent
    rw [Nat.add_mod,Nat.mul_mod,show p0%2=0 by decide,show stride%2=0 by decide];simp
  have big : 2≤parent t := (by decide : 2≤p0).trans (Nat.le_add_right ..)
  have c : p0<2*y0 := by decide +kernel
  have s : stride≤2*2^170 := by decide +kernel
  have above : parent t<2*donor t := by
    dsimp only [parent,donor]
    linear_combination Nat.add_lt_add_of_lt_of_le c (Nat.mul_le_mul_right t s)
  exact ⟨by rw [shortcutStep,ite_eq_left even],by omega,by omega⟩

/-- Ordinary strong induction immediately gives the pair comparison on
the entire class, independently of the request rank. -/
theorem ordinary (t : ℕ) {A : ℕ→Prop} (inv : ∀ x, A x ↔ A (T x))
    (earlier : ∀ z, 0<z → z<parent t → (A z ↔ A 1)) : Q A (parent t) := by
  obtain ⟨x,y,xp,xs,yp,ys,lower,meet⟩:=OriginalFourthUpperPartner.partners t
  change A (parent t) ↔ A (upper (parent t))
  calc
    _ ↔ A x := lower ▸ inv _
    _ ↔ A 1 := earlier x xp xs
    _ ↔ A y := (earlier y yp (by omega)).symm
    _ ↔ A (T^[170] y) := TriplingResidualFirstPassage.label inv 170 y
    _ ↔ A (upper (parent t)) := by rw [meet];exact (TriplingResidualFirstPassage.label inv 4 _).symm

theorem rank_step {K : ℕ} (t : ℕ) (raw : SourceRule paperRequests) (bounds : RayBounds paperRequests K)
    {A : ℕ→Prop} (inv : ∀ x, A x ↔ A (T x)) (sparse : S (parent t))
    (budget : donor t<least (parent t)) (below : TriplingAgreementBelowWith price A (parent t)) :
    Q A (parent t) := by
  have lu:=half t
  exact TauRankReduction.step_tau_two_meetings (i:=1) (j:=0) (i':=4) (j':=170) raw bounds inv sparse below
    lu.2.1 (lu.2.2.trans budget) (arithmetic t).1 budget lu.1 (endpoint t).symm

private theorem ownership (t : ℕ) (binary : parent t ≡ 11066 [MOD 16384]) : Mixed (parent t) := by
  have tern : parent t ≡ p0 [MOD 6561] := by
    have zero : stride*t ≡ 0 [MOD 6561] :=
      Nat.modEq_zero_iff_dvd.mpr ((by decide +kernel : 6561∣stride).mul_right t)
    simpa only [parent,Nat.add_zero] using zero.add_left p0
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16384 6561)).mp
    ⟨binary.trans (by decide +kernel),tern.trans (by decide +kernel)⟩

theorem priced (t : ℕ) (binary : parent t ≡ 11066 [MOD 16384]) (sparse : S (parent t)) :
    least (parent t)=4*parent t-1 ∧ donor t<least (parent t) := by
  have eqn:=OriginalTerminalNativeLiveness.tau_eq (.inr (.inr (ownership t binary))) sparse
  change least (parent t)=4*parent t-1 at eqn
  have stats:=arithmetic t
  exact ⟨eqn,by omega⟩

/-- On the sparse binary ownership class the physical certificate pays
the induction directly, including inputs with no outgoing affine edge. -/
theorem owned_step {K : ℕ} (t : ℕ) (raw : SourceRule paperRequests) (bounds : RayBounds paperRequests K)
    {A : ℕ→Prop} (inv : ∀ x, A x ↔ A (T x)) (sparse : S (parent t))
    (binary : parent t ≡ 11066 [MOD 16384]) (below : TriplingAgreementBelowWith price A (parent t)) :
    Q A (parent t) := rank_step t raw bounds inv sparse (priced t binary sparse).2 below

theorem outside_rank (H cutoff : ℕ) : ∃ t, cutoff<parent t ∧ S (parent t) ∧
    least (parent t)=4*parent t-1 ∧ donor t<least (parent t) ∧
    (∀ i≤H, ∀ j≤H, T^[i] (parent t)≠T^[j] (upper (parent t))) ∧
    ∀ C, ¬OriginalDisjointCycleChart.Edge (parent t) C ∧ ¬OriginalTransientUpperCycleChart.Edge (parent t) C ∧
      ¬OriginalRepeatingMeetingChart.Edge (parent t) C := by
  obtain ⟨t,big,site,off⟩:=OriginalFourthUpperOutside.cofinal H cutoff
  have value:=priced t (OriginalRepeatableChainRanks.binary328 site) site.sparse
  exact ⟨t,big,site.sparse,value.1,value.2,fun i a j b=>site.separated i (a.trans (Nat.le_max_left ..))
    j (b.trans (Nat.le_max_left ..)),off⟩

#print axioms ordinary
#print axioms rank_step
#print axioms owned_step
#print axioms outside_rank
end CollatzConjecture.OriginalFourthUpperRankReduction
