import Collatz.Community.Ledger.OriginalFourthUpperCompulsoryDonor
import Collatz.Community.Ledger.OriginalFourthUpperTowerBridge
import Collatz.Community.Ledger.OriginalTerminalNativeLiveness
import Collatz.Community.Ledger.OriginalRepeatableChainRanks

/-! # A compulsory strict reduction at the original least-source rank

On the binary ownership class, eighteen ternary digits already supply
the 34-step smaller donor. Positive-center refinements contain cofinally
many actual fourth-residual parents for which that donor is the unique
bounded small-source contact with the first five upper states.
-/
namespace CollatzConjecture.OriginalCompulsoryDonorInduction

open Function
open TriplingOneFamilySparseRequests (SourceRule RayBounds)
open TriplingMersenneSupport (S paperRequests)
open OriginalFourthUpperCompulsoryDonor (parent donor height)
open OriginalFourthUpperTowerBridge (start top)
open OriginalRepeatableChainRanks (least price)
open OriginalSinglePairReduction (upper Q)
open OriginalSeparatedRunHeights (Bounded)
open OriginalRowZeroInheritedCallback (rowSource)
open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1500

theorem owner {P : ℕ} (bin : P ≡ 11066 [MOD 16384]) (tern : 3^18∣8192*P+25)
    (sparse : S P) : least P=4*P-1 := by
  have zero : (8192*P+25) ≡ 0 [MOD 6561] := Nat.modEq_zero_iff_dvd.mpr
    ((by decide +kernel : 6561∣3^18).trans tern)
  have near : P ≡ 12086074 [MOD 6561] := Nat.ModEq.cancel_left_of_coprime
    (by decide +kernel : Nat.Coprime 6561 8192) (Nat.ModEq.add_right_cancel' 25
      (zero.trans (by decide +kernel : 0 ≡ 8192*12086074+25 [MOD 6561])))
  have mixed : OriginalTerminalRankOwnership.Mixed P :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16384 6561)).mp
      ⟨bin.trans (by decide +kernel),near⟩
  exact OriginalTerminalNativeLiveness.tau_eq (.inr (.inr mixed)) sparse

/-- Only the stated binary and ternary residues and sparse membership
are tested. The uniform donor meets the raw source at clocks 34 and 6. -/
theorem eighteen {P K : ℕ} (binary : P ≡ 11066 [MOD 16384]) (tern : 3^18∣8192*P+25)
    (sparse : S P) (raw : SourceRule paperRequests) (bounds : RayBounds paperRequests K)
    {A : ℕ→Prop} (inv : ∀ x,A x ↔ A (T x)) (below : TriplingAgreementBelowWith price A P) : Q A P := by
  obtain ⟨u,div⟩:=tern
  have smallBin : P%16=10 :=
    Eq.trans (binary.of_dvd (by decide : 16∣16384)) (by decide : 11066%16=10)
  have big : 25 ≤ P := by
    have val : P%16384=11066 := Eq.trans binary (by decide)
    exact (by decide : 25 ≤ 11066).trans (val ▸ Nat.mod_le P 16384)
  have path:=OriginalFourthUpperTowerBridge.bridge (g:=17) smallBin div
  have cheap:=(OriginalFourthUpperTowerBridge.thresholds (g:=17) big div).1 le_rfl
  have owned:=owner binary ⟨u,div⟩ sparse
  apply TauRankReduction.step_tau_meeting (i:=6) (j:=34) raw bounds inv ((by decide : 0<25).trans_le big) sparse path.1 cheap owned.ge below
  change T^[4+2] (rowSource P)=T^[34] (start 17 u)
  rw [iterate_add_apply,OriginalRowZeroInheritedCallback.source_upper]
  exact path.2.2.2.1.symm

theorem address (t : ℕ) : 3^18∣8192*parent t+25 := by
  have c : 3^18∣8192*OriginalFourthUpperResidualBlock.center+25 := by decide +kernel
  have s : 3^18∣8192*OriginalFourthUpperCompulsoryDonor.stride := by decide +kernel
  unfold parent
  rw [Nat.mul_add,←Nat.mul_assoc,show ∀ a b:ℕ,a+b+25=(a+25)+b by omega]
  exact dvd_add c (s.mul_right t)

def Unique (P y : ℕ) : Prop := ∀ {z j s}, z<4*P-1 → Bounded z j (512*upper P) → s ≤ 4 →
  (T^[j] z=T^[s] (upper P) ↔ z=y ∧ s=4 ∧ j=34)

theorem cofinal (cz : CZRational23) (H L : ℕ) :
    ∃ t, L<parent t ∧ Residual4 (parent t) ∧ S (parent t) ∧
    (∀ i ≤ H,∀ j ≤ H,T^[i] (parent t)≠T^[j] (upper (parent t))) ∧
    least (parent t)=4*parent t-1 ∧ donor t<least (parent t) ∧
    Unique (parent t) (donor t) ∧
    (∀ C, ¬OriginalDisjointCycleChart.Edge (parent t) C ∧ ¬OriginalRepeatingMeetingChart.Edge (parent t) C ∧
      ¬OriginalTransientUpperCycleChart.Edge (parent t) C) ∧
    (∀ {K}, SourceRule paperRequests → RayBounds paperRequests K → ∀ {A : ℕ→Prop},
      (∀ x, A x ↔ A (T x)) → TriplingAgreementBelowWith price A (parent t) → Q A (parent t)) := by
  obtain ⟨t,above,site,res,off,_⟩:=OriginalFourthUpperCompulsoryDonor.cofinal cz H L
  have bin:=OriginalRepeatableChainRanks.binary328 site
  have tern:=address t
  have rank:=owner bin tern site.sparse
  have cheap:=(OriginalFourthUpperCompulsoryDonor.prices t).2.1
  refine ⟨t,above,res,site.sparse,fun i hi j hj=>site.separated i (hi.trans (Nat.le_max_left ..)) j
    (hj.trans (Nat.le_max_left ..)),rank,rank.symm ▸ cheap,?_,off,?_⟩
  · intro z j s sm cap scope
    exact OriginalFourthUpperCompulsoryDonor.unique sm cap scope
  · intro K raw bounds A inv below
    exact eighteen bin tern site.sparse raw bounds inv below

#print axioms owner
#print axioms eighteen
#print axioms cofinal
end CollatzConjecture.OriginalCompulsoryDonorInduction
