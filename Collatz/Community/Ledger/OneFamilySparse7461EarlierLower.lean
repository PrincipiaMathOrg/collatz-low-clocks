import Collatz.Community.Ledger.OneFamilySparse7461LowerGuard
import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.TriplingBinarySurvivalRays
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
namespace CollatzConjecture.OneFamilySparse7461EarlierLower
open Function OneFamilyChainEndToEnd TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

private theorem parameter (w h : ℕ) (at_pole : 6758435865730+7625597484987*w=2^(h+64)) :
    w=1169392512277340058+4611686018427387904*(w/4611686018427387904) := by
  have multiple : 6758435865730+7625597484987*w=18446744073709551616*2^h := by rw [at_pole,pow_add];ring
  let z:= w/4611686018427387904
  have wform : w=(1169392512277340058+4611686018427387904*z) := by
    have rem : w%4611686018427387904=1169392512277340058 := by
      have eq : (4209598310883618163*(6758435865730+7625597484987*w)+1169392512277340058)%4611686018427387904=(4209598310883618163*18446744073709551616*2^h+1169392512277340058)%4611686018427387904 := by rw [multiple];ring_nf
      have left : 4209598310883618163*(6758435865730+7625597484987*w)+1169392512277340058=w+(6169175457937+6960730232720*w)*4611686018427387904 := by ring
      have right : 4209598310883618163*18446744073709551616*2^h=16838393243534472652*2^h*4611686018427387904 := by ring
      rw [left,right,Nat.add_mul_mod_self_right,Nat.add_comm,Nat.add_mul_mod_self_right] at eq
      exact eq
    rw [←rem]
    exact (Nat.mod_add_div w 4611686018427387904).symm
  exact wform

private theorem wallet_floor (b : ℕ) : b ≤ V b := by unfold V rank;split <;> omega
private theorem donor_positive (w : ℕ) : 0 < earlier w := by unfold earlier;omega
private theorem donor_residue (w : ℕ) : earlier w % 9 = 1 := by unfold earlier;omega
private theorem donor_before (w : ℕ) : earlier w < buyer w := by unfold earlier buyer;omega

private theorem lo (z : ℕ) : shortcutStep^[28] (buyer (1169392512277340058+4611686018427387904*z))=shortcutStep^[20] (earlier (1169392512277340058+4611686018427387904*z)) := by
    rw [show buyer (1169392512277340058+4611686018427387904*z)=(23459447481532203785461495829866+92516075496261812625843582664704*z) by unfold buyer;omega,
      show earlier (1169392512277340058+4611686018427387904*z)=(2474238601567849617997892138314+9757554837496363050381940359168*z) by unfold earlier;omega]
    exact (row 23459447481532203785461495829866 92516075496261812625843582664704 28 417999215652408462790939901951 1648446623609512543951043690496 z (by decide +kernel) (by decide +kernel)).trans (row 2474238601567849617997892138314 9757554837496363050381940359168 20 417999215652408462790939901951 1648446623609512543951043690496 z (by decide +kernel) (by decide +kernel)).symm

private theorem hi (z : ℕ) : shortcutStep^[62] (9*earlier (1169392512277340058+4611686018427387904*z)-1)=(110463675261830217561194497+435631134457159733867102208*z) := by
    rw [show 9*earlier (1169392512277340058+4611686018427387904*z)-1=(22268147414110646561981029244825+87817993537467267453437463232512*z) by unfold earlier;omega]
    exact row 22268147414110646561981029244825 87817993537467267453437463232512 62 110463675261830217561194497 435631134457159733867102208 z (by decide +kernel) (by decide +kernel)

private theorem cheap (z : ℕ) : 196609*(110463675261830217561194497+435631134457159733867102208*z)≤buyer (1169392512277340058+4611686018427387904*z) := by unfold buyer;omega

/-- The lower label of the literal q7461 buyer is paid under its genuine original Below
on every M=1 exponent with the stated integral cofactor. -/
theorem original_lower (w h : ℕ) (at_pole : 6758435865730+7625597484987*w=2^(h+64))
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer w)) : P (buyer w) ↔ P 1 := by
  let z:=w/4611686018427387904
  have wf : w=1169392512277340058+4611686018427387904*z := parameter w h at_pole
  have live := retained z h (wf ▸ at_pole)
  rw [←wf] at live
  have value : V (earlier w)=earlier w := rank_at_sparse live
  have cost : V (earlier w)<V (buyer w) := by rw [value];exact (donor_before w).trans_le (wallet_floor _)
  have prev := below (earlier w) (donor_positive w) (donor_residue w) cost
  change P (earlier w) ↔ P (9*earlier w-1) at prev
  rw [wf] at below prev ⊢
  have bought := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below
    (show 0<(110463675261830217561194497+435631134457159733867102208*z) by positivity)
    ((cheap z).trans (wallet_floor _))
  exact (move inv (lo z)).trans (prev.trans ((OneFamilyChainEndToEnd.label_iterate inv 62 _).trans
    ((Iff.of_eq (congrArg P (hi z))).trans bought)))
#print axioms original_lower
end CollatzConjecture.OneFamilySparse7461EarlierLower
