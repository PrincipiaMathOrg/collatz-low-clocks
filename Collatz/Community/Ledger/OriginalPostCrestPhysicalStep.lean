import Collatz.Community.Ledger.OriginalPostCrestFiniteReduction
import Collatz.Community.Ledger.OriginalSharpTowerOptimalExit

/-! # A complete upper-contact test for original parents

On the binary class B = 106 modulo 128 the upper arm enters an odd run
at clock seven. A fixed observation depth and excess allowance reduce
all incoming paths to bounded searches at explicit affine targets in B.
A successful search supplies the original induction when the lower arm
already has an affordable representative.
-/
namespace CollatzConjecture.OriginalPostCrestPhysicalStep

open Function
open OriginalPostCrestBinaryPhase (top representative Compatible)
open OriginalPostCrestFiniteReduction (cutoff)
open OriginalSharpTowerExitFork (Reach)
open OriginalSharpTowerThirdDescent (Contact)
open OriginalSinglePairReduction (upper Q Invariant)
open OriginalTwoDonorInterval (Affordable)
open OriginalOddTowerObservationBlock (anchor head_line)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 165000

def target (B c p q : ℕ) := 3^c*((729*B+166)/2^(7+(c+q-p)))-1

def Tests (B F r d b : ℕ) : Prop :=
  let c:=cutoff r (d+7)
  let p:=shortcutOddCount r (top r b)
  ∃ q≤r, Compatible r b p q ∧
    Reach (B/F) (c+(d+7)+q-p) (target B c p q)

/-- The test is exact for any positive fee and every height above
the displayed threshold. All candidate clocks are independent of h. -/
theorem physical_iff {B h r d F w : ℕ} (binary : B%128=106)
    (line : 128*(2^h*w)=729*B+166) (fee : 0<F) (tall : 3*(d+7)+15*r<h) :
    Contact B F d (7+h+r) ↔ Tests B F r d (representative r (3^(h-r)*w)) := by
  have start : anchor B+1=2^h*w := Nat.eq_of_mul_eq_mul_left (by decide : 0<128) ((head_line binary).trans line.symm)
  have pos : 0<w := by by_contra! bad;rw [show w=0 by omega,Nat.mul_zero] at start;omega
  have small : B/F+1≤2^h*w := by have cap:=Nat.div_le_self B F;omega
  have hit : T^[7+h+r] (upper B)=T^[r] (3^h*w-1) := by
    rw [show 7+h+r=r+(h+7) by omega,iterate_add_apply T r (h+7),iterate_add_apply T h 7]
    change T^[r] (T^[h] (anchor B))=_
    rw [show anchor B=2^h*w-1 by omega,signedFive_adaptive_odd_run h w pos]
  have divide (i : ℕ) : (2^h*w)/2^i=(729*B+166)/2^(7+i) := by
    rw [←line,pow_add,←Nat.div_div_eq_div_mul,show (2:ℕ)^7=128 by decide,
      Nat.mul_div_cancel_left _ (by decide : 0<128)]
  rw [OriginalSharpTowerOptimalExit.as_reach fee,hit,show 7+h+r+d=h+r+(d+7) by omega]
  simpa only [Tests,target,divide] using OriginalPostCrestFiniteReduction.paid_iff pos small tall

theorem step {B h r d w : ℕ} (binary : B%128=106) (line : 128*(2^h*w)=729*B+166)
    (tall : 3*(d+7)+15*r<h) (lower : Affordable B B) (sparse : S B)
    (pass : Tests B 196609 r d (representative r (3^(h-r)*w))) {P : ℕ→Prop}
    (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  obtain ⟨y,yp,j,paid,_,hit⟩:=(physical_iff binary line (by decide : 0<196609) tall).mpr pass
  have other : Affordable B (upper B) := ⟨y,yp,paid,j,7+h+r,hit⟩
  exact (lower.label sparse inv below).trans (other.label sparse inv below).symm

#print axioms physical_iff
#print axioms step
end CollatzConjecture.OriginalPostCrestPhysicalStep
