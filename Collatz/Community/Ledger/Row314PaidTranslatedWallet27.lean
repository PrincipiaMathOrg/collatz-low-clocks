import Collatz.Community.Ledger.Row314SignedCycleLap
import Collatz.Community.Ledger.Row314B08GateFourInterior
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314PaidTranslatedWallet27
open Row314VolunteerAffineByteReplay (replay replay_sound)
open Row314SignedCycleLap (repeated cycle1)
open Axis36OddGate (Agree N B)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (BuyerExclusion live35 buyer_price)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open Row314CommonRank (Below)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def wallet (i : ℕ) := 290319321394 + 309237645312*i
def idx (m : ℕ) := 10109980000181489923000130657632361502613929158452714680413853843455 + 10109980000181489923000130657632361502613929158452714680413853843456*m
def scale (z n : ℕ) := 2^z*(n+1)-1

theorem lower_word : replay 256 3126386409407537276436416595234573512038289585972295229065354768213635581954354 3126386409407537276436416595234573512038289585972295229065354768213654500278272 = some (64544199296837568949323861254694449319503728994774862521821715702599475289016430467635481867692242,64544199296837568949323861254694449319503728994774862521821715702599475289016430467635481867692243) := by decide +kernel
theorem upper_word : replay 256 28137477684667835487927749357111161608344606273750657061588192913922720237589185 28137477684667835487927749357111161608344606273750657061588192913922890502504448 = some (3811270424278961608888624683228452537867375693412460857051050490522796416341131202683407568805359256906,3811270424278961608888624683228452537867375693412460857051050490522796416341131202683407568805359256907) := by decide +kernel

private theorem scaled (z n : ℕ) : scale z n + 1 = 2^z*(n+1) := by
  have positive : 0 < 2^z*(n+1) := by positivity
  unfold scale
  omega

private theorem translated (z n a c U : ℕ) (big : 256 ≤ U)
    (w : replay 256 a c = some (U-1,U)) :
    shortcutStep^[z+256] (a+c*scale z n) = 3^z*(U*(n+1))-1 := by
  have base := replay_sound _ _ _ _ _ w (scale z n)
  have pos : 0 < U := by omega
  have v : U-1+U*scale z n = 2^z*(U*(n+1))-1 := by
    rw [show 2^z*(U*(n+1)) = U*(2^z*(n+1)) by ring, ← scaled, Nat.mul_add, Nat.mul_one]
    omega
  rw [Function.iterate_add_apply,base,v]
  have bound : 256 ≤ U*(n+1) := big.trans (Nat.le_mul_of_pos_right _ (by omega))
  simpa only [Nat.one_mul] using repeated cycle1 z (U*(n+1)) bound

theorem lower (z n : ℕ) :
    shortcutStep^[z+256] (wallet (idx (scale z n))) = 3^z*(64544199296837568949323861254694449319503728994774862521821715702599475289016430467635481867692243*(n+1))-1 := by
  rw [show wallet (idx (scale z n)) = 3126386409407537276436416595234573512038289585972295229065354768213635581954354+3126386409407537276436416595234573512038289585972295229065354768213654500278272*scale z n by unfold wallet idx; omega]
  exact translated z n _ _ _ (by decide +kernel) lower_word

theorem upper (z n : ℕ) :
    shortcutStep^[z+256] (9*wallet (idx (scale z n))-1) = 3^z*(3811270424278961608888624683228452537867375693412460857051050490522796416341131202683407568805359256907*(n+1))-1 := by
  rw [show 9*wallet (idx (scale z n))-1 = 28137477684667835487927749357111161608344606273750657061588192913922720237589185+28137477684667835487927749357111161608344606273750657061588192913922890502504448*scale z n by unfold wallet idx; omega]
  exact translated z n _ _ _ (by decide +kernel) upper_word

theorem cap (i : ℕ) : old (wallet i) ≤ K*wallet i := by
  classical
  by_cases h : Discounted (wallet i)
  · rw [show old (wallet i) = wallet i from Row314CostlyTerminalLift.at_discount h]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · rw [show old (wallet i) = K*Row314BatchRetainedShield.stock (wallet i) from
        Row314CostlyTerminalLift.at_retained h]
    exact le_of_eq (congrArg (fun c => K*c) (Row314Shared54Coupons.wallet27 i))

theorem price (excluded : BuyerExclusion) (v z n : ℕ)
    (on_ray : N v + 1 = (2^220)*(2^z*(n+1))) :
    old (wallet (idx (scale z n))) < old (buyer v) := by
  rw [show old (buyer v) = L*buyer v from buyer_price _ (live35 _) (excluded _)]
  have face_bound (m : ℕ) : wallet (idx m) ≤ 3126386409407537276436416595234573512038289585972295229065354768213654500278272*(m+1) := by
    rw [show wallet (idx m) = 3126386409407537276436416595234573512038289585972295229065354768213635581954354+3126386409407537276436416595234573512038289585972295229065354768213654500278272*m by unfold wallet idx; omega]
    calc
      3126386409407537276436416595234573512038289585972295229065354768213635581954354+3126386409407537276436416595234573512038289585972295229065354768213654500278272*m ≤ 3126386409407537276436416595234573512038289585972295229065354768213654500278272+3126386409407537276436416595234573512038289585972295229065354768213654500278272*m := Nat.add_le_add_right (by decide +kernel) _
      _ = 3126386409407537276436416595234573512038289585972295229065354768213654500278272*(m+1) := by ring
  have factor : (3126386409407537276436416595234573512038289585972295229065354768213654500278272 : ℕ) = 1855425871872 * 2^220 := by decide +kernel
  have small : wallet (idx (scale z n)) < 2^30*buyer v := by
    calc
      wallet (idx (scale z n)) ≤ 3126386409407537276436416595234573512038289585972295229065354768213654500278272*(scale z n+1) := face_bound _
      _ = 1855425871872*(N v+1) := by rw [scaled, on_ray, factor, Nat.mul_assoc]
      _ < 2^30*buyer v := by unfold N buyer B; omega
  calc
    old (wallet (idx (scale z n))) ≤ K*wallet (idx (scale z n)) := cap _
    _ < K*(2^30*buyer v) := Nat.mul_lt_mul_of_pos_left small (Nat.succ_pos _)
    _ = L*buyer v := by change K*(2^30*buyer v) = (K*2^30)*buyer v; exact (Nat.mul_assoc _ _ _).symm

theorem funded (excluded : BuyerExclusion) (v z n : ℕ)
    (on_ray : N v + 1 = (2^220)*(2^z*(n+1))) {P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a)) (below : Below old P (buyer v)) :
    P (3^z*(64544199296837568949323861254694449319503728994774862521821715702599475289016430467635481867692243*(n+1))-1) ↔ P (3^z*(3811270424278961608888624683228452537867375693412460857051050490522796416341131202683407568805359256907*(n+1))-1) := by
  have follow (t x : ℕ) : P x ↔ P (shortcutStep^[t] x) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  have link : Agree P (wallet (idx (scale z n))) :=
    below _ (by unfold wallet; omega) (by unfold wallet; omega) (price excluded v z n on_ray)
  rw [← lower z n, ← upper z n]
  exact (follow _ _).symm.trans (link.trans (follow _ _))

#print axioms lower_word
#print axioms upper_word
#print axioms lower
#print axioms upper
#print axioms price
#print axioms funded
end CollatzConjecture.Row314PaidTranslatedWallet27
