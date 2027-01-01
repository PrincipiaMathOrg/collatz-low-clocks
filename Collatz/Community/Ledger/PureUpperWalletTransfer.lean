import Collatz.Community.Ledger.HeightThreeCurrentWallet
import Collatz.Community.Ledger.MixedBundleHeight
import Collatz.Community.Ledger.PureCurrentCylinder
import Collatz.Community.Ledger.PureExitOdds
namespace CollatzConjecture.PureUpperWalletTransfer
open Function MixedBundleTrajectory TriplingNineStackedThree

def lift (t j q : ℕ) : ℕ := MixedBundleHeight.parent t 0+2^j*(576*q)

private theorem parent_eq (t : ℕ) :
    MixedBundleHeight.parent t 0 = B (MixedBundleHeight.grade t) 1 := by
  unfold MixedBundleHeight.parent
  rw [show (1+9*0 : ℕ)=1 by decide]

private theorem total_price (t j r : ℕ)
    (hc : j=r+a (MixedBundleHeight.grade t))
    (h : 2^500*shortcutStep^[r] (3^(7*MixedBundleHeight.grade t+6)-17)
        < 2^(a (MixedBundleHeight.grade t))-12) :
    2^500*shortcutStep^[j] (9*MixedBundleHeight.parent t 0-1)
        < MixedBundleHeight.parent t 0 := by
  rw [parent_eq, hc, iterate_add_apply, (MixedLateMargins.exit _).2, B, Nat.mul_one]
  exact h

private theorem upper_lift {j b : ℕ} (hb : 1<b)
    (cash : 2^500*shortcutStep^[j] (9*b-1)<b) (q : ℕ) :
    2^500*shortcutStep^[j] (9*(b+2^j*(576*q))-1)<b+2^j*(576*q) := by
  let z := 2^j*(576*q)
  have hs : 9*(b+z)-1=9*b-1+9*z := by omega
  change 2^500*shortcutStep^[j] (9*(b+z)-1)<b+z
  rw [hs]
  exact PureCurrentCylinder.lift_arm (d:=9) (x:=9*b-1) le_rfl hb (by omega) cash (576*q)

theorem lifted_price (t j r q : ℕ)
    (hc : j=r+a (MixedBundleHeight.grade t))
    (h : 2^500*shortcutStep^[r] (3^(7*MixedBundleHeight.grade t+6)-17)
        < 2^(a (MixedBundleHeight.grade t))-12) :
    2^500*shortcutStep^[j] (9*lift t j q-1)<lift t j q :=
  upper_lift ((by decide : 1<(1000:ℕ)).trans (MixedBundleHeight.positive t 0))
    (total_price t j r hc h) q

private theorem row_add (b u q : ℕ) :
    (b+u*(576*q))%576=b%576 := by
  rw [show u*(576*q)=576*(u*q) by rw [←mul_assoc,mul_comm u 576,mul_assoc]]
  rw [Nat.add_mod b (576*(u*q)) 576, Nat.mul_mod 576 (u*q) 576,
    Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

private theorem bottom_lift {b u : ℕ} (row : b%576=244) (q : ℕ) :
    Bottom (b+u*(576*q)) := by
  have row576 := (row_add b u q).trans row
  have row288 := congrArg (fun x : ℕ => x%288) row576
  rw [Nat.mod_mod_of_dvd _ (by decide : 288 ∣ 576)] at row288
  exact Or.inl row288

theorem lifted_bottom (t j q : ℕ) : Bottom (lift t j q) :=
  bottom_lift (b:=MixedBundleHeight.parent t 0) (u:=2^j) (MixedBundleHeight.row t 0) q

private theorem arm_pos (t j q : ℕ) : 0<9*lift t j q-1 := by
  have b : 1<MixedBundleHeight.parent t 0 :=
    (by decide : 1<(1000:ℕ)).trans (MixedBundleHeight.positive t 0)
  have big : 1<lift t j q := b.trans_le (Nat.le_add_right _ _)
  omega

private theorem endpoint_pos (j x : ℕ) (hx : 0<x) : 0<shortcutStep^[j] x := by
  have h:=PureExitOdds.lower j x
  have hp : 0<3^PureExitOdds.odds j x*x := by positivity
  by_contra! zero
  rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at h
  exact (Nat.not_le_of_gt hp) h

private theorem label {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j x : ℕ) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

private theorem w1_cost : EvenCoverActualParent.cost ≤ 2^500 := by decide +kernel

theorem payW1 (t j r q : ℕ) {P : ℕ→Prop}
    (hc : j=r+a (MixedBundleHeight.grade t))
    (h : 2^500*shortcutStep^[r] (3^(7*MixedBundleHeight.grade t+6)-17)
        < 2^(a (MixedBundleHeight.grade t))-12)
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (lift t j q)) :
    P (9*lift t j q-1) ↔ P 1 := by
  have cash := (Nat.mul_le_mul_right _ w1_cost).trans
    ((lifted_price t j r q hc h).le.trans (EvenCoverActualParent.bottom_floor (lifted_bottom t j q)))
  exact (label inv j _).trans
    (EvenCoverActualParent.small_label inv below (endpoint_pos _ _ (arm_pos t j q)) cash)

theorem payCurrent (t j r q : ℕ) {P : ℕ→Prop}
    (hc : j=r+a (MixedBundleHeight.grade t))
    (h : 2^500*shortcutStep^[r] (3^(7*MixedBundleHeight.grade t+6)-17)
        < 2^(a (MixedBundleHeight.grade t))-12)
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (lift t j q)) :
    P (9*lift t j q-1) ↔ P 1 :=
  (label inv j _).trans
    (HeightThreeCurrentWallet.wallet inv (lifted_bottom t j q) below
      (endpoint_pos _ _ (arm_pos t j q)) (lifted_price t j r q hc h))

#print axioms lifted_price
#print axioms payW1
#print axioms payCurrent
end CollatzConjecture.PureUpperWalletTransfer
