-- Source by @kolpakovalexander (findings note n-2e4f7c9f08), submitted unchanged.
import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture.TriplingClockThirteenDepthThirtyEightSignedTail
open Function
set_option maxHeartbeats 1500000

private def budget : EarlySignedAffine := ⟨2020354482800421747201933312,4951760157141521099596496896⟩
private def upper : EarlySignedAffine := ⟨18183190345203795724817399807,44565841414273689896368472064⟩
private def donor : EarlySignedAffine := ⟨32435297049723521973507683,79496847203390844133441536⟩
private def a : EarlySignedStep := ⟨518964752795576351576122927,52,18,0,true,92,52,false⟩
private def b : EarlySignedStep := ⟨259482376397788175788061464,51,18,0,true,6,5,false⟩
private theorem path : earlySignedCheck budget donor 0 (3,0) upper [a,b]=true := by decide +kernel
private theorem halves : earlySignedCheck budget ⟨7350006791240673,2^54⟩ 0 (38,0) budget []=true := by decide +kernel

private theorem arithmetic (k : ℕ) :
    budget.value k = 2^38*(7350006791240673+2^54*k) ∧
    upper.value k = 9*(2^38*(7350006791240673+2^54*k))-1 ∧
    0<donor.value k ∧ 38*donor.value k<budget.value k := by
  unfold EarlySignedAffine.value budget upper donor
  norm_num1
  omega

/-- Every cofactor beyond the specified binary depth is covered by two strictly cheaper
light gates at the original parent. Admission and any ternary subcylinder are unnecessary. -/
theorem triplingClockThirteenDepthThirtyEightSignedTailAgreement
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {u : ℕ} (deep : 2^54 ∣ 3^29*u+205)
    (below : TriplingAgreementBelowWith W P (2^38*u)) :
    P (2^38*u) ↔ P (9*(2^38*u)-1) := by
  have m : 3^29*u+205 ≡ 3^29*7350006791240673+205 [MOD 2^54] :=
    (Nat.mod_eq_zero_of_dvd deep).trans (by decide)
  have t := Nat.ModEq.cancel_left_div_gcd (by decide : 0<2^54) (Nat.ModEq.add_right_cancel' 205 m)
  rw [show Nat.gcd (2^54) (3^29)=1 by decide,Nat.div_one] at t
  change u%(2^54)=7350006791240673 at t
  let k := u/(2^54)
  have eu : 7350006791240673+2^54*k=u := by rw [←t]; exact Nat.mod_add_div ..
  obtain ⟨bu,ru,pos,pr⟩ := arithmetic k
  rw [eu] at bu ru
  rw [bu] at pr
  have cap := (extendedTriplingWeight_ge (2^38*u)).trans (hw.1 _)
  have right := earlySignedCheck_sound (b:=budget) (start:=upper) (target:=donor)
    (x:=0) (finish:=(3,0)) (path:=[a,b]) (bound:=2^38*u) hp hw path k bu.le below
  rw [ru] at right
  have left := earlySignedCheck_sound (b:=budget) (start:=budget) (target:=⟨7350006791240673,2^54⟩)
    (x:=0) (finish:=(38,0)) (path:=[]) (bound:=2^38*u) hp hw halves k bu.le below
  rw [bu] at left
  change P (2^38*u) ↔ P (7350006791240673+2^54*k) at left
  rw [eu] at left
  have upos : 0<u := eu ▸ Nat.add_pos_left (by decide) _
  have low := TriplingInitialInterval38.initial_interval hp hw below upos
    ((Nat.mul_lt_mul_of_pos_right (by decide : 38<2^38) upos).trans_le cap)
  have funded := TriplingInitialInterval38.initial_interval hp hw below pos (pr.trans_le cap)
  exact (left.trans low).trans (right.trans funded).symm

#print axioms triplingClockThirteenDepthThirtyEightSignedTailAgreement
end CollatzConjecture.TriplingClockThirteenDepthThirtyEightSignedTail
