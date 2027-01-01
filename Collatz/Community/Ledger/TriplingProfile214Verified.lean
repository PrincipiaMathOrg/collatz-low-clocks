import Collatz.Community.Ledger.TriplingProfile214
import Collatz.Community.Ledger.TriplingClockTwoNineVerified

/-! Bind the accepted tier-ranked (2;1,4) elimination to the accepted M9
certificate. The eight remaining callbacks are at TriplingProfile214.rank.
The certificate and tier argument are by Saahil Patel / Anton's team. -/
namespace CollatzConjecture.TriplingProfile214Verified

theorem target_original {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : Nat)
    (below : TriplingAgreementBelowWith TriplingProfile214.rank P (10+144*k)) :
    P (10+144*k) ↔ P (9*(10+144*k)-1) :=
  TriplingProfile214.target_step hp (TriplingProfile214.hyps_of_below below)

/-- Every cofactor, with the original target parent and no interval premise. -/
theorem profile214_closed {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : Nat)
    (below : TriplingAgreementBelowWith TriplingProfile214.rank P (10+144*k)) :
    P (5+72*k) ↔ P (101+1458*k) :=
  (TriplingProfile214.target_iff hp k).mp (target_original hp k below)

/-- A floor for the actual imported tier rank, without unfolding its large tree. -/
theorem rank_floor (n : Nat) : n ≤ TriplingProfile214.rank n := by
  delta TriplingProfile214.rank
  split_ifs
  · exact Nat.le_mul_of_pos_left n
      (pow_pos TriplingProfile214.K_pos (TriplingProfile214.tierOf n))
  · exact le_rfl
  · calc n ≤ 152*n := Nat.le_mul_of_pos_left n (by decide)
         _ ≤ TriplingProfile214.K^7*(152*n) :=
           Nat.le_mul_of_pos_left _ (pow_pos TriplingProfile214.K_pos _)

private theorem outside_table : ∀ r : Fin 1152, r.val%9=1 →
    TriplingProfile214.inU r.val ≠ true → r.val%144 ≠ 10 →
    ¬TriplingProfile214.Free9 r.val := by
  decide +kernel

theorem charged_outsideU {B : Nat} (admit : B%9=1)
    (outside : TriplingProfile214.inU B ≠ true) (notTarget : B%144 ≠ 10) :
    ¬TriplingProfile214.Free9 B := by
  intro free
  have fm := (TriplingProfile214.free_mod B).mp free
  apply outside_table ⟨B%1152,Nat.mod_lt _ (by decide)⟩ _ _ _ fm
  · simpa only [Nat.mod_mod_of_dvd B (by decide : 9 ∣ 1152)] using admit
  · simpa only [TriplingProfile214.inU_mod] using outside
  · simpa only [Nat.mod_mod_of_dvd B (by decide : 144 ∣ 1152)] using notTarget

/-- Every admitted parent outside the eight remaining classes is already closed,
using only shortcut invariance and Below at that SAME original parent.
This is the oldClosed interface for composing further acyclic row eliminations. -/
theorem closed_outsideU {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : Nat}
    (pos : 0<B) (admit : B%9=1) (outside : TriplingProfile214.inU B ≠ true)
    (below : TriplingAgreementBelowWith TriplingProfile214.rank P B) :
    P B ↔ P (9*B-1) := by
  by_cases target : B%144=10
  · rw [TriplingProfile214.target_eq target] at below ⊢
    exact target_original hp (B/144) below
  · have charged := charged_outsideU admit outside target
    obtain ⟨t,passed⟩ := TriplingClockTwoNineVerified.certified
    exact TriplingLowClockRank.charged hp pos
      (TriplingChargedClassRank.rank_charged charged).ge
      (fun _ pn fee => TriplingChargedClassRank.interval_of passed hp
        (TriplingChargedClassRank.prices TriplingClockTwoNine.marks)
        (TriplingProfile214.below_charged admit charged below) pn fee)

/-- The M9 interval premise is proved; eight tier-rank callbacks remain. -/
theorem agreement {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : TriplingProfile214.Remaining P) {b : Nat}
    (pos : 0<b) (admit : b%9=1) : P b ↔ P (9*b-1) :=
  TriplingProfile214.agreement TriplingClockTwoNineVerified.certified hp low pos admit

theorem collatz (low : TriplingProfile214.Remaining ReachesOne)
    (n : Nat) (pos : 0<n) : ReachesOne n :=
  TriplingProfile214.collatz TriplingClockTwoNineVerified.certified low n pos

#print axioms rank_floor
#print axioms closed_outsideU
#print axioms profile214_closed
#print axioms collatz
end CollatzConjecture.TriplingProfile214Verified
