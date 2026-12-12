import Collatz.Community.Ledger.Row224AnalyticEntrance
import Collatz.Community.Ledger.OriginalRankVariableArmBridge
import Collatz.Community.Ledger.Row224CommonTerminalWitnesses

/-! A physical row-224 parent reaches the two donor arms at clocks 9, 12
and 21. The selected donor height can grow with the physical input. -/
namespace CollatzConjecture.Row224InverseTerminal

open TriplingNineStackedThree (rank)
open ThreeRowsTwoDonorApplication (Paid)
open OriginalTwoDonorVariableBridge (callback)
open Row224CommonTerminalWitnesses
open Function

private theorem physical {B Y : ℕ} (binary : B%4096=20)
    (entrance : 243*Y+485=512*B) : rank B=B :=
  ThreeOriginalPrices.rank_bottom B (.inl (by omega))

/-- Both donors are strictly cheaper at the rank used by the physical induction. -/
theorem donor_prices {B Y v h : ℕ} (binary : B%4096=20) (entrance : 243*Y+485=512*B)
    (height : 11≤h) (vp : 0<v) (mass : 3^(144+3*h)*v=2^27*Y+1) :
    rank (2^(144+3*h)*v-1)<rank B ∧ rank (callback h v)<rank B := by
  obtain ⟨lo, hi⟩ := OriginalRankVariableArmBridge.clock27_prices height vp mass
  rw [physical binary entrance]
  omega

theorem row224_pay {B Y v h : ℕ} (binary : B%4096=20) (entrance : 243*Y+485=512*B)
    (height : 11≤h) (vp : 0<v) (mass : 3^(144+3*h)*v=2^27*Y+1)
    (ad : (2^(144+3*h)*v-1)%9=1) : Paid B := by
  obtain ⟨lo, hi⟩ := Row224AnalyticEntrance.inverse_arms binary entrance
  have arms : OriginalRankVariableArmBridge.Arms 0 B Y :=
    .inl ⟨⟨0,9,lo.symm⟩, ⟨12,21,hi.symm⟩⟩
  obtain ⟨u, d⟩ := donor_prices binary entrance height vp mass
  exact fun _ hp below => OriginalRankVariableArmBridge.close_of_prices
    arms vp mass ad u d hp below

def target (B : ℕ) := (512*B-485)/243
def donorMass (B : ℕ) := 2^27*target B+1
def heightIndex (B : ℕ) := (padicValNat 3 (donorMass B)-144)/3
def exponent (B : ℕ) := 144+3*heightIndex B
def cofactor (B : ℕ) := donorMass B / 3^(exponent B)

/-- Read the donor clock and the two-donor test directly from the original parent. -/
def Test (B : ℕ) : Prop :=
  B%4096=20 ∧ 243*target B+485=512*B ∧ 11≤heightIndex B ∧
  0<cofactor B ∧ 3^(exponent B)*cofactor B=donorMass B ∧
  (2^(exponent B)*cofactor B-1)%9=1

instance (B : ℕ) : Decidable (Test B) := by unfold Test; infer_instance

theorem test_paid {B : ℕ} (hit : Test B) : Paid B :=
  row224_pay hit.1 hit.2.1 hit.2.2.1 hit.2.2.2.1 hit.2.2.2.2.1 hit.2.2.2.2.2

private theorem entrance_phase {B Y : ℕ} (en : 243*Y+485=512*B)
    (phase : 3 ∣ 2^27*Y+1) : B%729=514 := by
  have rem : (2^27*Y+1)%3=0 := Nat.mod_eq_zero_of_dvd phase
  rw [Nat.add_mod, Nat.mul_mod, show (2:ℕ)^27%3=2 by decide] at rem
  have y : Y%3=1 := by clear en phase; omega
  have eqn : 512*B ≡ 512*514 [MOD 729] := by
    have hy := (show Y ≡ 1 [MOD 3] from y).mul_left' 243
    exact en ▸ ((hy.add_right 485).trans (by decide))
  exact Nat.ModEq.cancel_left_of_coprime (by decide : (729:ℕ).Coprime 512) eqn

theorem test_phase {B : ℕ} (hit : Test B) : B%729=514 := by
  have e : exponent B ≠ 0 := by unfold exponent; omega
  apply entrance_phase hit.2.1
  change 3 ∣ donorMass B
  rw [← hit.2.2.2.2.1]
  exact dvd_mul_of_dvd_left (dvd_pow_self 3 e) (cofactor B)

def Remaining (extra : List ℕ) (B : ℕ) : Prop :=
  ThreeRowsTwoDonorPhysicalTest.Remaining extra B ∧ ¬Test B

instance (extra : List ℕ) (B : ℕ) : Decidable (Remaining extra B) := by
  unfold Remaining
  infer_instance

theorem collatz_of_remaining (extra : List ℕ)
    (cb : ∀ B, Remaining extra B → TriplingAgreementBelowWith rank ReachesOne B →
      (ReachesOne B ↔ ReachesOne (9*B-1))) :
    ∀ n>0, ∃ m : ℕ, collatzStep^[m] n=1 := by
  apply ThreeRowsTwoDonorPhysicalTest.collatz_of_remaining extra
  intro B prior below
  by_cases hit : Test B
  · have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
      (reachesOne_iff_shortcut x).trans
        ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut (shortcutStep x)).symm)
    exact test_paid hit ReachesOne hp below
  · exact cb B ⟨prior, hit⟩ below

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem strict19 : ThreeRowsTwoDonorPhysicalTest.Remaining [] B19 ∧ Test B19 ∧
    padicValNat 2 (56+72*(B19/288))=19 :=
  ⟨witness19.1, by decide +kernel, by decide +kernel⟩

theorem strict21 : ThreeRowsTwoDonorPhysicalTest.Remaining [] B21 ∧ Test B21 ∧
    padicValNat 2 (56+72*(B21/288))=21 :=
  ⟨witness21.1, by decide +kernel, by decide +kernel⟩

#print axioms row224_pay
#print axioms donor_prices
#print axioms collatz_of_remaining
#print axioms strict19
#print axioms strict21
end CollatzConjecture.Row224InverseTerminal
