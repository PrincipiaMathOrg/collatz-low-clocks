import Collatz.Community.Ledger.Row314BatchFloorDoubling
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

namespace CollatzConjecture.Row314BatchFloorRay16

open Row314BatchFloorDoubling (M normal Covered)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314CommonRank (parent Below)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private normal_value from Collatz.Community.Ledger.Row314BatchFloorDoubling
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 2048

abbrev stride : ℕ := 729*2^322
abbrev u : ℕ := 2^97
def caller : Form := ⟨stride-3212087523182,stride⟩

private theorem lower_contact : endpoint caller 322 = endpoint (normal (M*(2^20*u))) 177 := by decide +kernel
private theorem upper_contact : endpoint (upper caller) 181 = endpoint (normal (M*(2^72*u))) 88 := by decide +kernel

theorem covered (z : ℕ) : Covered (value caller z) := by
  refine ⟨u*(z+1),52,(Nat.mul_pos (by decide) (by omega)),?_,Or.inl ⟨?_,?_⟩⟩
  · let a := M*2^70*(2^52*2^14*u)
    have base : a ≤ 2^30*caller.constant := by decide +kernel
    have step : a ≤ 2^30*caller.slope := by decide +kernel
    calc M*2^70*(2^52*2^14*(u*(z+1))) = a*z+a := by dsimp [a]; ring
         _ ≤ (2^30*caller.slope)*z+2^30*caller.constant := Nat.add_le_add (Nat.mul_le_mul_right z step) base
         _ = 2^30*value caller z := by unfold value; ring
  · refine ⟨322,177,?_⟩
    have eq := congrArg (fun f : Form => value f z) lower_contact
    rw [←endpoint_value caller 322 z (by decide +kernel),
        ←endpoint_value (normal (M*(2^20*u))) 177 z (by decide +kernel),
        normal_value (by decide)] at eq
    simpa only [Nat.mul_assoc] using eq
  · refine ⟨181,88,?_⟩
    have eq := congrArg (fun f : Form => value f z) upper_contact
    rw [←endpoint_value (upper caller) 181 z (by decide +kernel),
        ←endpoint_value (normal (M*(2^72*u))) 88 z (by decide +kernel),
        upper_value caller z (by decide),normal_value (by decide)] at eq
    simpa only [Nat.mul_assoc] using eq

theorem shield (z : ℕ) : Row314TwoFamilyIndependentFootprints.Shield (value caller z) := by
  apply Row314CarrySixShield.direct
  let a := (caller.constant-498764220562)/309237645312
  let s := caller.slope/309237645312
  have base : caller.constant=498764220562+309237645312*a := by decide +kernel
  have step : caller.slope=309237645312*s := by decide +kernel
  have eq : value caller z=498764220562+309237645312*(a+s*z) := by
    unfold value; rw [base,step]; ring
  rw [eq]
  exact Row314RepriceLower.DirectImages.ray16 _

private theorem address {m r : ℕ} (base : caller.constant%m=r) (step : caller.slope%m=0) (z : ℕ) :
    value caller z%m=r := by
  unfold value
  rw [Nat.add_mod,Nat.mul_mod,base,step]
  simp [←base]

theorem pay {extra P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (z : ℕ) :
    Below (Row314BatchShieldCrossed.cost extra) P (value caller z) → Q P (value caller z) :=
  Row314BatchFloorDoubling.pay (m:=262144) (r:=133266) inv (by decide +kernel)
    (address (by decide) (by decide) z) (address (by decide) (by decide) z) (covered z)

/-- Both the general dyadic transfer and the physical ray use the successor's own induction hypothesis. -/
def Cut (b : ℕ) : Prop :=
    b%576=82 ∧ Covered b ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ b%m=r

theorem successor_pay {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {b : ℕ}
    (hit : Cut b) : Below Row314CrossedFloorBatchCriterion.weight P b → Q P b := by
  obtain ⟨one,covered,m,r,reg,addr⟩ := hit
  exact Row314BatchFloorDoubling.pay inv reg addr one covered

theorem ray_cut (z : ℕ) : Cut (value caller z) := by
  exact ⟨address (by decide) (by decide) z,covered z,262144,133266,by decide,
    address (by decide) (by decide) z⟩

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Row314CommonRank.Guard h → Callback h →
    ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Cut (parent h) →
    Below Row314CrossedFloorBatchCriterion.weight P (parent h) → Q P (parent h)

theorem open_steps_iff_remaining : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  rw [Row314CrossedFloorBatchCriterion.open_steps_iff]
  constructor
  · exact fun old h g cb np ns _ below => old h g cb np ns below
  intro rest h g cb np ns below
  by_cases hit : Cut (parent h)
  · exact successor_pay invariant hit below
  exact rest h g cb np ns hit below

#print axioms covered
#print axioms shield
#print axioms ray_cut
#print axioms pay
#print axioms successor_pay
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314BatchFloorRay16
