import Collatz.Community.Ledger.Row314D22Shield
import Collatz.Community.Ledger.Row314D22NoFloor
import Collatz.Community.Ledger.Row314TwoDonorCuts
import Collatz.Community.Ledger.Row314RebookedCrossedCells1533Fees
import Collatz.Community.Ledger.AffineHelperChain
import Collatz.Community.Ledger.Row314BuyerBought

namespace CollatzConjecture.Row314D22AtCaller

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (Form value)
open Row314TariffBottom (parent Goal)
open Row314D22Shield (e b)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open AffineHelperChain (Chain)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private found from Collatz.Community.Ledger.Row314JointInteriorCore

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

private noncomputable abbrev W := Row314MiddleRaise.weight

private theorem b_min (F : ℕ→Prop) (L u : ℕ) : 2^65*b u ≤ W F L (b u) := by
  have five : b u%2304=2098 :=
    mod_val ⟨528926807602,1855425871872⟩ u _ _ (by decide) (by decide)
  have phase : b u%9437184=955954 :=
    mod_val ⟨528926807602,1855425871872⟩ u _ _ (by decide) (by decide)
  have nr : ¬Row314OwnThreeFourFive.Raised (b u) := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  have noFloor : ¬Row314StratifiedPrice.Floor LowDonors (b u) := Row314D22NoFloor.no_floor u
  have live : Live (b u) := by
    have eq : b u=2098+2304*(b u/2304) := by omega
    rw [eq]
    exact Original54CrossedRank.h2live _
  change 2^65*b u ≤ ThreeRow314Price.weight L (Row314MiddleRaise.price F) _ (b u)
  rw [ThreeRow314Price.at_open314 live (by omega)]
  apply Nat.mul_le_mul_right
  calc
    2^65 ≤ Row314StratifiedPrice.price LowDonors Donors grade (b u) :=
      Row314RebookedCrossedCells1533Fees.stratified_ge grade five nr noFloor
    _ = Row314FlexiblePrice.price Shield LowDonors Donors grade (b u) :=
      (Row314FlexiblePrice.at_not_one grade (by omega)).symm
    _ = Row314MiddleRaise.old (b u) := (Row314TwoFamilyPrice.off_six grade (by omega)).symm
    _ ≤ _ := Row314MiddleRaise.old_le F _


private abbrev rs := Row314JointInterior.b41472_18610

private def receipt (i : Fin 4) : Row314FootInterior.Receipt :=
  rs[i.val]'(by simpa [rs, Row314JointInterior.b41472_18610] using i.isLt)

private def c (i : Fin 4) : Form :=
  let f := (receipt i).gate.form
  ⟨f.constant+621*f.slope, 2187*f.slope⟩

private theorem c_value (i : Fin 4) (u : ℕ) :
    value (c i) u = value (receipt i).gate.form (621+2187*u) := by
  unfold c value
  ring

private theorem c_ready (i : Fin 4) (u : ℕ) : 0 < value (c i) u ∧ value (c i) u%9=1 := by
  obtain ⟨pos,phase,flat⟩ := (by decide +kernel : ∀ i : Fin 4,
    0 < (c i).constant ∧ (c i).constant%9=1 ∧ (c i).slope%9=0) i
  refine ⟨?_, mod_val (c i) u _ _ phase flat⟩
  unfold value
  omega

private theorem c_fee (F : ℕ→Prop) (L : ℕ) (i : Fin 4) (u : ℕ) :
    W F L (value (c i) u) = value (c i) u := by
  obtain ⟨a,d,n,flat⟩ := (by decide +kernel : ∀ i : Fin 4,
    (c i).constant%2304=2098 ∧ (c i).slope%2304=0 ∧
    (c i).constant%9437184≠6010930 ∧ (c i).slope%9437184=0) i
  let y := value (c i) u
  have five : y%2304=2098 := mod_val (c i) u _ _ a d
  have phase : y%9437184=(c i).constant%9437184 := mod_val (c i) u _ _ rfl flat
  have nr : ¬Row314OwnThreeFourFive.Raised y := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  have live : Live y := by
    have eq : y=2098+2304*(y/2304) := by omega
    rw [eq]
    exact Original54CrossedRank.h2live _
  have low : LowDonors y := by
    let r := receipt i
    have member : r ∈ rs :=
      List.getElem_mem (by simpa [rs, Row314JointInterior.b41472_18610] using i.isLt)
    change LowDonors (value (c i) u)
    rw [c_value]
    exact Or.inr (Or.inl (found Row314JointInterior.PathData.b41472_18610Path member (621+2187*u)))
  change ThreeRow314Price.weight L (Row314MiddleRaise.price F) _ y = y
  rw [ThreeRow314Price.at_open314 live (by omega),Row314MiddleRaise.at_floor (Or.inl low),
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega),Row314StratifiedPrice.of_A grade five nr low,Nat.one_mul]

private theorem c_cheap (F : ℕ→Prop) (L : ℕ) (i : Fin 4) (u : ℕ) :
    W F L (value (c i) u) < W F L (b u) := by
  rw [c_fee]
  apply lt_of_lt_of_le _ (b_min F L u)
  have ⟨a,d⟩ := (by decide +kernel : ∀ i : Fin 4,
    (c i).constant < 2^65*528926807602 ∧ (c i).slope ≤ 2^65*1855425871872) i
  unfold value b
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right _ d)

private theorem e_ready (u : ℕ) : 0 < e u ∧ e u%9=1 := by
  have one := Row314D22Shield.e_phase u
  exact ⟨by unfold e; omega, by omega⟩

private theorem e_cheap (F : ℕ→Prop) (L u : ℕ) : W F L (e u) < W F L (b u) := by
  change Row314MiddleRaise.weight F L (e u) < Row314MiddleRaise.weight F L (b u)
  rw [Row314TwoDonorCuts.h1_weight F L _ (Row314D22Shield.e_phase u) (Row314D22Shield.e_shield u)]
  apply lt_of_lt_of_le _ (b_min F L u)
  unfold e b
  norm_num
  omega

/-- The original row 22 path with the checked D22 passage expanded into its
four unit cost Interior receipts. E22 is the final helper. -/
def chart : Chain :=
  ⟨⟨528926807602,1855425871872⟩,30,
    [⟨c 0,false,16,21⟩,⟨c 1,true,33,27⟩,
     ⟨c 2,false,25,28⟩,⟨c 3,true,30,30⟩,
     ⟨⟨282412824274,990677827584⟩,false,20,22⟩],34⟩

theorem chart_valid : chart.Valid := by decide +kernel

def index (u : ℕ) := 1836551415+6442450944*u

theorem caller_eq (u : ℕ) : parent (index u) = b u := by
  unfold parent index b
  omega

/-- All five comparisons are spent directly from the original caller. -/
theorem row22_pay {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (F : ℕ→Prop) (L u : ℕ) (below : TriplingAgreementBelowWith (W F L) P (b u)) :
    Q P (b u) := by
  apply AffineHelperChain.Chain.pay inv chart_valid u _ below
  intro h mem
  simp only [chart,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact ⟨(c_ready 0 u).1,(c_ready 0 u).2,c_cheap F L 0 u⟩
  · exact ⟨(c_ready 1 u).1,(c_ready 1 u).2,c_cheap F L 1 u⟩
  · exact ⟨(c_ready 2 u).1,(c_ready 2 u).2,c_cheap F L 2 u⟩
  · exact ⟨(c_ready 3 u).1,(c_ready 3 u).2,c_cheap F L 3 u⟩
  · exact ⟨(e_ready u).1,(e_ready u).2,e_cheap F L u⟩

theorem buyer_paid {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ) :
    Goal (Row314BuyerFootprints.weight L) P (index u) := by
  unfold Goal
  rw [caller_eq u]
  exact row22_pay inv (Row314BuyerFootprints.Allowed L) L u

theorem middle_paid {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ) :
    Goal (Row314MiddleFootprints.weight L) P (index u) := by
  unfold Goal
  rw [caller_eq u]
  exact row22_pay inv Row314MiddleFootprints.Allowed L u

def Cut (h : ℕ) : Prop := ∃ u, h = index u

def Remaining (L : ℕ) (P : ℕ→Prop) : Prop :=
  ∀ h, Row314BuyerFootprints.Explicit L h →
    ¬Row314CommonRank.Paid (Row314BuyerFootprints.weight L) h →
    ¬Row314TwoDonorCuts.Cut h → ¬Row314BuyerCrossedShield.BoughtE h → ¬Cut h →
    Goal (Row314BuyerFootprints.weight L) P h

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne := by
  apply (Row314TwoDonorCuts.open_steps_iff_buyer_remaining big).trans
  constructor
  · intro old h ex paid ordinary _ _
    exact old h ex paid ordinary
  intro rest h ex paid ordinary
  by_cases row22 : Cut h
  · obtain ⟨u,rfl⟩ := row22
    exact buyer_paid invariant L u
  by_cases crossed : Row314BuyerCrossedShield.BoughtE h
  · exact Original54CrossedRank.buy invariant
      (Row314BuyerCrossedShield.swapped_of_bought (Row314BuyerFootprints.Allowed L) L
        (Row314TariffBottom.ceiling Row314FootRank.high) crossed)
  exact rest h ex paid ordinary crossed row22

#print axioms chart_valid
#print axioms buyer_paid
#print axioms middle_paid
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314D22AtCaller
