import Collatz.Community.Ledger.WalletRegisteredPortGraph
import Collatz.Community.Ledger.WalletFivePolePurchases
namespace CollatzConjecture.WalletElevenPhysicalTariff
open WalletElevenEndpoint (buyer first second)
open TriplingNineStackedThree (Bottom)
open ThreeRow224Price (Live)
open private off_price cap from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
theorem low_off_bottom {d : ℕ} (off : ¬Bottom d) : d ≤ ThreeRow303Closed.weight d := by
  classical
  have wpos (t : ℕ) : 0<TriplingNineStackedThree.weight t := by
    unfold TriplingNineStackedThree.weight;split <;> decide
  have low : d ≤ TriplingNineStackedThree.rank d := by
    unfold TriplingNineStackedThree.rank;split
    · exact Nat.le_mul_of_pos_left _ (wpos _)
    · exact (Nat.le_mul_of_pos_left d (by decide : 0<152)).trans (Nat.le_mul_of_pos_left _ (wpos _))
  have sc : 0<cap := by decide +kernel
  have fac : 0<ThreeLowPairRank.factor ThreeRow303Closed.budget d := by
    unfold ThreeLowPairRank.factor
    have p : 0<ThreeLowPairRank.step ThreeRow303Closed.budget := Nat.succ_pos _
    split_ifs <;> positivity
  change d≤ThreeLowPairRank.factor _ d * ThreeHeightSixRank.W d
  rw [off_price d off]
  exact low.trans ((Nat.le_mul_of_pos_left _ sc).trans (Nat.le_mul_of_pos_left _ fac))

theorem obstruction {B d L C : ℕ} {fee : ℕ→ℕ} (pos : 0<C) (capfee : fee B≤C)
    (live : Live B) (row : B%288=82) (off : ¬Bottom d) (cost : B<L^4*d) :
    ThreeRow314Price.weight L fee C B < ThreeRow314Price.weight L fee C d := by
  classical
  have no : ¬Live d := fun v=> off (v.2.elim Or.inl (fun h=>Or.inr (Or.inr h)))
  rw [ThreeRow314Price.at_open314 live row,ThreeRow314Price.at_protected (fun h=>no h.1)]
  unfold Row224FourHeights.weight ThreeRow224Price.W
  rw [ite_eq_right no]
  exact (Nat.mul_le_mul_right _ capfee).trans_lt (Nat.mul_lt_mul_of_pos_left
    (cost.trans_le (Nat.mul_le_mul_left _ (low_off_bottom off))) pos)

theorem live (t : ℕ) : Live (buyer t) := by
  rw [WalletElevenEndpoint.physical]
  apply live_of_guard
  rintro (bad|bad|⟨g,w,eq,_⟩)
  · omega
  · omega
  · obtain ⟨z,hz⟩ : (1024:ℕ) ∣ 4^(g+11) := by
      exact dvd_trans (by decide : (1024:ℕ) ∣ 4^11) (Nat.pow_dvd_pow 4 (by omega))
    rw [hz,Nat.mul_assoc] at eq
    unfold Row314SeedContraction.parent at eq
    omega

theorem both (t : ℕ) {L C : ℕ} {fee : ℕ→ℕ} (pos : 0<C) (capfee : fee (buyer t)≤C)
    (large : 3≤L) :
    ThreeRow314Price.weight L fee C (buyer t) < ThreeRow314Price.weight L fee C (first t) ∧
    ThreeRow314Price.weight L fee C (buyer t) < ThreeRow314Price.weight L fee C (second t) := by
  have pow : 81≤L^4 := Nat.pow_le_pow_left large 4
  constructor <;> apply obstruction pos capfee (live t) (by unfold buyer;omega)
  · unfold Bottom first;omega
  · exact (show buyer t<81*first t by unfold buyer first;omega).trans_le (Nat.mul_le_mul_right _ pow)
  · unfold Bottom second;omega
  · exact (show buyer t<81*second t by unfold buyer second;omega).trans_le (Nat.mul_le_mul_right _ pow)
#print axioms obstruction
#print axioms both
end CollatzConjecture.WalletElevenPhysicalTariff

namespace CollatzConjecture.WalletElevenOriginalTariff
open WalletElevenEndpoint (buyer first second)
open OriginalMarkedOwner (Mark)
open Row314CostedPointed (K)
open Row314PrepaidFrontier (old)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
set_option exponentiation.threshold 2048
private theorem retained {x : ℕ} (no : x%576≠82) : old x=K*OriginalMarkedOwner.tariff x := by
  classical
  have nm : ¬Mark Extra x := fun h=>no h.1.1
  exact Row314CostlyTerminalLift.at_retained nm

theorem both (t : ℕ) : old (buyer t)<old (first t) ∧ old (buyer t)<old (second t) := by
  rw [retained (x:=buyer t) (by unfold buyer;omega),retained (x:=first t) (by unfold first;omega),
    retained (x:=second t) (by unfold second;omega)]
  have result : OriginalMarkedOwner.tariff (buyer t)<OriginalMarkedOwner.tariff (first t) ∧ OriginalMarkedOwner.tariff (buyer t)<OriginalMarkedOwner.tariff (second t) :=
    WalletElevenPhysicalTariff.both t (by decide +kernel)
      (tariff.bounded (buyer t)) (by decide +kernel)
  exact ⟨Nat.mul_lt_mul_of_pos_left result.1 (Nat.succ_pos _),
    Nat.mul_lt_mul_of_pos_left result.2 (Nat.succ_pos _)⟩
#print axioms both
end CollatzConjecture.WalletElevenOriginalTariff
