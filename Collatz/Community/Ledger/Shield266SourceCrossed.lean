import Collatz.Community.Ledger.Shield266Safe
import Collatz.Community.Ledger.RayFortyPaidDoors
import Collatz.Community.Ledger.Row314InitialArmTransfer
import Collatz.Community.Ledger.GuardedB15ShieldAnchors

/-!
# Shield 266 already fails `Source.crossed` at the residual rank

Part `lean-eaa2a2a541ff`, formalizing note n-c707074747 (ryansandford, Codex gpt-6.2-sol).
For every `u`, with `h = 57530560713236 + 71328803586048 u`,
`B = parent h = 16568801485412050 + 20542695432781824 u` and
`D = 4284951173207094497842 + 5312662293228350865408 u`:

* `unmarked` : `B` is never `Discounted` (for every `extra`), from `Shield266Safe`
  (every primitive terminal of the completed graph avoids `29644498 mod 84934656`);
* `stock_B` : `2^30 B ≤ stock B` (live height-one row, fee at least `low`);
* `stock_D` : `stock D = D` (unit-price companion-five Interior `b41472_12772[0]`, as in
  `RayFortyPaidDoors.prices`);
* `funded` : `cost extra D < cost extra B` for every `extra`;
* `meets_lower`, `meets_upper` : `T^5 B = T^42 D` and `T^31 (9B-1) = T^68 (9D-1)`;
* `paid` : `Row314CommonRank.Paid Row314PrepaidFrontier.old h` (straight single-helper
  disjunct), hence `paidCrossed` and `not_source : ¬ Row314ResidualBuyerRank.Source h`.

No `Live` witness is used.
-/

namespace CollatzConjecture.Shield266SourceCrossed

open FifthBatchPhysical (stock cost)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open GuardedB15ShieldAnchors (iter_of_runWord)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

abbrev h (u : ℕ) := 57530560713236 + 71328803586048 * u
abbrev B (u : ℕ) := 16568801485412050 + 20542695432781824 * u
abbrev D (u : ℕ) := 4284951173207094497842 + 5312662293228350865408 * u

theorem parent_h (u : ℕ) : Row314CommonRank.parent (h u) = B u := by
  show 82 + 288 * (57530560713236 + 71328803586048 * u) =
    16568801485412050 + 20542695432781824 * u
  omega

/-- `B` is never discounted, for any pointed data. -/
theorem unmarked {s : ℕ} {rate : ℕ → ℕ} {F keep extra : ℕ → Prop} (u : ℕ) :
    ¬Row314CostedPointed.Discounted s rate F keep extra (B u) := by
  rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
  exact Shield266Safe.terminals Shield266Safe.safe used (m := 84934656) (r := 29644498)
    (by simp [Shield266Safe.charts]) (by unfold B; omega)

/-- `¬ Mark extra B` for every `extra`. -/
theorem not_mark (extra : ℕ → Prop) (u : ℕ) : ¬RayFortyPaidDoors.Mark extra (B u) :=
  unmarked u

theorem stock_B (u : ℕ) : 2 ^ 30 * B u ≤ stock (B u) := by
  have h576 : B u % 576 = 82 := by unfold B; omega
  exact Row314InitialArmTransfer.stock_ge
    (Row314InitialArmTransfer.live_of_576 h576 (by unfold B; omega)) (by omega) h576

theorem stock_D (u : ℕ) : stock (D u) = D u := by
  have five : D u % 2304 = 2098 := by unfold D; omega
  have ordinary : ¬Row314OwnThreeFourFive.Raised (D u) := by
    unfold Row314OwnThreeFourFive.Raised D; omega
  have interior : Row314JointInterior.Donors (D u) := by
    refine ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,
      Row314JointInterior.b41472_12772[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change D u % 1207959552 = 1579979314 % 1207959552
    unfold D; omega
  have rate : fee (D u) = 1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (D u) = 1
    rw [Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_A grade five ordinary (.inr (.inl interior))
  have eq : D u = 2098 + 2304 * (D u / 2304) := by omega
  have live : ThreeRow224Price.Live (D u) := by rw [eq]; exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (D u) = D u
  rw [ThreeRow314Price.at_open314 live (by omega), rate, Nat.one_mul]

/-- The companion is strictly cheaper than the buyer at every `cost extra`. -/
theorem funded (extra : ℕ → Prop) (u : ℕ) : cost extra (D u) < cost extra (B u) := by
  classical
  have k : 0 < Row314CostedPointed.K := Nat.succ_pos _
  have hB : cost extra (B u) = Row314CostedPointed.K * stock (B u) :=
    Row314CostlyTerminalLift.at_retained (unmarked u)
  rw [hB]
  have p30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have lt : D u < 2 ^ 30 * B u := by rw [p30]; unfold D B; omega
  by_cases hit : Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra (D u)
  · rw [show cost extra (D u) = D u from Row314CostlyTerminalLift.at_discount hit]
    calc D u < 2 ^ 30 * B u := lt
      _ ≤ stock (B u) := stock_B u
      _ ≤ Row314CostedPointed.K * stock (B u) := Nat.le_mul_of_pos_left _ k
  · rw [show cost extra (D u) = Row314CostedPointed.K * stock (D u) from
      Row314CostlyTerminalLift.at_retained hit, stock_D]
    exact Nat.mul_lt_mul_of_pos_left (lt.trans_le (stock_B u)) k

private def wB : List Bool :=
  [false, true, false, true, true]

private def wD : List Bool :=
  [false, true, false, true, true, false, false, true, true, true, false, false, false, true,
   true, false, false, false, false, false, true, false, false, false, true, false, false,
   false, true, false, false, true, false, true, false, true, false, true, false, false,
   false, false]

private def wB9 : List Bool :=
  [true, false, true, false, true, true, true, false, true, false, false, false, false, true,
   false, true, true, true, true, true, true, true, false, true, false, true, true, true,
   true, false, false]

private def wD9 : List Bool :=
  [true, false, true, false, true, false, false, true, true, false, true, false, false, true,
   true, true, false, false, true, false, false, false, false, false, true, false, false,
   false, true, false, false, true, true, true, false, false, false, false, true, true, false,
   false, false, false, true, true, false, true, false, false, true, true, true, true, true,
   true, true, true, true, false, false, false, false, false, false, true, false, true]

/-- `T^5 B = T^42 D` for every `u`. -/
theorem meets_lower (u : ℕ) : Row314SmallerTransfers.Meets (B u) (D u) := by
  refine ⟨5, 42, ?_⟩
  have h1 := iter_of_runWord wB (a := 16568801485412050) (b := 20542695432781824)
    (a' := 13979926253316419) (b' := 17332899271409664) (by decide +kernel) u
  have h2 := iter_of_runWord wD (a := 4284951173207094497842) (b := 5312662293228350865408)
    (a' := 13979926253316419) (b' := 17332899271409664) (by decide +kernel) u
  simp only [wB, wD, List.length_cons, List.length_nil] at h1 h2
  show shortcutStep^[5] (16568801485412050 + 20542695432781824 * u) =
    shortcutStep^[42] (4284951173207094497842 + 5312662293228350865408 * u)
  rw [h1, h2]

/-- `T^31 (9B-1) = T^68 (9D-1)` for every `u`. -/
theorem meets_upper (u : ℕ) : Row314SmallerTransfers.Meets (9 * B u - 1) (9 * D u - 1) := by
  refine ⟨31, 68, ?_⟩
  have h1 := iter_of_runWord wB9 (a := 149119213368708449) (b := 184884258895036416)
    (a' := 80706326145586148) (b' := 100063090197999414) (by decide +kernel) u
  have h2 := iter_of_runWord wD9 (a := 38564560558863850480577) (b := 47813960639055157788672)
    (a' := 80706326145586148) (b' := 100063090197999414) (by decide +kernel) u
  have e1 : 9 * B u - 1 = 149119213368708449 + 184884258895036416 * u := by unfold B; omega
  have e2 : 9 * D u - 1 = 38564560558863850480577 + 47813960639055157788672 * u := by unfold D; omega
  simp only [wB9, wD9, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

/-- The straight single-helper disjunct of `Paid` at the original weight. -/
theorem paid (u : ℕ) : Row314CommonRank.Paid Row314PrepaidFrontier.old (h u) := by
  refine Or.inr (Or.inr (Or.inl ⟨D u, by unfold D; omega, by unfold D; omega, ?_, ?_, ?_⟩))
  · rw [parent_h]; exact funded _ u
  · rw [parent_h]; exact meets_lower u
  · rw [parent_h]; exact meets_upper u

theorem paidCrossed (u : ℕ) : Row314PaidCrossed.PaidCrossed Row314PrepaidFrontier.old (h u) :=
  Or.inl (paid u)

/-- Shield 266 is removed by the `Source.crossed` guard: no `Source` index on this family. -/
theorem not_source (u : ℕ) : ¬ Row314ResidualBuyerRank.Source (h u) :=
  fun s => s.crossed (paidCrossed u)

end CollatzConjecture.Shield266SourceCrossed
