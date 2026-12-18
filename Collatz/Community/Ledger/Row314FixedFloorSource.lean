import Collatz.Community.Ledger.Row314InitialArmTransfer
import Collatz.Community.Ledger.Row314FirstFloorCrossed
import Collatz.Community.Ledger.Row314PointContactSweep

/-!
# Fixed Floor contact payment and literal Source nonreachability (n-a214d70d2a)

With the exact original price `Row314PrepaidFrontier.old` and the least companion-five Floor
donor `WalletFirstOriginalFloor.first = 1460530` (unit stock, arms reaching one at shortcut
clocks 46 and 130, not own-one since `1460530 % 576 = 370`):

* `paidCrossed_old`: an unmarked own-one buyer `B = parent h` whose two arms reach one is
  `PaidCrossed old h` (third `Paid` disjunct, unequal physical clocks);
* `empty_local` / `not_stalled_of_reach`: if both arms of `c` reach one, the slope-zero empty
  `AffineHelperChain` gives literal `Local` at every source triple, so a marked `c` is not `Stalled`;
* `source_arms`: every literal `Row314ResidualBuyerRank.Source h` has a nonreaching arm;
* `source_ge`: with the landed sweep `Row314PointContactSweep`, every Source has `1280 ≤ h`;
* `open_steps_iff_no_source`: `(NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ h, ¬Source h`.
-/

namespace CollatzConjecture.Row314FixedFloorSource
open Row314CommonRank (parent)
open Row314PrepaidFrontier (old)
open WalletFirstOriginalFloor (first)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open AffineHelperChain (Chain)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Slope-zero empty helper chain: a physical unequal-clock meeting of the two arms of `c`
is a literal `Local` certificate at every source triple. -/
theorem empty_local (h j v c i k : ℕ) (pos : 0 < c)
    (e : shortcutStep^[i] c = shortcutStep^[k] (9 * c - 1)) :
    Row314FloorSourceJointFrontier.Local h j v c := by
  refine ⟨⟨⟨c, 0⟩, i, [], k⟩, 0, by simp [value], ⟨pos, dvd_zero _, dvd_zero _, rfl, ?_⟩, rfl, ?_⟩
  · show decide (endpoint ⟨c, 0⟩ i = endpoint (upper ⟨c, 0⟩) k) = true
    apply decide_eq_true
    show (⟨shortcutStep^[i] c, shortcutSlope i c * (0 / 2 ^ i)⟩ : Form) =
      ⟨shortcutStep^[k] (9 * c - 1), shortcutSlope k (9 * c - 1) * (9 * 0 / 2 ^ k)⟩
    simp only [e, Nat.zero_div, Nat.mul_zero]
  · intro g hg
    cases hg

/-- A marked point both of whose arms reach one is not `Stalled`. -/
theorem not_stalled_of_reach {extra : ℕ → Prop} {c : ℕ} (pos : 0 < c)
    (lower : ShortcutReachesOne c) (upper : ShortcutReachesOne (9 * c - 1))
    (mark : Row314NestedSiblingRule.Mark extra c) :
    ¬Row314FloorSourceJointFrontier.Stalled extra c := by
  rintro (⟨nm, _⟩ | ⟨_, h, j, v, _, noLocal⟩)
  · exact nm mark
  · obtain ⟨i, li⟩ := lower
    obtain ⟨k, lk⟩ := upper
    exact noLocal (empty_local h j v c i k pos (li.trans lk.symm))

theorem first_eq : first = 1460530 := by decide +kernel

/-- The fixed donor is not own-one, hence never marked. -/
theorem first_not_mark (extra : ℕ → Prop) : ¬Row314NestedSiblingRule.Mark extra first := by
  intro m
  have r : first % 576 = 82 := m.1.1
  rw [first_eq] at r
  exact absurd r (by decide)

/-- Fixed Floor contact payment at the exact original price. -/
theorem paidCrossed_old {h : ℕ} (own : parent h % 576 = 82)
    (unmarked : ¬Row314NestedSiblingRule.Mark Extra (parent h))
    (lower : ShortcutReachesOne (parent h)) (upper : ShortcutReachesOne (9 * parent h - 1)) :
    Row314PaidCrossed.PaidCrossed old h := by
  classical
  have hK : 0 < Row314CostedPointed.K := Nat.succ_pos _
  have oldFirst : old first = Row314CostedPointed.K * Row314BatchRetainedShield.stock first :=
    Row314CostlyTerminalLift.at_retained (first_not_mark Extra)
  have oldB : old (parent h) = Row314CostedPointed.K * Row314BatchRetainedShield.stock (parent h) :=
    Row314CostlyTerminalLift.at_retained unmarked
  have sB : 2 ^ 30 * parent h ≤ Row314BatchRetainedShield.stock (parent h) :=
    Row314InitialArmTransfer.stock_ge
      (Row314InitialArmTransfer.live_of_576 own (by unfold parent; omega))
      (by unfold parent; omega) own
  have small : first < 2 ^ 30 * parent h := by
    rw [first_eq]
    have a : (1460530 : ℕ) < 2 ^ 30 * 82 := by norm_num
    exact a.trans_le (Nat.mul_le_mul_left _ (by unfold parent; omega))
  have price : old first < old (parent h) := by
    rw [oldFirst, oldB, WalletGlobalMarkFailure.cheap]
    exact Nat.mul_lt_mul_of_pos_left (small.trans_le sB) hK
  obtain ⟨i, li⟩ := lower
  obtain ⟨j, rj⟩ := upper
  have fpos : 0 < first := by rw [first_eq]; decide
  have fmod : first % 9 = 1 := by rw [first_eq]
  exact Or.inl (Or.inr (Or.inr (Or.inl ⟨first, fpos, fmod, price,
    ⟨i, 46, li.trans WalletGlobalMarkFailure.left.symm⟩,
    ⟨j, 130, rj.trans WalletGlobalMarkFailure.right.symm⟩⟩)))

/-- Every literal residual `Source` has at least one physical arm that does not reach one. -/
theorem source_arms_shortcut {h : ℕ} (s : Row314ResidualBuyerRank.Source h) :
    ¬ShortcutReachesOne (parent h) ∨ ¬ShortcutReachesOne (9 * parent h - 1) := by
  classical
  by_contra! both
  have own := Row314CostedPointed.only_height_one s.callback
  by_cases mark : Row314NestedSiblingRule.Mark Extra (parent h)
  · exact not_stalled_of_reach (by unfold parent; omega) both.1 both.2 mark s.stalled
  · exact s.crossed (paidCrossed_old own.1 mark both.1 both.2)

theorem source_arms {h : ℕ} (s : Row314ResidualBuyerRank.Source h) :
    ¬ReachesOne (parent h) ∨ ¬ReachesOne (9 * parent h - 1) := by
  rcases source_arms_shortcut s with bad | bad
  · exact Or.inl (fun r => bad ((reachesOne_iff_shortcut _).mp r))
  · exact Or.inr (fun r => bad ((reachesOne_iff_shortcut _).mp r))

/-- With the landed sweep of both arms for `h < 1280`, no Source lies below 1280. -/
theorem source_ge {h : ℕ} (s : Row314ResidualBuyerRank.Source h) : 1280 ≤ h := by
  by_contra! small
  obtain ⟨i, _, li⟩ := Row314PointContactSweep.all_lower h small
  obtain ⟨j, _, lj⟩ := Row314PointContactSweep.all_upper h small
  rcases source_arms_shortcut s with bad | bad
  · exact bad ⟨i, li⟩
  · exact bad ⟨j, lj⟩

/-- Both official open steps hold exactly when the literal residual Source is empty. -/
theorem open_steps_iff_no_source :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ h, ¬Row314ResidualBuyerRank.Source h := by
  constructor
  · rintro ⟨hc, hd⟩ h s
    have r : ∀ n, 0 < n → ReachesOne n := fun n hn => collatz_of_open_steps hc hd n hn
    rcases source_arms s with bad | bad
    · exact bad (r _ (by unfold parent; omega))
    · exact bad (r _ (by unfold parent; omega))
  · intro none
    exact Row314ResidualBuyerRank.open_steps_iff.mpr (fun h s _ _ => (none h s).elim)

#print axioms empty_local
#print axioms paidCrossed_old
#print axioms source_arms
#print axioms source_ge
#print axioms open_steps_iff_no_source
end CollatzConjecture.Row314FixedFloorSource
