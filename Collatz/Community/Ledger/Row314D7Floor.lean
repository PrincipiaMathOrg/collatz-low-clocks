import Collatz.Community.Ledger.Row314D7AtCaller
import Collatz.Community.Ledger.Row314D7Rank
import Collatz.Community.Ledger.Row314D7Full
import Collatz.Community.Ledger.Row314ShieldFloorCuts
import Collatz.Community.Ledger.Row314ShieldFloorDiscount
import Collatz.Community.Ledger.Row314ShieldOutsideAtMiddle

/-!
# Row 7 on the Shield-conditioned Floor

Extend the checked D7Shield, D7Rank, D7AtCaller and D7Full work of
@ryansandford (n-962c672f88) to Row314ShieldFloorCuts.open_steps_iff_suite.
The raw two-helper receipt of @michaelcole needs the restricted helper
phase and a Shield buyer. The inline five-receipt proof covers t = 12 + 16u
without a caller membership hypothesis. Both spend the strict induction
hypothesis at their own buyer, each at its declared rank.

An explicit caller need not be unpaid. We keep both Paid and Swapped tests
in the final residual statement and prove inclusion into the old residual.
-/
set_option maxHeartbeats 15000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.Row314D7Floor

open Row314D7Shield (d e Added Splus)
open Row314ConditionalInterior (Transition)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeHeightSixGateCertificates (Form value)

/-- Exact raw definition, with the lower endpoint as in the request. -/
theorem splus_iff (x : ℕ) :
    Splus x ↔ Shield x ∨ (∃ u, x=7446431890+26121388032*u) ∨
      (∃ t, t%256=156 ∧ 412≤t ∧ (x=161938+248832*t ∨ x=91090+139968*t)) := by
  unfold Splus
  exact or_congr Iff.rfl Row314D7Shield.added_iff

/-- Include the reverse direction of the checked uniqueness result.
The first receipt is actually realized for every u. -/
theorem d_transition_iff {u y : ℕ} : Transition (d u) y ↔ y=e u := by
  refine ⟨Row314D7Shield.d_transition,?_⟩
  rintro rfl
  let rs := Row314JointInterior.b13824_10930
  have anyGate : rs.any (fun r => decide (r.gate.form = (⟨6249682,2239488⟩ : Form))) = true :=
    by decide +kernel
  obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp anyGate
  have form := of_decide_eq_true hit
  refine ⟨Row314D7Shield.e_phase u,_,_,.p13824_10930,r,mem,23+16*u,?_,?_⟩
  · change 102680722+63700992*u=11110546+3981312*(23+16*u)
    omega
  · rw [form]
    change 57757906+35831808*u=6249682+2239488*(23+16*u)
    omega

theorem no_second_step {u y z : ℕ} (first : Transition (d u) y) : ¬Transition y z := by
  rw [d_transition_iff.mp first]
  exact Row314D7Shield.e_terminal u z

#print axioms d_transition_iff
end CollatzConjecture.Row314D7Floor

namespace CollatzConjecture.Row314D7Floor

open Row314TariffBottom (parent)

theorem full_cut_iff_mod {h : ℕ} :
    Row314D7Full.Cut h ↔ h % 1048576 = 829082 := by
  constructor
  · rintro ⟨u, rfl⟩
    unfold Row314D7Full.index
    omega
  · intro phase
    refine ⟨h / 1048576, ?_⟩
    unfold Row314D7Full.index
    omega

theorem at_caller_cut_subset_full {h : ℕ} (hit : Row314D7AtCaller.Cut h) :
    Row314D7Full.Cut h := by
  obtain ⟨u, rfl⟩ := hit
  refine ⟨25 + 16*u, ?_⟩
  unfold Row314D7AtCaller.index Row314D7Full.index
  omega

theorem at_caller_cut_subset {h : ℕ} (hit : Row314D7AtCaller.Cut h) :
    Row314D7Full.Cut h ∨ Row314D22AtCaller.Cut h :=
  Or.inl (at_caller_cut_subset_full hit)

theorem rank_cut_subset {h : ℕ} (hit : Row314D7Rank.Cut h) :
    Row314D7Full.Cut h ∨ Row314D22AtCaller.Cut h := by
  rcases hit with row22 | ⟨u, caller, _⟩
  · exact Or.inr row22
  · apply at_caller_cut_subset
    refine ⟨u, ?_⟩
    have same : parent h = parent (Row314D7AtCaller.index u) := by
      rw [Row314D7AtCaller.caller_eq]
      exact caller
    unfold parent at same
    omega

theorem raw_b7_cut {h t : ℕ} (phase : t % 256 = 156) (big : 412 ≤ t)
    (caller : parent h = TwoHelperBook.B 7 t) : Row314D7Full.Cut h := by
  change 82 + 288*h = 12283282 + 18874368*t at caller
  have tEq : t = 412 + 256*((t - 412)/256) := by omega
  refine ⟨25 + 16*((t - 412)/256), ?_⟩
  unfold Row314D7Full.index
  omega

end CollatzConjecture.Row314D7Floor

namespace CollatzConjecture.Row314D7Floor

open Row314D7Full (b chart chart_valid caller_eq)
open Row314LocalizedFootprints (LowDonors)
open Row314ShieldFloor (joint joint_mono)
open Row314ShieldFloorCuts (low_same)
open Row314TariffBottom (Goal)
open ThreeHeightSixGateCertificates (value)
open private c c_ready c_cheap rs slot_lt ticket from Collatz.Community.Ledger.Row314D7Full
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private theorem full_low (i : Fin 5) (u : ℕ) : LowDonors (value (c i) u) := by
  let r := ticket i
  have member : r ∈ rs := List.getElem_mem (slot_lt i)
  obtain ⟨base, period⟩ := (by decide +kernel : ∀ j : Fin 5,
    (c j).constant % (ticket j).gate.form.slope =
      (ticket j).gate.form.constant % (ticket j).gate.form.slope ∧
    (c j).slope % (ticket j).gate.form.slope = 0) i
  exact Or.inr (Or.inl ⟨rs, Row314JointInterior.PathData.b13824_10930Path, r, member,
    mod_val (c i) u _ _ base period⟩)

private theorem full_order (L : ℕ) (i : Fin 5) (u : ℕ) :
    0 < value (c i) u ∧ value (c i) u % 9 = 1 ∧
      joint L (value (c i) u) < joint L (b u) := by
  obtain ⟨pos, phase⟩ := c_ready i u
  refine ⟨pos, phase, ?_⟩
  rw [low_same (full_low i u) L]
  exact Nat.lt_of_lt_of_le (c_cheap Row314MiddleFootprints.Allowed L i u) (joint_mono L (b u))

/-- Replay @ryansandford's five-helper chart (`Row314D7Full`, note
`n-962c672f88`) on the joint Shield Floor for every `t = 12 + 16*u`.
The five Interior donors retain their weights by `low_same`, and `joint_mono`
preserves the strict comparisons to the caller. -/
theorem full_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ}
    (cut : Row314D7Full.Cut h) : Goal (joint L) P h := by
  obtain ⟨u, rfl⟩ := cut
  unfold Goal
  rw [caller_eq u]
  intro below
  apply AffineHelperChain.Chain.pay inv chart_valid u _ below
  intro hop member
  simp only [chart, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact full_order L 0 u
  · exact full_order L 1 u
  · exact full_order L 2 u
  · exact full_order L 3 u
  · exact full_order L 4 u

end CollatzConjecture.Row314D7Floor

namespace CollatzConjecture.Row314D7Floor

open ThreeLowPairRank (Q)
open Row314D7Rank (b)
open Row314D7Shield (Added d e)
open Row314FootRank (low)
open Row314TwoFamilyIndependentFootprints (Shield)

/-- Replay the row 7 two-helper purchase at the enlarged Shield Floor weight. -/
theorem discount_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L u : ℕ) (callerShield : Shield (b u))
    (below : TriplingAgreementBelowWith (Row314ShieldFloorDiscount.weight Added L) P (b u)) :
    Q P (b u) := by
  have bOne : b u % 576 = 82 := by unfold b; omega
  have dOne := Row314D7Shield.d_phase u
  have eOne := Row314D7Shield.e_phase u
  have dAdded : Added (d u) := Or.inr ⟨u, Or.inl rfl⟩
  have eAdded : Added (e u) := Or.inr ⟨u, Or.inr rfl⟩
  have bCost := Row314ShieldFloorDiscount.one_weight (A := Added) L bOne (Or.inl callerShield)
  have dCost := Row314ShieldFloorDiscount.one_weight (A := Added) L dOne (Or.inr dAdded)
  have eCost := Row314ShieldFloorDiscount.one_weight (A := Added) L eOne (Or.inr eAdded)
  have contacts := TwoHelperBook.contacts 7 (412 + 256 * u)
  have bAlign : TwoHelperBook.B 7 (412 + 256 * u) = b u := by
    change 12283282 + 18874368 * (412 + 256 * u) = 7788522898 + 4831838208 * u
    omega
  have dAlign : TwoHelperBook.D 7 (412 + 256 * u) = d u := by
    change 161938 + 248832 * (412 + 256 * u) = 102680722 + 63700992 * u
    omega
  have eAlign : TwoHelperBook.E 7 (412 + 256 * u) = e u := by
    change 91090 + 139968 * (412 + 256 * u) = 57757906 + 35831808 * u
    omega
  rw [bAlign, dAlign, eAlign] at contacts
  apply TwoHelperPath.buy inv contacts (by unfold d; omega) (by omega)
    (by unfold e; omega) (by omega) _ below
  rw [dCost, eCost, bCost]
  exact max_lt_iff.mpr ⟨Nat.mul_lt_mul_of_pos_left (by unfold d b; omega) (by decide),
    Nat.mul_lt_mul_of_pos_left (by unfold e b; omega) (by decide)⟩

/-- The same payment stated with the original row 7 parameter. -/
theorem discount_goal_raw {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L t : ℕ) (rem : t % 256 = 156) (large : 412 ≤ t)
    (callerShield : Shield (12283282 + 18874368 * t))
    (below : TriplingAgreementBelowWith (Row314ShieldFloorDiscount.weight Added L) P
      (12283282 + 18874368 * t)) : Q P (12283282 + 18874368 * t) := by
  have tEq : t = 412 + 256 * ((t - 412) / 256) := by omega
  have bAlign : 12283282 + 18874368 * t = b ((t - 412) / 256) := by
    unfold b
    omega
  rw [bAlign] at callerShield below ⊢
  exact discount_goal inv L ((t - 412) / 256) callerShield below

end CollatzConjecture.Row314D7Floor

namespace CollatzConjecture.Row314D7Floor

open Row314TariffBottom (Purchases)
open Row314TwoFamilyIndependentFootprints (Shield)

set_option maxRecDepth 15000
set_option exponentiation.threshold 2048

theorem interior_menu (L : ℕ) :
    Row314ConditionalInterior.Menu Row314D7Shield.Splus
      (Row314ShieldFloorDiscount.weight Row314D7Shield.Added L) :=
  Row314ShieldFloorDiscount.interior_menu (A := Row314D7Shield.Added) L
    (fun _ hit => Row314D7Shield.added_phase hit)
    (fun _ _ hit step => Row314D7Shield.closed hit step)

/-- Replay every purchase at the D7 discount, with the original `Extra` predicate. -/
theorem lift_purchases {L : ℕ} {K Extra P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Purchases (Row314ShieldFloor.joint L) Shield K Extra P) :
    Purchases (Row314ShieldFloorDiscount.weight Row314D7Shield.Added L)
      Row314D7Shield.Splus K Extra P :=
  Row314InteriorDiscount.lift_purchases (S := Shield) (A := Row314D7Shield.Added)
    (old := Row314ShieldFloor.price' Row314MiddleFootprints.Allowed)
    (fun _ hit => Row314D7Shield.interior_of_added hit) inv (interior_menu L) prior

/-- Replay arbitrary Floor receipts and include the D22 two-helper cut at the same weight. -/
theorem extend_purchases {L : ℕ} {K Extra P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Purchases (Row314ShieldFloor.joint L) Shield K Extra P) :
    Purchases (Row314ShieldFloorDiscount.weight Row314D7Shield.Added L)
      Row314D7Shield.Splus K (fun h => Extra h ∨ Row314D22Rank.Cut h) P :=
  Row314ShieldFloorDiscount.add_row22 (A := Row314D7Shield.Added) inv
    (fun _ hit => Row314D7Shield.added_phase hit) (fun u => Or.inl ⟨u, rfl⟩)
    (lift_purchases inv prior)

/-- The full Floor suite and the D22 two-helper cut at the D7 discount. -/
theorem suite_purchases {L : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (Row314ShieldFloorDiscount.weight Row314D7Shield.Added L)
      Row314D7Shield.Splus Row314ShieldFloor.Kept'
      (fun h => Row314ShieldFloorCuts.Suite L h ∨ Row314D22Rank.Cut h) P :=
  extend_purchases inv (Row314ShieldFloorCuts.all_purchases (L := L) inv)

end CollatzConjecture.Row314D7Floor

namespace CollatzConjecture.Row314D7Floor

open Row314TariffBottom (Purchases Tight parent)
open Row314CommonRank (Paid)
open Row314CompSixCuts (Six)
open Row314TwoFamilyIndependentFootprints (Checked Shield)
open Row314ShieldFloor (Kept' joint)
open Row314ShieldFloorCuts (Suite)
open Row314D7Shield (Added Splus)
open Original54CrossedRank (Swapped)

set_option maxRecDepth 15000
set_option exponentiation.threshold 2048

def Residual (L : ℕ) (W : ℕ → ℕ) (F : ℕ → Prop) (h : ℕ) : Prop :=
  Tight F Kept' h ∧ h % 32768 ≠ 20871 ∧ ¬Six h ∧ ¬Paid W h ∧
    ¬(Suite L h ∨ Row314D7Full.Cut h) ∧ ¬Swapped W (parent h)

def OldResidual (L h : ℕ) : Prop :=
  Tight Shield Kept' h ∧ h % 32768 ≠ 20871 ∧ ¬Six h ∧ ¬Paid (joint L) h ∧
    ¬Suite L h ∧ ¬Swapped (joint L) (parent h)

private theorem unchecked_of_not_suite {L h : ℕ} (outside : ¬Suite L h) : ¬Checked h :=
  fun hit => outside (Or.inl (Or.inl hit))

/-- The actual buyer of every caller outside the old suite keeps its weight. -/
theorem buyer_weight_eq_of_not_suite {L h : ℕ} (outside : ¬Suite L h) :
    Row314ShieldFloorDiscount.weight Added L (parent h) = joint L (parent h) :=
  Row314ShieldFloorDiscount.weight_eq_of_out L
    (fun hit => unchecked_of_not_suite outside (Row314D7Shield.checked_of_added hit))

/-- Every old cheaper helper is still cheaper at a surviving caller. -/
theorem residual_helper_order {L h : ℕ}
    (hit : Residual L (Row314ShieldFloorDiscount.weight Added L) Splus h) :
    ∀ c, joint L c < joint L (parent h) →
      Row314ShieldFloorDiscount.weight Added L c <
        Row314ShieldFloorDiscount.weight Added L (parent h) := by
  obtain ⟨_, _, _, _, outside, _⟩ := hit
  exact Row314ShieldFloorDiscount.carry_order L
    (fun _ added => Row314D7Shield.interior_of_added added)
    (unchecked_of_not_suite (fun listed => outside (Or.inl listed)))

/-- No caller added to the Shield survives the suite. At every surviving buyer,
the earlier Paid witnesses and the actual swapped witnesses still satisfy the
new rank comparisons. -/
theorem residual_subset {L h : ℕ}
    (hit : Residual L (Row314ShieldFloorDiscount.weight Added L) Splus h) :
    OldResidual L h := by
  obtain ⟨tight, special, six, unpaid, outside, uncrossed⟩ := hit
  have outsideSuite : ¬Suite L h := fun listed => outside (Or.inl listed)
  obtain ⟨⟨tightOld, _, _, _⟩, unpaidOld, uncrossedOld⟩ :=
    Row314ShieldFloorDiscount.residual_subset
      (fun _ added => Row314D7Shield.interior_of_added added)
      tight special six (unchecked_of_not_suite outsideSuite) unpaid uncrossed
  exact ⟨tightOld, special, six, unpaidOld, outsideSuite, uncrossedOld⟩


end CollatzConjecture.Row314D7Floor

namespace CollatzConjecture.Row314D7Floor

open Original54CrossedRank (Swapped)
open Row314CommonRank (Paid)
open Row314ShieldFloorDiscount (fee weight weight_eq_of_out)
open Row314TariffBottom (parent)
open Row314TwoFamilyIndependentFootprints (Checked)
open ThreeRow224Price (Live)

theorem d22_added_subset {n : ℕ} (hit : Row314D22Shield.Added n) : Row314D7Shield.Added n :=
  Or.inl hit

/-- Enlarging the added set retains the D22 minimum fee and can lower the fee elsewhere. -/
theorem d7_fee_le_d22 (n : ℕ) : fee Row314D7Shield.Added n ≤ fee Row314D22Shield.Added n := by
  classical
  by_cases old : Row314D22Shield.Added n
  · simp [fee, Row314InteriorDiscount.fee, old, d22_added_subset old]
  by_cases added : Row314D7Shield.Added n
  · simpa only [fee, Row314InteriorDiscount.fee, ite_eq_left added, ite_eq_right old] using
      Nat.min_le_right Row314FootRank.low
        (Row314ShieldFloor.price' Row314MiddleFootprints.Allowed n)
  · simp [fee, Row314InteriorDiscount.fee, old, added]

/-- The D7 tariff weakly decreases every helper's weight from its D22 value. -/
theorem d7_weight_le_d22 (L n : ℕ) :
    weight Row314D7Shield.Added L n ≤ weight Row314D22Shield.Added L n := by
  change ThreeRow314Price.weight L (fee Row314D7Shield.Added) _ n ≤
    ThreeRow314Price.weight L (fee Row314D22Shield.Added) _ n
  by_cases active : Live n ∧ n % 288 = 82
  · rw [ThreeRow314Price.at_open314 active.1 active.2,
      ThreeRow314Price.at_open314 active.1 active.2]
    exact Nat.mul_le_mul_right n (d7_fee_le_d22 n)
  · rw [ThreeRow314Price.at_protected active, ThreeRow314Price.at_protected active]

theorem d7_weight_eq_d22_of_out {n : ℕ} (L : ℕ) (out : ¬Row314D7Shield.Added n) :
    weight Row314D7Shield.Added L n = weight Row314D22Shield.Added L n :=
  (weight_eq_of_out L out).trans (weight_eq_of_out L (fun hit => out (d22_added_subset hit))).symm

/-- A buyer outside `Checked` retains its D22 budget, so its strict helper comparisons persist. -/
theorem d22_carry_order {h : ℕ} (L : ℕ) (unlisted : ¬Checked h) (c : ℕ)
    (less : weight Row314D22Shield.Added L c < weight Row314D22Shield.Added L (parent h)) :
    weight Row314D7Shield.Added L c < weight Row314D7Shield.Added L (parent h) := by
  have outside : ¬Row314D7Shield.Added (parent h) :=
    fun hit => unlisted (Row314D7Shield.checked_of_added hit)
  rw [d7_weight_eq_d22_of_out L outside]
  exact Nat.lt_of_le_of_lt (d7_weight_le_d22 L c) less

theorem d22_carry_paid {L h : ℕ} (unlisted : ¬Checked h)
    (old : Paid (weight Row314D22Shield.Added L) h) :
    Paid (weight Row314D7Shield.Added L) h :=
  Row314GradedTransport.paid_of_order (d22_carry_order L unlisted) old

theorem d22_carry_swapped {L h : ℕ} (unlisted : ¬Checked h)
    (old : Swapped (weight Row314D22Shield.Added L) (parent h)) :
    Swapped (weight Row314D7Shield.Added L) (parent h) := by
  obtain ⟨d, i, j, k, l, pos, row, less, left, right⟩ := old
  exact ⟨d, i, j, k, l, pos, row, d22_carry_order L unlisted d less, left, right⟩

#print axioms d22_carry_order
#print axioms d22_carry_paid
#print axioms d22_carry_swapped

end CollatzConjecture.Row314D7Floor

namespace CollatzConjecture.Row314D7Floor
open Row314TariffBottom (Goal Purchases Sparse parent)
open Row314ShieldFloor (joint Kept')
open Row314ShieldFloorCuts (Suite)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314MiddleFootprints (Allowed)
open Row314D7Shield (Added Splus)
open Original54CrossedRank (Swapped)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 40000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 12000000

def FullSuite (L h : ℕ) : Prop := Suite L h ∨ Row314D7Full.Cut h

/-- The earlier suite already contains row 22 at the original caller.
In particular the old D7 payment is completely covered. -/
theorem prior_cut {L h : ℕ} (cut : Row314D7Rank.Cut h) : FullSuite L h := by
  rcases rank_cut_subset cut with seven|twentytwo
  · exact Or.inr seven
  · exact Or.inl (Or.inr (Or.inl twentytwo))

theorem full_purchases {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (joint L) Shield Kept' (FullSuite L) P := by
  have old := Row314ShieldFloorCuts.all_purchases (L:=L) inv
  refine ⟨old.six, old.one, old.five, old.legacy, ?_⟩
  intro h hit live
  rcases hit with known|seven
  · exact old.extra h known live
  · exact full_goal inv L seven

/-- No discount is needed for the entire inline chart. -/
theorem open_steps_iff_full {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (joint L) Shield Kept' (FullSuite L) ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big
    (Row314ShieldFloor.protected_tariff Allowed) (full_purchases invariant)

noncomputable abbrev W (L : ℕ) := Row314ShieldFloorDiscount.weight Added L

def DiscountSuite (L h : ℕ) : Prop := FullSuite L h ∨ Swapped (W L) (parent h)

/-- At the expanded Shield, retain every old cut on the new rank.
Also pay every crossed edge that becomes available only after the discount. -/
theorem discounted_purchases {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (W L) Splus Kept' (DiscountSuite L) P := by
  have prev := lift_purchases inv (full_purchases (L:=L) inv)
  refine ⟨prev.six, prev.one, prev.five, prev.legacy, ?_⟩
  intro h hit live
  rcases hit with full | crossing
  · exact prev.extra h full live
  · exact Original54CrossedRank.buy inv crossing

theorem open_steps_iff_discounted {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (W L) Splus Kept' (DiscountSuite L) ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big
    (Row314ShieldFloorDiscount.protected_tariff (A:=Added)
      (fun _ hit => Row314D7Shield.added_phase hit)) (discounted_purchases invariant)

/-- The guard here includes both rank-dependent tests on the discounted
rank. Its implication to the old suite is residual_subset. -/
theorem open_steps_iff_residual {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Residual L (W L) Splus h → Goal (W L) ReachesOne h := by
  apply (open_steps_iff_discounted big).trans
  constructor
  · intro resolve h hit
    obtain ⟨tight,sp,six,unpaid,outside,uncrossed⟩ := hit
    exact resolve h tight sp six unpaid (fun paid => paid.elim outside uncrossed)
  intro resolve h tight sp six unpaid extra
  exact resolve h ⟨tight,sp,six,unpaid,fun old => extra (Or.inl old),
    fun crossing => extra (Or.inr crossing)⟩

/-- The original raw two-helper request, including its strict-below
hypothesis at B. No unconditional claim about all of ReachesOne is needed. -/
theorem row7_reachesOne (L t : ℕ) (phase : t%256=156) (large : 412≤t)
    (held : Shield (TwoHelperBook.B 7 t))
    (below : TriplingAgreementBelowWith (W L) ReachesOne (TwoHelperBook.B 7 t)) :
    ThreeLowPairRank.Q ReachesOne (TwoHelperBook.B 7 t) :=
  discount_goal_raw invariant L t phase large held below

#print axioms full_goal
#print axioms open_steps_iff_full
#print axioms row7_reachesOne
#print axioms residual_subset
#print axioms open_steps_iff_residual
end CollatzConjecture.Row314D7Floor

namespace CollatzConjecture.Row314D7Floor.Witness

open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (Shield)

/-- The intersection of the checked Shield caller ray with the row 7 helper phase. -/
def t (z : ℕ) : ℕ := 170652 + 186624*z

def index (z : ℕ) : ℕ := 11183892122 + 12230590464*z

private def catalogueIndex (z : ℕ) : ℕ := 3745 + 4096*z

theorem phase (z : ℕ) : t z % 256 = 156 ∧ 412 ≤ t z := by
  unfold t
  omega

private theorem catalogue_index_eq (z : ℕ) :
    Row314ShieldCatalogueCoverage.index (catalogueIndex z) = index z := by
  unfold Row314ShieldCatalogueCoverage.index catalogueIndex index
  omega

theorem parent_eq (z : ℕ) : Row314TariffBottom.parent (index z) = TwoHelperBook.B 7 (t z) := by
  unfold Row314TariffBottom.parent
  rw [← catalogue_index_eq, ← Row314ShieldCatalogueCoverage.owner]
  apply (Row314ShieldCatalogueCoverage.row_seven _ _).mpr
  unfold catalogueIndex t
  omega

theorem shield (z : ℕ) : Shield (TwoHelperBook.B 7 (t z)) := by
  rw [← parent_eq]
  unfold Row314TariffBottom.parent
  rw [← catalogue_index_eq, ← Row314ShieldCatalogueCoverage.owner]
  exact Row314ShieldOutsideAtMiddle.caller_shield (catalogueIndex z)

theorem explicit (z : ℕ) : Row314ShieldFloor.Explicit' (index z) := by
  have middle := Row314ShieldOutsideAtMiddle.explicit_location (catalogueIndex z)
  rw [catalogue_index_eq] at middle
  obtain ⟨_, special, six, checked⟩ := middle
  refine ⟨Or.inl ⟨?_, ?_⟩, special, six, checked⟩
  · unfold index
    omega
  · rw [parent_eq]
    exact shield z

theorem full_cut (z : ℕ) : Row314D7Full.Cut (index z) := by
  refine ⟨10665+11664*z, ?_⟩
  unfold index Row314D7Full.index
  omega

end CollatzConjecture.Row314D7Floor.Witness
