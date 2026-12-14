import Collatz.Community.Ledger.Row314DirectOwnerPrice
import Collatz.Community.Ledger.Row314DirectOwnerFloor
import Collatz.Community.Ledger.Row314DirectOwnerGraph

/-!
Whole-ray unmarking and Batch transport for the four direct Shield families
from @kelvinleung's n-10cfef8a8b and paired geometry n-246603dc2a.
The graph certificate intentionally retains more candidates than the
actual selector. It is safe to do so because the source and terminal
are still evaluated on the same parameter throughout each candidate.
-/
namespace CollatzConjecture.Row314DirectOwner

open Row314GraphModularAvoid (In disjoint disjoint_sound pull pull_sound)
open Row314DirectOwnerGraph (Site sites targets locate)
open Row314StratifiedPrice (Floor)
open Row314LocalizedFootprints (LowDonors)
open Row314CompFiveGraph (Used)
open Row314CompFiveData (header)
open Row314EnvelopePaths (Claim)
open ThreeHeightSixGateCertificates (value)

set_option maxRecDepth 60000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 2048

/-- A valid owner chart has both a pointwise upper bound on the terminal
and a checked Floor exclusion for each possible common parameter. -/
def good (s : Site) (a d : ℕ) : Bool :=
  disjoint a d (2098,2304) ||
    ((decide (s.form.1 < 2^35*a ∧ s.form.2 ≤ 2^35*d) &&
      targets.all (fun r => pull s.form.1 s.form.2 r s.seeds)) &&
      s.seeds.all (fun p => decide (p.1 < p.2) &&
        floorClear (a+d*p.1) (d*p.2)))

def verifiedSite (s : Site) : Bool :=
  match header s.idx with
  | none => false
  | some w => good s w.form.constant w.form.slope

/-- Checks all four families simultaneously, including additional raw
root candidates. The H2 source row itself dismisses three off-row sites. -/
theorem verified_sites : sites.all verifiedSite = true := by decide +kernel

theorem chart_bounds {s : Site} {a d t u c : ℕ} (ok : good s a d = true)
    (physical : a+d*u = 2098+2304*t) (form : c = s.form.1 + s.form.2*u)
    (hit : ∃ r ∈ targets, In r c) :
    c < 2^35*(2098+2304*t) ∧ ¬Floor LowDonors (2098+2304*t) := by
  rcases Bool.or_eq_true_iff.mp ok with off | test
  · apply False.elim
    apply disjoint_sound off u
    rw [physical]
    exact Nat.add_mul_mod_self_left _ _ _
  obtain ⟨left,all⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨coeff,cover⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨aLt,dLe⟩ := of_decide_eq_true coeff
  rw [← physical]
  constructor
  · rw [form, Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le aLt (Nat.mul_le_mul_right u dLe)
  · obtain ⟨r,mem,contact⟩ := hit
    rw [form] at contact
    obtain ⟨p,listed,seed⟩ := pull_sound (List.all_eq_true.mp cover r mem) contact
    obtain ⟨small,clear⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all p listed)
    have residue : u % p.2 = p.1 := seed.trans (Nat.mod_eq_of_lt (of_decide_eq_true small))
    have splitU := Nat.mod_add_div u p.2
    rw [residue] at splitU
    have low := no_floor_on_ray clear (u / p.2)
    rw [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, splitU] at low
    exact low

theorem paired_bounds {i t u c : ℕ} {w : Claim}
    (head : header i = some w) (physical : value w.form u = 2098+2304*t)
    (used : Used i u c) (hit : ∃ r ∈ targets, In r c) :
    c < 2^35*(2098+2304*t) ∧ ¬Floor LowDonors (2098+2304*t) := by
  obtain ⟨s,mem,index,form⟩ := locate used hit
  have ok := List.all_eq_true.mp verified_sites s mem
  unfold verifiedSite at ok
  rw [index,head] at ok
  exact chart_bounds (s:=s) (a:=w.form.constant) (d:=w.form.slope) ok physical form hit

#print axioms verified_sites
#print axioms paired_bounds
end CollatzConjecture.Row314DirectOwner

namespace CollatzConjecture.Row314DirectOwner

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

open Row314GraphModularAvoid (In)
open Row314DirectOwnerGraph (targets)
open Row314CompFiveLocate (pick_spec)
open FifthBatchPhysical (stock cost)
open DirectInteriorWalletPrice (Mark)
open Row314CommonRank (Below parent)
open Row314BatchPointed (weight)
open Row314BatchAffordableForest (Edge)
open Row314BatchOrbitForest (Active)
open TriplingRankWall (Uniform)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

/-- Physical direct images, with a nonnegative parameter in every case. -/
inductive Four : ℕ → Prop where
  | r8 (u : ℕ) : Four (receiver8 u)
  | r11 (u : ℕ) : Four (receiver11 u)
  | r28 (u : ℕ) : Four (receiver28 u)
  | r30 (u : ℕ) : Four (receiver30 u)

private theorem at_target {a d : ℕ} (here : (a,d) ∈ targets) (u : ℕ) :
    ∃ r ∈ targets, In r (a+d*u) :=
  ⟨(a,d),here,Nat.add_mul_mod_self_left _ _ _⟩

theorem Four.stock_target {c : ℕ} (ray : Four c) :
    stock c = 2^30*c ∧ ∃ r ∈ targets, In r c := by
  cases ray with
  | r8 u => exact ⟨stock8 u,at_target (a:=94931992018) (d:=77309411328) (by decide) u⟩
  | r11 u => exact ⟨stock11 u,at_target (a:=161728380370) (d:=154618822656) (by decide) u⟩
  | r28 u => exact ⟨stock28 u,at_target (a:=2399057815186) (d:=1391569403904) (by decide) u⟩
  | r30 u => exact ⟨stock30 u,at_target (a:=6005282197906) (d:=4696546738176) (by decide) u⟩

theorem Four.clear {c : ℕ} (ray : Four c) (extra : ℕ → Prop) : ¬Mark extra c := by
  apply clear_of_pairs ray.stock_target.1 _ extra
  intro t z picked used
  obtain ⟨w,hw,head,physical,_⟩ := pick_spec t
  have eq : w = z := Option.some.inj (hw.symm.trans picked)
  subst w
  exact paired_bounds head physical used ray.stock_target.2

theorem unmarked28 (extra : ℕ → Prop) (u : ℕ) : ¬Mark extra (receiver28 u) :=
  (Four.r28 u).clear extra

theorem unmarked30 (extra : ℕ → Prop) (u : ℕ) : ¬Mark extra (receiver30 u) :=
  (Four.r30 u).clear extra

theorem unmarked8 (extra : ℕ → Prop) (u : ℕ) : ¬Mark extra (receiver8 u) :=
  (Four.r8 u).clear extra

theorem unmarked11 (extra : ℕ → Prop) (u : ℕ) : ¬Mark extra (receiver11 u) :=
  (Four.r11 u).clear extra

theorem Four.price {c : ℕ} (ray : Four c) (extra : ℕ → Prop) :
    cost extra c = Row314CostedPointed.K * (2^30*c) := by
  classical
  exact (Row314CostlyTerminalLift.at_retained (ray.clear extra)).trans
    (congrArg (Row314CostedPointed.K * ·) ray.stock_target.1)

/-- Transport at the actual Batch rank. -/
theorem Four.below {P : ℕ → Prop} {c : ℕ} (ray : Four c)
    (h : Below weight P c) : Below stock P c := stock_below ray.clear h

/-- The same transport at an arbitrary extra predicate. -/
theorem Four.below_cost {P : ℕ → Prop} {c : ℕ} (ray : Four c)
    (extra : ℕ → Prop) (h : Below (cost extra) P c) : Below stock P c := by
  classical
  exact Row314OwnTwoLift.subset_old_below Row314CostlyTerminalLift.admissible (Nat.succ_pos _)
    (fun _ _ => positive _) (ray.clear extra) h

/-- This is a price transfer at the original crossed-floor weight only.
It imposes no change on any subsequent rank or source guard. -/
theorem Four.below_crossed {P : ℕ → Prop} {c : ℕ} (ray : Four c)
    (h : Below Row314CrossedFloorBatchCriterion.weight P c) : Below stock P c :=
  ray.below_cost Extra h

theorem Four.omitted {h : ℕ} (ray : Four (parent h))
    (pay : Uniform stock (parent h)) : ¬Edge h :=
  omitted_at_stock ray.clear pay

/-- The active buyers on the four rays still require original-stock paths.
All other affordable-forest edges retain their original callback. -/
theorem four_open_steps_iff
    (pay : ∀ h, Four (parent h) → Active h → Uniform stock (parent h)) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Edge h → ¬Four (parent h) → Below weight ReachesOne (parent h) → Q ReachesOne (parent h) :=
  forest_open_steps_iff (ray:=Four) (fun _ r => r.clear) pay

#print axioms unmarked8
#print axioms unmarked11
#print axioms unmarked28
#print axioms unmarked30
#print axioms Four.price
#print axioms Four.below
#print axioms Four.below_crossed
#print axioms four_open_steps_iff
end CollatzConjecture.Row314DirectOwner

namespace CollatzConjecture.Row314DirectOwner
open DirectInteriorWalletTable (b)
open Row314CommonRank (parent)
open Row314BatchAffordableForest (Edge)
open FifthBatchPhysical (cost)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- Two of the wallet table's unlisted entries are subrays of these receivers.
The table's own physical witness pays each of them at every extra predicate. -/
theorem wallet_four {i : Fin 26} (hi : i = 20 ∨ i = 21) (u : ℕ) : Four (b i u) := by
  rcases hi with rfl | rfl
  · change Four (356491318214098+109561042308169728*u)
    have eq : 356491318214098+109561042308169728*u = receiver8 (4610+1417176*u) := by
      unfold receiver8
      omega
    rw [eq]
    exact .r8 _
  · change Four (12369822159683026+219122084616339456*u)
    have eq : 12369822159683026+219122084616339456*u = receiver11 (80001+1417176*u) := by
      unfold receiver11
      omega
    rw [eq]
    exact .r11 _

theorem wallet_paid (extra : ℕ → Prop) {i : Fin 26} (hi : i = 20 ∨ i = 21) (u : ℕ) :
    Row314PaidCrossed.PaidCrossed (cost extra) ((b i u-82)/288) :=
  DirectInteriorWalletPrice.paid i u ((wallet_four hi u).clear extra)

theorem wallet_omitted {h : ℕ} {i : Fin 26} (hi : i = 20 ∨ i = 21)
    (u : ℕ) (owner : parent h = b i u) : ¬Edge h := by
  have idx : (b i u-82)/288 = h := by rw [← owner]; unfold parent; omega
  have paid := wallet_paid Row314BatchPointed.Extra hi u
  rw [idx] at paid
  exact Row314BatchAffordableForest.omitted (fun _ _ inv below =>
    Row314PaidCrossed.pay inv paid below)

#print axioms wallet_paid
#print axioms wallet_omitted
end CollatzConjecture.Row314DirectOwner
