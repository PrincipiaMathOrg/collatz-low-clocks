import Collatz.Community.Ledger.Row314Ray40ThreeGates

/-! # The head-rank callback in previous-budget path form (n-efc2c36dcc, @kelvinleung)

The file of n-efc2c36dcc (standalone check 953a824a78ea4596a6ea1692f317f575), verbatim except for the
import, which is now the Community port of `Row314Ray40ThreeGates` (as for `Row314LiveArms`).

* `payable_iff`: at a `Live` buyer `b`, the invariant-uniform comparison below `rank` holds iff `b` and
  `9b-1` are joined in the previous-budget graph `Path previous (previous b)`.
* `purchased_path`, `funded_path`: both named guards give that path.
* `off_basin`, `paid_blocked`, `helper_uncovered`: once joined, nothing in the component is small.
  (`Row314LiveArms.live_large` is the join-free statement that a large `Live` caller has an arm not
  meeting `1`.)
* `remaining_iff`, `open_steps_iff`: `NoNontrivialCycle ∧ NoDivergentOrbit` iff the callback at the
  `Source` parents with no such path. No callback is proved here. -/

namespace CollatzConjecture.Row314PathResidual
open Relation (EqvGen)
open Row314ResidualBuyerRank (Live rank Source Purchased)
open Row314ExternalBudget (previous)
open Row314FundedBasin (Path Covered)
open Row314CertifiedBudgetRank (Supports)
open Row314CommonRank (Below parent)
open ThreeLowPairRank (Q)
open Row314SmallerTransfers (Meets)
open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)

/-- Once the two arms are joined, a small endpoint anywhere in their
component would cover both arms at the same absolute budget. -/
theorem off_basin {W : ℕ → ℕ} {B b y a : ℕ} (gap : ¬Covered W b B)
    (join : Path W B b (9*b-1)) (on : Path W B b y)
    (ap : 0<a) (small : 2^4096*(196609*a) ≤ B) : ¬Path W B y a := by
  intro hit
  have lower : Path W B b a := EqvGen.trans _ _ _ on hit
  have upper : Path W B (9*b-1) a :=
    EqvGen.trans _ _ _ (EqvGen.symm _ _ join) lower
  exact gap ⟨a,a,lower,upper,ap,ap,by simpa only [max_self] using small⟩

/-- A protected buyer's invariant-uniform comparison is equivalent to
connectivity in the previous-budget graph. -/
theorem payable_iff {b : ℕ} (live : Live b) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Below rank P b → Q P b) ↔
      Path previous (previous b) b (9*b-1) := by
  change Supports rank b (rank b) ↔ _
  exact (Row314BudgetRankFusion.budget_iff (W:=previous) (M:=fun c => ¬Live c)
    (b:=b) (x:=b) (not_not_intro live)).trans
    (Row314FundedBasin.supports_iff_path previous b (previous b))

theorem purchased_path {b : ℕ} (live : Live b) (hit : Purchased b) :
    Path previous (previous b) b (9*b-1) :=
  (payable_iff live).mp (fun _ inv below => Row314ResidualBuyerRank.pay inv hit below)

theorem funded_path {t : ℕ} (live : Live (value caller t)) (funds : Row314Ray40ThreeGates.Funded t) :
    Path previous (previous (value caller t)) (value caller t) (9*value caller t-1) :=
  (payable_iff live).mp (fun _ inv below => Row314Ray40ThreeGates.pay inv funds below)

theorem paid_blocked {b : ℕ} (live : Live b) (join : Path previous (previous b) b (9*b-1))
    (big : 2^4096*196609 ≤ previous b) : ¬Meets b 1 ∧ ¬Meets (9*b-1) 1 := by
  have gap := Row314ExternalFrontier.gap_iff.mp (Row314ResidualBuyerRank.live_facts live).2.1
  have small : 2^4096*(196609*1) ≤ previous b := by simpa only [Nat.mul_one] using big
  exact ⟨fun meet => off_basin gap join (EqvGen.refl _) (by decide) small (Row314FundedBasin.of_meets meet),
    fun meet => off_basin gap join join (by decide) small (Row314FundedBasin.of_meets meet)⟩

theorem helper_uncovered {b c : ℕ} (live : Live b)
    (join : Path previous (previous b) b (9*b-1)) (touch : Path previous (previous b) b c) :
    ¬Covered previous c (previous b) := by
  have gap := Row314ExternalFrontier.gap_iff.mp (Row314ResidualBuyerRank.live_facts live).2.1
  rintro ⟨a,d,lo,_,ap,_,fit⟩
  have small : 2^4096*(196609*a) ≤ previous b :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_left a d))).trans fit
  exact off_basin gap join touch ap small lo

/-- The path-form residual keeps the original source and induction hypothesis. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Path previous (previous (parent h)) (parent h) (9*parent h-1) →
    Below rank P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314Ray40ThreeGates.Remaining P ↔ Remaining P := by
  constructor
  · intro initial h source missing below
    have live : Live (parent h) := ⟨h,rfl,source⟩
    refine initial h source (fun hit => missing (purchased_path live hit)) ?_ below
    intro t address funds
    have liveAt : Live (value caller t) := address ▸ live
    have joined := funded_path liveAt funds
    rw [←address] at joined
    exact missing joined
  · intro reduced h source _ _ below
    by_cases joined : Path previous (previous (parent h)) (parent h) (9*parent h-1)
    · have live : Live (parent h) := ⟨h,rfl,source⟩
      exact (payable_iff live).mpr joined P inv below
    · exact reduced h source joined below

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff invariant)

#print axioms off_basin
#print axioms payable_iff
#print axioms purchased_path
#print axioms funded_path
#print axioms paid_blocked
#print axioms helper_uncovered
#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314PathResidual
