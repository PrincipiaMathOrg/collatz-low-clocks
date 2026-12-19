-- Community port of Collatz/Ledger/Row314ResidualBuyerRank.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314BudgetRankFusion
import Collatz.Community.Ledger.Row314SimultaneousBudgets

namespace CollatzConjecture.Row314ResidualBuyerRank
open Row314CommonRank (Guard Below parent)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open Row314ExternalFrontier (Gap)
open Row314FloorSourceJointFrontier (Stalled)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Exact source hypotheses of the predecessor's current remaining theorem. -/
structure Source (h : ℕ) : Prop where
  guard : Guard h
  callback : Callback h
  crossed : ¬Row314PaidCrossed.PaidCrossed old h
  seed : ¬Row314BatchSeedCriterion.Covered h
  ray : ¬Row314BatchFloorRay16.Cut (parent h)
  scale : ¬((parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
    ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r)
  mixed : ¬((parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h))
  quarter : ¬Row314BatchJointFrontier.Quarter (parent h)
  nested : ¬Row314NestedPhysicalFamilies.Whole (parent h)
  stalled : Stalled Extra (parent h)
  special : ¬∃ t, parent h=value Row314FloorTerminalAudit.caller t
  square : ¬Row314BatchRationalSquare.Covered old (parent h)
  prepaid : ¬Row314PrepaidFrontier.NewPurchase (parent h)
  external : ¬Row314ExternalBudget.Purchased (parent h)
  gap : Gap (parent h)

def Live (b : ℕ) : Prop := ∃ h, parent h=b ∧ Source h
noncomputable abbrev rank := Row314CertifiedBudgetRank.weight previous (fun c => ¬Live c)

theorem live_facts {b : ℕ} (live : Live b) : b%576=82 ∧ Gap b ∧ Stalled Extra b := by
  obtain ⟨h,rfl,src⟩ := live
  exact ⟨(Row314CostedPointed.only_height_one src.callback).1,src.gap,src.stalled⟩

theorem retained {b c : ℕ} (live : Live b) (edge : Row314ExternalBudget.rank c<Row314ExternalBudget.rank b) :
    rank c<rank b := by
  have h1 := (live_facts live).1
  rcases (Row314BudgetRankFusion.edge (fun outside => outside h1)).mp edge with paid | ⟨ext,cert⟩
  · exact (Row314BudgetRankFusion.edge (not_not_intro live)).mpr (.inl paid)
  · exact (Row314BudgetRankFusion.edge (not_not_intro live)).mpr
      (.inr ⟨fun source => ext (live_facts source).1,cert⟩)

/-- Previously denied helpers of every physical phase can now be paid by
    a live caller whenever they are outside the exact residual and supported. -/
theorem off_source {c b : ℕ} (buyer : Live b) (helper : ¬Live c)
    (cert : Row314CertifiedBudgetRank.Supports previous c (previous b)) : rank c<rank b :=
  (Row314BudgetRankFusion.edge (not_not_intro buyer)).mpr (.inr ⟨helper,cert⟩)

def Purchased (b : ℕ) : Prop :=
  ∃ c, 0<c ∧ c%9=1 ∧ ¬Row314ExternalBudget.rank c<Row314ExternalBudget.rank b ∧ rank c<rank b ∧
    ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → Q P c → Q P b

theorem pay {b : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : Purchased b) (below : Below rank P b) : Q P b := by
  obtain ⟨c,cp,cu,_,fee,action⟩ := hit
  exact action P inv (below c cp cu fee)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) → Below rank P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Row314ExternalFrontier.Remaining P ↔ Remaining P := by
  constructor
  · intro complete h s _
    apply (Row314CertifiedBudgetRank.step_iff inv (parent h)).mp
    apply (Row314CertifiedBudgetRank.step_iff (M:=Row314ExternalBudget.External) inv (parent h)).mpr
    exact complete h s.guard s.callback s.crossed s.seed s.ray s.scale s.mixed s.quarter s.nested
      s.stalled s.special s.square s.prepaid s.external s.gap
  intro rest h gd cb paid seed ray scales mixed quarter whole stuck ap sq first ext gap
  have src : Source h := ⟨gd,cb,paid,seed,ray,scales,mixed,quarter,whole,stuck,ap,sq,first,ext,gap⟩
  apply (Row314CertifiedBudgetRank.step_iff inv (parent h)).mp
  apply (Row314CertifiedBudgetRank.step_iff (M:=fun c => ¬Live c) inv (parent h)).mpr
  by_cases hit : Purchased (parent h)
  · exact pay inv hit
  exact rest h src hit

/-- A finite gate book can use helpers of any phase, including height one.
    All of them fit one live caller on the same whole binary refinement. -/
theorem menu {a s : ℕ} (sp : 0<s) (fs : List Form)
    (ok : ∀ f ∈ fs, 0<f.constant ∧ 0<f.slope) :
    ∃ m r : ℕ, 0<r ∧ ∀ z f, f∈fs → let t := r+2^m*z; let b := a+s*t
      ¬Live (value f t) ∧ (Live b → rank (value f t)<rank b) := by
  obtain ⟨m,r,rp,all⟩ := Row314SimultaneousBudgets.common fs ok
  refine ⟨m,r,rp,?_⟩
  intro z f mem
  let t := r+2^m*z
  let c := value f t
  let b := a+s*t
  have tc : t≤c := (Nat.le_mul_of_pos_left t (ok f mem).2).trans (Nat.le_add_left ..)
  have tb : t≤b := (Nat.le_mul_of_pos_left t sp).trans (Nat.le_add_left ..)
  have inside := all z f mem
  have expand {N : ℕ} (fit : t≤N) : Row314BudgetBasin.Inside c N := by
    obtain ⟨x,y,lo,hi,xp,yp,fee⟩ := inside
    exact ⟨x,y,lo,hi,xp,yp,fee.trans fit⟩
  have physical {x : ℕ} (h1 : x%576=82) : x≤previous x :=
    Row314PrepaidRank.physical (Row314BatchMixedPrice.physical Extra h1)
  have settled : ¬Live c := by
    intro live
    obtain ⟨h1,gap,_⟩ := live_facts live
    exact Row314ExternalFrontier.gap_iff.mp gap
      (Row314FundedBasin.of_inside (expand (tc.trans (physical h1))))
  refine ⟨settled,fun live => off_source live settled ?_⟩
  exact Row314BudgetBasin.support Row314GlobalLinearPrice.rank_price
    (expand (tb.trans (physical (live_facts live).1)))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314ExternalFrontier.open_steps_iff.trans (remaining_iff invariant)

#print axioms retained
#print axioms off_source
#print axioms remaining_iff
#print axioms menu
#print axioms open_steps_iff
end CollatzConjecture.Row314ResidualBuyerRank
