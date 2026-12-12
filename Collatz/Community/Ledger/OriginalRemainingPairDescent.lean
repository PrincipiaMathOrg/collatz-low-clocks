import Collatz.Community.Ledger.OriginalRemainingPairAlternative
import Collatz.Community.Ledger.OriginalRowZeroJointTemplates
import Collatz.Community.Ledger.OriginalPrimitiveTwoResidual
import Collatz.Community.Ledger.OriginalPrimitiveThreeOutside

/-! # What remains after removing the seven directly descending families

Each of the seven fixed parent charts has arbitrarily large children in
the remaining set. A retranslation solves two successive comparisons
entirely inside that set. At the level of the full induction, a direct
meeting or one cheaper ordinary pair at every remaining label suffices.
-/
namespace CollatzConjecture.OriginalRemainingPairDescent

open Function Filter
open OriginalRemainingPairAlternative (Total Complete Cut Single)
open OriginalRowZeroDistinctDefects (Branch chart certified)
open OriginalRowZeroTemplateRealization (Step)
open OriginalRowZeroTemplateCenters (parentCenter)
open OriginalRowZeroJointTemplates (Physical Joint)
open OriginalPrimitiveTwoContacts (B C D common)
open OriginalSinglePairReduction (upper)
open OriginalParentReturnWords (Meet)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open OriginalFiniteGateReduction (Earlier Linked original)
open WidePaidDiophantine (CZRational23)
local notation "T" => shortcutStep
set_option Elab.async false

def Remaining (x : ℕ) : Prop := Residual4 x ∧ ¬∃ b : Branch, Physical (chart b) x

theorem exact_residual (prior : Total ↔ StepOn Residual4) : Total ↔ StepOn Remaining :=
  prior.trans (OriginalRowZeroJointTemplates.restrict_step Residual4)

theorem one_child_iff (prior : Total ↔ StepOn Residual4) : Total ↔ Complete Remaining :=
  OriginalRemainingPairAlternative.total_iff_complete (exact_residual prior)

/-- A failure of the global induction would supply a remaining label
with no direct meeting, no one-child comparison and no finite certificate
using earlier labels, even though every smaller retained rank is linked. -/
theorem least_obstruction (prior : Total ↔ StepOn Residual4) : ¬Total ↔
    ∃ x : ℕ, Cut Remaining x ∧ ¬Single x ∧
      ∀ c : ℕ, 0<c → S c → Remaining c → V c < V x → Linked original (Earlier V c) c (upper c) := by
  constructor
  · intro fails
    obtain ⟨x,bad,one,first,_⟩:=(OriginalRemainingPairAlternative.least_cut (exact_residual prior)).mp fails
    refine ⟨x,bad,one,?_⟩
    intro c pos sparse rem earlier
    exact Classical.byContradiction (fun miss=>earlier.not_ge (first c ⟨pos,sparse,rem,miss⟩))
  · rintro ⟨x,bad,one,_⟩ all
    exact one ((one_child_iff prior).mp all x bad.1 bad.2.1 bad.2.2.1)

private theorem remaining_of_outside {x : ℕ} (res : Residual4 x)
    (outside : ∀ b : Branch, ∀ w : ℕ, x ≠ (chart b).B w) : Remaining x := by
  refine ⟨res,?_⟩
  rintro ⟨b,w,eqn,_⟩
  exact outside b w eqn

/-- All the children lie outside the seven old starting charts, even
when they themselves belong to the historical fourth residual. -/
theorem child_remaining {b : Branch} {v : ℕ} (r : Residual4 ((chart b).C v)) : Remaining ((chart b).C v) :=
  remaining_of_outside r (fun j w=>OriginalRowZeroChartComposition.no_concatenation b j v w)

open private rule from Collatz.Community.Ledger.OriginalRowZeroJointTemplates in
theorem each_enters (cz : CZRational23) (b : Branch) (L : ℕ) : ∃ v,
    L < (chart b).C v ∧ Residual4 ((chart b).B v) ∧ Step (chart b) v ∧ Remaining ((chart b).C v) := by
  let f:=chart b
  have blocks : ∀ᶠ m in atTop, OriginalCenteredReturnFamily.Block (parentCenter b) (Physical f) m :=
    OriginalRowZeroTemplateBlock.block (certified b) _ (OriginalRowZeroTemplateCenters.line b)
  have selected : ∃ P>196609*L, Joint f P := OriginalCenteredReturnFamily.cofinal cz
    (OriginalRowZeroTemplateCenters.positive b) (OriginalRowZeroTemplateCenters.transient b)
    (OriginalRowZeroTemplateCenters.seed_free b) blocks (rule f (certified b)) (196609*L)
  obtain ⟨P,big,v,eqn,step,rb,rc⟩:=selected
  rw [eqn] at big
  have limit:=step.outside_wallet
  have lower : L < f.C v := by omega
  exact ⟨v,lower,rb,step,child_remaining rc⟩

/-- The new two-step construction lies wholly in the set left by the
seven-chart removal. The terminal equivalence is an ordinary meeting
equivalence and the common lower value is explicitly funded. -/
theorem two_inside (cz : CZRational23) (L : ℕ) : ∃ v,
    L < D v ∧ D v < C v ∧ C v < B v ∧ Remaining (B v) ∧ Remaining (C v) ∧ Remaining (D v) ∧
    V (D v) < V (C v) ∧ V (C v) < V (B v) ∧ T^[45] (B v)=common v ∧ T^[56] (C v)=common v ∧
    T^[67] (D v)=common v ∧ 196609*common v < D v ∧ T^[11] (upper (D v))=upper (C v) ∧
    T^[11] (upper (C v))=upper (B v) ∧ (Meet (B v) (upper (B v)) ↔ Meet (D v) (upper (D v))) := by
  obtain ⟨v,above,dc,cb,_,_,_,rb,rc,rd,vr,cr,lb,lc,ld,_,paid,u,vv,_,endpt⟩:=OriginalPrimitiveTwoResidual.cofinal cz L
  exact ⟨v,above,dc,cb,remaining_of_outside rb (fun j w=>(OriginalPrimitiveThreeOutside.outside v j w).1),
    remaining_of_outside rc (fun j w=>(OriginalPrimitiveThreeOutside.outside v j w).2.1),
    remaining_of_outside rd (fun j w=>(OriginalPrimitiveThreeOutside.outside v j w).2.2),
    vr,cr,lb,lc,ld,paid,u,vv,endpt⟩

#print axioms one_child_iff
#print axioms least_obstruction
#print axioms each_enters
#print axioms two_inside
end CollatzConjecture.OriginalRemainingPairDescent
