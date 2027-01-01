import Collatz.Community.Ledger.OriginalCenteredReturnFamily
import Collatz.Community.Ledger.OriginalJointReturnResidual
import Collatz.Community.Ledger.OriginalRowZeroTemplateBlock
import Collatz.Community.Ledger.OriginalRowZeroTemplateCenters
import Collatz.Community.Ledger.OneFamilyResidual

/-! # Direct strictly descending pairs in the fourth residual for different return words

One positive-center condition on a certified affine family gives ordinary
contacts on both arms and the historical fourth residual at both labels.
The density is taken over complete blocks of that family. The seven
source words from the original inherited callbacks all satisfy the condition.
-/
namespace CollatzConjecture.OriginalRowZeroJointTemplates

open Filter Function
open OriginalRowZeroTemplateRealization (Ray Certified Step)
open OriginalRowZeroDistinctDefects (Branch chart certified)
open OriginalRowZeroTemplateCenters (parentCenter)
open OriginalCenteredReturnFamily (Block members)
open OriginalTransientShortPath (Transient SeedFree)
open OriginalTwelveJointResidual (NoUpper)
open OriginalSinglePairReduction (upper)
open OriginalParentReturnWords (Meet)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open WidePaidDiophantine (CZRational23)
open WidePaidEnumeration (count)
local notation "T" => shortcutStep
set_option Elab.async false

def Physical (f : Ray) (P : ℕ) : Prop := ∃ v, P=f.B v ∧ Step f v

def Joint (f : Ray) (P : ℕ) : Prop := ∃ v, P=f.B v ∧ Step f v ∧
    Residual4 (f.B v) ∧ Residual4 (f.C v)

private theorem rule (f : Ray) (cert : Certified f) : ∀ᶠ m in atTop, ∀ P : ℕ,
    P.log2+1 ≤ 1251*m → Physical f P → NoUpper P (2000*m) → Joint f P := by
  filter_upwards [eventually_ge_atTop f.delay] with m hm
  rintro P cap ⟨v,rfl,h⟩ no
  obtain ⟨par,chi⟩:=OriginalJointReturnResidual.pair cert h cap (by omega) no
  exact ⟨v,rfl,h,par,chi⟩

/-- The same pair theorem applies for any fixed word length, odd-step
count and pair of lower contact clocks satisfying the certificate. -/
theorem general (cz : CZRational23) {f : Ray} (cert : Certified f) {a : ℕ} (ap : 0<a)
    (phase : f.b ≡ a [MOD 3^(f.odds+1)]) (tr : Transient (9*a-1)) (seeds : SeedFree (9*a-1)) :
    Tendsto (fun m=>((members a (Physical f) (Joint f) m).card:ℝ)/count m) atTop (nhds 1) ∧
      ∀ L : ℕ, ∃ v, L < f.C v ∧ f.C v < f.B v ∧ S (f.B v) ∧ S (f.C v) ∧
        Residual4 (f.B v) ∧ Residual4 (f.C v) ∧ V (f.C v) < V (f.B v) ∧
        T^[f.low] (f.B v)=T^[f.low+f.delay] (f.C v) ∧ T^[f.delay] (upper (f.C v))=upper (f.B v) ∧
        (Meet (f.B v) (upper (f.B v)) ↔ Meet (f.C v) (upper (f.C v))) := by
  have blocks : ∀ᶠ m in atTop, Block a (Physical f) m := OriginalRowZeroTemplateBlock.block cert a phase
  refine ⟨OriginalCenteredReturnFamily.share cz ap tr seeds blocks (rule f cert),?_⟩
  intro L
  obtain ⟨P,big,v,eqn,h,rb,rc⟩:=OriginalCenteredReturnFamily.cofinal cz ap tr seeds blocks (rule f cert) (196609*L)
  rw [eqn] at big
  have bound:=h.outside_wallet
  exact ⟨v,by omega,h.smaller,h.parent_sparse,h.child_sparse,rb,rc,h.rank,h.lower,h.upper_hit,h.straight.meeting⟩

/-- Every one of the seven original parity words has unbounded actual
comparisons inside the historical residual on both sides. -/
theorem seven (cz : CZRational23) (b : Branch) :
    let f:=chart b
    Tendsto (fun m=>((members (parentCenter b) (Physical f) (Joint f) m).card:ℝ)/count m) atTop (nhds 1) ∧
      ∀ L : ℕ, ∃ v, L < f.C v ∧ f.C v < f.B v ∧ S (f.B v) ∧ S (f.C v) ∧
        Residual4 (f.B v) ∧ Residual4 (f.C v) ∧ V (f.C v) < V (f.B v) ∧
        T^[f.low] (f.B v)=T^[f.low+f.delay] (f.C v) ∧ T^[f.delay] (upper (f.C v))=upper (f.B v) ∧
        (Meet (f.B v) (upper (f.B v)) ↔ Meet (f.C v) (upper (f.C v))) :=
  general cz (certified b) (OriginalRowZeroTemplateCenters.positive b) (OriginalRowZeroTemplateCenters.line b)
    (OriginalRowZeroTemplateCenters.transient b) (OriginalRowZeroTemplateCenters.seed_free b)

/-- The universal residual induction may remove all seven certified
families simultaneously. -/
theorem restrict_step (R : ℕ→Prop) : OneFamilyResidual.StepOn R ↔
    OneFamilyResidual.StepOn (fun x=>R x ∧ ¬∃ b : Branch, Physical (chart b) x) := by
  constructor
  · intro all P inv x pos sparse state below
    exact all P inv x pos sparse state.1 below
  · intro rest P inv x pos sparse state below
    by_cases removed : ∃ b : Branch, Physical (chart b) x
    · obtain ⟨b,v,rfl,h⟩:=removed
      exact h.callback inv below
    · exact rest P inv x pos sparse ⟨state,removed⟩ below

#print axioms general
#print axioms seven
#print axioms restrict_step
end CollatzConjecture.OriginalRowZeroJointTemplates
