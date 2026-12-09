import Mathlib
import Collatz.Community.Ledger.TriplingLowerFirstDepthZeroFrontier
import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture.RowStepGraph

open Relation

variable {α : Type*} {E : α → α → Prop} {P : α → Prop} {a b : α}

def Respects (E : α → α → Prop) (P : α → Prop) : Prop :=
  ∀ x y, E x y → (P x ↔ P y)

theorem respects_paths (hP : Respects E P) (path : EqvGen E a b) : P a ↔ P b := by
  let : IsEquiv α (fun x y => P x ↔ P y) :=
    (show Equivalence (fun x y => P x ↔ P y) from
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩).isEquiv
  exact EqvGen.eqvGen_le hP a b path

theorem component_respects (E : α → α → Prop) (a : α) :
    Respects E (EqvGen E a) := by
  intro x y h
  have edge := EqvGen.rel x y h
  have he := EqvGen.is_equivalence E
  exact ⟨fun hx => he.trans hx edge, fun hy => he.trans hy (he.symm edge)⟩

theorem iff_all_labels (E : α → α → Prop) (a b : α) :
    (∀ P : α → Prop, Respects E P → (P a ↔ P b)) ↔ EqvGen E a b :=
  ⟨fun h => (h _ (component_respects E a)).mp (EqvGen.refl a),
    fun path _ hP => respects_paths hP path⟩

theorem iff_all_anchored_labels (E : α → α → Prop) (a b anchor : α) :
    (∀ P : α → Prop, Respects E P → P anchor → (P a ↔ P b)) ↔ EqvGen E a b := by
  constructor
  · intro h
    have at_anchor (x : α) : Respects E (fun y => EqvGen E x y ∨ EqvGen E anchor y) :=
      fun u v e => or_congr (component_respects E x u v e) (component_respects E anchor u v e)
    have hab := (h _ (at_anchor a) (Or.inr (EqvGen.refl anchor))).mp (Or.inl (EqvGen.refl a))
    have hba := (h _ (at_anchor b) (Or.inr (EqvGen.refl anchor))).mpr (Or.inl (EqvGen.refl b))
    have he := EqvGen.is_equivalence E
    rcases hab with hab | hUb
    · exact hab
    · rcases hba with hba | hUa
      · exact he.symm hba
      · exact he.trans (he.symm hUa) hUb
  · intro path _ hP _
    exact respects_paths hP path

/-- The three permitted generators at a fixed numerical budget. -/
inductive RankedEdge (W : ℕ → ℕ) (B : ℕ) : ℕ → ℕ → Prop where
  | step (x : ℕ) : RankedEdge W B x (shortcutStep x)
  | interval (y : ℕ) (pos : 0<y) (fee : 38*y<B) : RankedEdge W B y 1
  | pair (c : ℕ) (pos : 0<c) (admitted : c%9=1) (fee : W c<B) :
    RankedEdge W B c (9*c-1)

theorem ranked_iff (W : ℕ → ℕ) (B a b : ℕ) :
    (∀ P : ℕ → Prop, Respects (RankedEdge W B) P → (P a ↔ P b)) ↔
      EqvGen (RankedEdge W B) a b :=
  iff_all_labels _ _ _

theorem ranked_anchored_iff (W : ℕ → ℕ) (B a b : ℕ) :
    (∀ P : ℕ → Prop, Respects (RankedEdge W B) P → P 1 → (P a ↔ P b)) ↔
      EqvGen (RankedEdge W B) a b :=
  iff_all_anchored_labels _ _ _ _

#print axioms iff_all_labels
#print axioms iff_all_anchored_labels
#print axioms ranked_anchored_iff

end CollatzConjecture.RowStepGraph

namespace CollatzConjecture.RowStepGraph

open Relation

/-- The component statement on exactly the light-parent cases of RowStep. -/
def GuardedRowGraph : Prop :=
  ∀ k : ℕ, let B := 19+288*k
    let n := 7+108*k
    shallowAdaptiveTriplingWeight B=B → ¬TriplingShallowAdaptiveCovered B →
    TriplingJointReturnRemaining B →
    EqvGen (RankedEdge shallowAdaptiveTriplingWeight B) n (3*n)

theorem guardedRowGraph_iff :
    GuardedRowGraph ↔
      (∀ k : ℕ, let B := 19+288*k
        let n := 7+108*k
        shallowAdaptiveTriplingWeight B=B → ¬TriplingShallowAdaptiveCovered B →
        TriplingJointReturnRemaining B →
        ∀ P : ℕ → Prop, Respects (RankedEdge shallowAdaptiveTriplingWeight B) P →
          P 1 → (P n ↔ P (3*n))) := by
  constructor
  · intro h k
    dsimp only
    intro light uncovered remaining
    exact (ranked_anchored_iff _ _ _ _).mpr (h k light uncovered remaining)
  · intro h k
    dsimp only
    intro light uncovered remaining
    exact (ranked_anchored_iff _ _ _ _).mp (h k light uncovered remaining)

theorem respects_of_budget {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B : ℕ} (light : W B=B) (below : TriplingAgreementBelowWith W P B) :
    Respects (RankedEdge W B) P := by
  intro x y edge
  cases edge with
  | step => exact hp x
  | interval pos fee =>
    exact TriplingInitialInterval38.initial_interval hp hw below pos (light.symm ▸ fee)
  | pair pos admitted fee => exact below x pos admitted (light.symm ▸ fee)

theorem rowStep_of_guardedRowGraph (h : GuardedRowGraph) :
    TriplingLowerFirstDepthZeroFrontier.RowStep := by
  intro k
  dsimp only
  intro light uncovered remaining below
  have step_label (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  have hSound := respects_of_budget shallowAdaptiveTriplingWeight_compatible step_label light below
  exact respects_paths hSound (h k light uncovered remaining)

theorem branch_of_guardedRowGraph (h : GuardedRowGraph) :
    Routes.TriplingDescent.BranchStep 2 0 :=
  TriplingLowerFirstDepthZeroFrontier.branchStep_iff_row.mpr (rowStep_of_guardedRowGraph h)

#print axioms guardedRowGraph_iff
#print axioms rowStep_of_guardedRowGraph

end CollatzConjecture.RowStepGraph
