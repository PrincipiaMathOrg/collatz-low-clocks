import Collatz.Community.Ledger.OneFamilyBoundedRank
import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Community.Ledger.TriplingReceiverUnionGraph

/-! The ordered family bridges between ordinary shortcut components.
The receiver-union characterization supplies the graph interpretation. The
landed bounded one-family reduction removes the wallet vertices and implies
that the surviving ordered bridges span every positive ordinary component. -/
namespace CollatzConjecture.TriplingRankedPivotCore
open Relation Function

def B (k : ℕ) := 10 + 144*k
def U (k : ℕ) := 9*B k-1
def Edge (k x y : ℕ) : Prop := y=shortcutStep x ∨ ∃ j<k, x=B j ∧ y=U j
def Joined (k x y : ℕ) : Prop := EqvGen (Edge k) x y
def Pivot (k : ℕ) : Prop := ¬Joined k (B k) (U k)

theorem label {k x y : ℕ} {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) (prior : ∀ i<k, P (B i) ↔ P (U i))
    (path : Joined k x y) : P x ↔ P y := by
  induction path with
  | rel a b edge =>
    rcases edge with h | ⟨i,lt,rfl,rfl⟩
    · exact h ▸ hp a
    · exact prior i lt
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem wallet {P : ℕ → Prop} {k : ℕ} (hp : ∀ a, P a ↔ P (shortcutStep a))
    (prior : ∀ i<k, P (B i) ↔ P (U i)) {x : ℕ} (pos : 0 < x)
    (pay : 196609*x ≤ B k) : P x ↔ P 1 := by
  apply OneFamilyReduction.invariant_below_of_profile214 hp x _ x pos le_rfl
  exact fun i lt => prior i (by unfold B at pay; omega)

private theorem carry {k a b z : ℕ} (edge : Edge k a b) : Joined k z a ↔ Joined k z b := by
  have h : Joined k a b := .rel _ _ edge
  exact ⟨fun p => .trans _ _ _ p h, fun p => .trans _ _ _ p (.symm _ _ h)⟩

theorem nonpivot_iff_step {k : ℕ} : ¬Pivot k ↔
    ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) → OneFamilyBoundedRank.Step P k := by
  classical
  change ¬¬Joined k (B k) (U k) ↔ _
  rw [not_not]
  constructor
  · intro path P hp prior _
    exact label hp prior path
  · intro step
    let P := Joined k (B k)
    have hp : ∀ x, P x ↔ P (shortcutStep x) := fun _ => carry (Or.inl rfl)
    have prior : ∀ i<k, P (B i) ↔ P (U i) := fun i lt => carry (Or.inr ⟨i,lt,rfl,rfl⟩)
    exact (step P hp prior (fun _ pos pay => wallet hp prior pos pay)).mp (.refl _)

theorem all_of_pivots {P : ℕ → Prop} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (bridge : ∀ k, Pivot k → (P (B k) ↔ P (U k))) (k : ℕ) : P (B k) ↔ P (U k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases yes : Pivot k
    · exact bridge k yes
    · exact nonpivot_iff_step.mp yes P hp ih (fun _ pos pay => wallet hp ih pos pay)

theorem invariant_iff_pivots {P : ℕ → Prop} (hp : ∀ x,P x ↔ P (shortcutStep x)) :
    (∀ x,0 < x → (P x ↔ P 1)) ↔ ∀ k, Pivot k → (P (B k) ↔ P (U k)) := by
  constructor
  · intro h k _
    exact (h _ (by unfold B; omega)).trans (h _ (by unfold U B; omega)).symm
  · intro h
    exact OneFamilyReduction.invariant_of_profile214 hp (all_of_pivots hp h)

theorem collatz_iff_pivots : (∀ n,0 < n → ReachesOne n) ↔
    ∀ k, Pivot k → (ReachesOne (B k) ↔ ReachesOne (U k)) := by
  rw [OneFamilyReduction.collatz_iff_profile214]
  refine ⟨fun h k _ => h k, fun h => all_of_pivots ?_ h⟩
  intro x
  rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

theorem connected_of_meet {k : ℕ} (meet : ∃ i j, shortcutStep^[i] (B k) = shortcutStep^[j] (U k)) :
    Joined k (B k) (U k) := by
  exact EqvGen.mono (fun _ _ h => Or.inl h) _ _ ((TriplingReceiverUnionGraph.eqvGen_iff_meet _ _ _).mpr meet)

theorem collatz_iff_no_pivots : (∀ n,0 < n → ReachesOne n) ↔ ∀ k, ¬Pivot k := by
  constructor
  · intro all k bad
    have lb := (reachesOne_iff_shortcut _).mp (all (B k) (by unfold B;omega))
    have ub := (reachesOne_iff_shortcut _).mp (all (U k) (by unfold U B;omega))
    obtain ⟨i,hi⟩ := lb
    obtain ⟨j,hj⟩ := ub
    exact bad (connected_of_meet ⟨i,j,hi.trans hj.symm⟩)
  · exact fun h => collatz_iff_pivots.mpr (fun k hk => (h k hk).elim)

def Forest (x y : ℕ) : Prop :=
  EqvGen (fun a b => b=shortcutStep a ∨ ∃ i, Pivot i ∧ a=B i ∧ b=U i) x y

theorem spans_positive {x y : ℕ} (xp : 0 < x) (yp : 0 < y) : Forest x y := by
  have eq : Equivalence Forest := EqvGen.is_equivalence _
  have carry' {a b : ℕ} (h : Forest a b) : Forest x a ↔ Forest x b :=
    ⟨fun p => eq.trans p h, fun p => eq.trans p (eq.symm h)⟩
  have hp : ∀ n, Forest x n ↔ Forest x (shortcutStep n) := fun n => carry' (.rel _ _ (Or.inl rfl))
  have hb : ∀ k, Pivot k → (Forest x (B k) ↔ Forest x (U k)) := fun k hk =>
    carry' (.rel _ _ (Or.inr ⟨k,hk,rfl,rfl⟩))
  have lab := (invariant_iff_pivots hp).mpr hb
  exact (lab y yp).mpr ((lab x xp).mp (eq.refl _))

#print axioms nonpivot_iff_step
#print axioms invariant_iff_pivots
#print axioms collatz_iff_no_pivots
#print axioms spans_positive
end CollatzConjecture.TriplingRankedPivotCore
