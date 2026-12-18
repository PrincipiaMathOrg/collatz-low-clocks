import Collatz.Community.Ledger.TriplingSparsePivotWallet

/-! Ordered bridges between ordinary shortcut components using genuine sparse
requests alone, with respect to the paper's original sparse rank. -/
namespace CollatzConjecture.TriplingSparseRankedPivots
open Relation Function TriplingRankedPivotCore TriplingMersenneSupport
open TriplingSparsePivotWallet

def SparseEdge (k x y : ℕ) : Prop :=
  y=shortcutStep x ∨ ∃ j<k, S (B j) ∧ x=B j ∧ y=U j

def SparseJoined (k x y : ℕ) := EqvGen (SparseEdge k) x y

def SparsePivot (k : ℕ) : Prop := S (B k) ∧ ¬SparseJoined k (B k) (U k)

def Callback (P : ℕ→Prop) (k : ℕ) :=
  TriplingAgreementBelowWith Cost P (B k) → (P (B k) ↔ P (U k))

theorem sparse_label {k x y : ℕ} {P : ℕ→Prop}
    (hp : ∀ a,P a↔P (shortcutStep a)) (prior : Prior P k)
    (p : SparseJoined k x y) : P x↔P y := by
  induction p with
  | rel a b edge =>
    rcases edge with h|⟨j,jk,sp,rfl,rfl⟩
    · exact h ▸ hp a
    · exact prior j jk sp
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

private theorem carry {k a b z : ℕ} (e : SparseEdge k a b) :
    SparseJoined k z a ↔ SparseJoined k z b := by
  have eq : Equivalence (SparseJoined k) := EqvGen.is_equivalence _
  have h : SparseJoined k a b := .rel _ _ e
  exact ⟨fun p => eq.trans p h,fun p => eq.trans p (eq.symm h)⟩

theorem joined_iff_callback (raw : Raw) (bounds : Bounds) {k : ℕ} (sp : S (B k)) :
    SparseJoined k (B k) (U k) ↔
      ∀ P : ℕ→Prop, (∀ a,P a↔P (shortcutStep a)) → Callback P k := by
  constructor
  · intro p P hp below
    exact sparse_label hp ((below_iff_prior raw bounds hp sp).mp below) p
  · intro callback
    let P:=SparseJoined k (B k)
    have hp : ∀ a,P a↔P (shortcutStep a) := fun _ => carry (Or.inl rfl)
    have prior : Prior P k := fun j jk h => carry (Or.inr ⟨j,jk,h,rfl,rfl⟩)
    exact (callback P hp ((below_iff_prior raw bounds hp sp).mpr prior)).mp (.refl _)

theorem all_sparse_of_pivots {P : ℕ→Prop} (hp : ∀ a,P a↔P (shortcutStep a))
    (bridges : ∀ k,SparsePivot k→(P (B k)↔P (U k))) :
    ∀ k,S (B k)→(P (B k)↔P (U k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro sp
    by_cases connected : SparseJoined k (B k) (U k)
    · exact sparse_label hp ih connected
    · exact bridges k ⟨sp,connected⟩

theorem constant_iff_sparse_pivots (raw : Raw) (bounds : Bounds)
    {P : ℕ→Prop} (hp : ∀ a,P a↔P (shortcutStep a)) :
    (∀ x,0<x→(P x↔P 1)) ↔ ∀ k,SparsePivot k→(P (B k)↔P (U k)) := by
  constructor
  · intro h k _
    exact (h _ (by unfold B;omega)).trans (h _ (by unfold U B;omega)).symm
  · intro bridges
    apply TriplingOneFamilySparseRequests.constant_of_sparse (fuel:=Nat.size) raw bounds hp
    intro c _ hit
    have eq := sparse_index hit
    have cmp := all_sparse_of_pivots hp bridges (c/144) (eq ▸ hit)
    change P c↔P (9*c-1)
    simpa only [U,←eq] using cmp

theorem collatz_iff_no_sparse_pivots (raw : Raw) (bounds : Bounds) :
    (∀ n,0<n→ReachesOne n) ↔ ∀ k, ¬SparsePivot k := by
  constructor
  · intro all k p
    obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut _).mp (all (B k) (by unfold B;omega))
    obtain ⟨j,hj⟩ := (reachesOne_iff_shortcut _).mp (all (U k) (by unfold U B;omega))
    have ordinary := (TriplingReceiverUnionGraph.eqvGen_iff_meet shortcutStep (B k) (U k)).mpr
      ⟨i,j,hi.trans hj.symm⟩
    exact p.2 (EqvGen.mono (p:=SparseEdge k) (fun _ _ h => Or.inl h) _ _ ordinary)
  · intro none
    have hp : ∀ x,ReachesOne x↔ReachesOne (shortcutStep x) := by
      intro x
      rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
      exact (shortcutReachesOne_step_iff x).symm
    have const := (constant_iff_sparse_pivots raw bounds hp).mpr (fun k p => (none k p).elim)
    exact fun n hn => (const n hn).mpr ⟨0,rfl⟩

theorem collatz_iff_sparse_callbacks (raw : Raw) (bounds : Bounds) :
    (∀ n,0<n→ReachesOne n) ↔
    ∀ k,S (B k) → ∀ P : ℕ→Prop, (∀ a,P a↔P (shortcutStep a)) → Callback P k := by
  classical
  rw [collatz_iff_no_sparse_pivots raw bounds]
  constructor
  · intro noPivot k sp
    apply (joined_iff_callback raw bounds sp).mp
    exact Classical.byContradiction fun h => noPivot k ⟨sp,h⟩
  · intro all k p
    exact p.2 ((joined_iff_callback raw bounds p.1).mpr (all k p.1))

def SparseForest (x y : ℕ) := EqvGen
  (fun a b => b=shortcutStep a ∨ ∃ i,SparsePivot i ∧ a=B i ∧ b=U i) x y

theorem spans_positive (raw : Raw) (bounds : Bounds) {x y : ℕ}
    (xp : 0<x) (yp : 0<y) : SparseForest x y := by
  have eq : Equivalence SparseForest := EqvGen.is_equivalence _
  have move {a b : ℕ} (p : SparseForest a b) : SparseForest x a ↔ SparseForest x b :=
    ⟨fun h => eq.trans h p,fun h => eq.trans h (eq.symm p)⟩
  have hp : ∀ a,SparseForest x a↔SparseForest x (shortcutStep a) := fun _ => move (.rel _ _ (Or.inl rfl))
  have gate : ∀ k,SparsePivot k→(SparseForest x (B k)↔SparseForest x (U k)) :=
    fun k p => move (.rel _ _ (Or.inr ⟨k,p,rfl,rfl⟩))
  have const := (constant_iff_sparse_pivots raw bounds hp).mpr gate
  exact (const y yp).mpr ((const x xp).mp (eq.refl _))

theorem ordinary_pivot_on_sparse {k : ℕ} (sp : S (B k)) (p : Pivot k) : SparsePivot k := by
  refine ⟨sp,fun path => p (EqvGen.mono (r:=SparseEdge k) (p:=Edge k) ?_ _ _ path)⟩
  intro a b e
  rcases e with t|⟨j,jk,_,la,lb⟩
  · exact Or.inl t
  · exact Or.inr ⟨j,jk,la,lb⟩

#print axioms joined_iff_callback
#print axioms collatz_iff_sparse_callbacks
#print axioms constant_iff_sparse_pivots
#print axioms spans_positive
end CollatzConjecture.TriplingSparseRankedPivots
