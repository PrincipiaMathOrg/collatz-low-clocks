import Mathlib.Tactic
namespace CollatzConjecture.OriginalSparseBudgetWindows
open Finset
noncomputable def levels (A : ℕ→Prop) (X : ℕ) : Finset ℕ := by classical exact (range X).filter A

theorem disjoint_blocks (A : ℕ→Prop) (l n : ℕ)
    (hits : ∀ j<n,∃ w,l*n+l*j≤w ∧ w<l*n+l*(j+1) ∧ A w) :
    n≤(levels A (2*(l*n))).card := by
  classical
  let pick (j : Fin n) := Classical.choose (hits j j.isLt)
  have fact (j : Fin n) : l*n+l*j≤pick j ∧ pick j<l*n+l*(j+1 : ℕ) ∧ A (pick j) :=
    Classical.choose_spec (hits j j.isLt)
  have narrow (j : Fin n) : pick j<2*(l*n) := by
    have last:=Nat.mul_le_mul_left l (show (j:ℕ)+1≤n from j.isLt)
    have inrange:=(fact j).2.1
    omega
  let map (j : ↥(range n)) : ↥(levels A (2*(l*n))) :=
    let i : Fin n:=⟨j.1,mem_range.mp j.2⟩
    ⟨pick i,mem_filter.mpr ⟨mem_range.mpr (narrow i),(fact i).2.2⟩⟩
  have order {i j : Fin n} (lt : i<j) : pick i<pick j := by
    have nonoverlap:=Nat.mul_le_mul_left l (show (i:ℕ)+1≤j from lt)
    have a:=(fact i).2.1
    have b:=(fact j).1
    omega
  have inj : Function.Injective map := by
    intro i j eq
    have same : pick ⟨i.1,mem_range.mp i.2⟩=pick ⟨j.1,mem_range.mp j.2⟩ := congrArg Subtype.val eq
    apply Subtype.ext
    by_contra! different
    rcases lt_or_gt_of_ne different with less|less
    · exact (order (i:=⟨i.1,mem_range.mp i.2⟩) (j:=⟨j.1,mem_range.mp j.2⟩) less).ne same
    · exact (order (i:=⟨j.1,mem_range.mp j.2⟩) (j:=⟨i.1,mem_range.mp i.2⟩) less).ne same.symm
  simpa only [card_range] using card_le_card_of_injective (f:=map) inj

theorem plateau (A : ℕ→Prop)
    (sparse : ∀ K,∃ base,∀ X,base≤X → K*(levels A X).card≤X) (L start : ℕ) :
    ∃ b,start≤b ∧ ∀ w,b≤w → w<b+L → ¬A w := by
  classical
  by_cases lp : 0<L
  · obtain ⟨base,uniform⟩:=sparse (3*L)
    let n:=base+start+1
    have np : 0<n := by unfold n;omega
    have shift : n≤L*n := Nat.le_mul_of_pos_left _ lp
    have enough : base≤2*(L*n) := by dsimp [n] at shift ⊢;omega
    have bound:=uniform _ enough
    by_contra! fails
    have occupied : ∀ j<n,∃ w,L*n+L*j≤w ∧ w<L*n+L*(j+1) ∧ A w := by
      intro j hj
      have start_le : start≤n := by unfold n;omega
      have inf : start≤L*n+L*j := start_le.trans (shift.trans (Nat.le_add_right ..))
      obtain ⟨w,low,high,inside⟩:=fails _ inf
      exact ⟨w,low,by simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using high,inside⟩
    have many:=disjoint_blocks A L n occupied
    have triple:=Nat.mul_le_mul_left (3*L) many
    have positive:=Nat.mul_pos lp np
    rw [Nat.mul_assoc] at triple
    omega
  · exact ⟨start,le_rfl,fun w lo hi=>by omega⟩
#print axioms plateau
end CollatzConjecture.OriginalSparseBudgetWindows
