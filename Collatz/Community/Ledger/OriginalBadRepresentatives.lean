import Collatz.Community.Ledger.OriginalPhysicalComponents
namespace CollatzConjecture.OriginalBadRepresentatives
open Function
open OriginalPhysicalComponents (rep bad)
open private least from Collatz.Community.Ledger.OriginalPhysicalComponents

theorem step_pos (n : ℕ) : (0<n) ↔ 0<shortcutStep n := by
  unfold shortcutStep
  split <;> simp_all [Nat.even_iff] <;> omega
theorem joined_pos {x y : ℕ} (h : OriginalPhysicalComponents.Joined x y) : (0<x)↔0<y := by
  have iter (n k : ℕ) : (0<n)↔0<shortcutStep^[k] n := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply'];exact ih.trans (step_pos _)
  obtain ⟨i,j,eq⟩:=h
  exact (iter x i).trans (eq ▸ (iter y j).symm)
theorem mem {X a : ℕ} : a∈bad X ↔ 0<a ∧ a≤X ∧ rep a=a ∧ ¬ReachesOne a := by
  rw [OriginalPhysicalComponents.bad_iff]
  constructor
  · rintro ⟨n,pos,limit,failed,rfl⟩
    have hit:=OriginalPhysicalComponents.hit n
    have fixed:= (OriginalPhysicalComponents.rep_iff.mpr hit).symm
    refine ⟨(joined_pos hit).mp pos,(least (show OriginalPhysicalComponents.Joined n n from ⟨0,0,rfl⟩)).trans limit,fixed,?_⟩
    intro later
    exact failed (OriginalPhysicalComponents.basin.mp (fixed.symm.trans (OriginalPhysicalComponents.basin.mpr later)))
  · rintro ⟨pos,limit,fixed,failed⟩;exact ⟨a,pos,limit,failed,fixed⟩
#print axioms mem
end CollatzConjecture.OriginalBadRepresentatives
