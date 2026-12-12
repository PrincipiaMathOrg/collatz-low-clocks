import Collatz.Community.Ledger.TriplingReceiverUnionGraph
import Mathlib.Data.Finset.Interval
namespace CollatzConjecture.OriginalPhysicalComponents
open Function Finset
def Joined (x y : ℕ) : Prop := ∃ i j,shortcutStep^[i] x=shortcutStep^[j] y
private theorem refl (x : ℕ) : Joined x x := ⟨0,0,rfl⟩
private theorem symm {x y : ℕ} (e : Joined x y) : Joined y x := by
  obtain ⟨i,j,h⟩:=e;exact ⟨j,i,h.symm⟩
private theorem trans {x y z : ℕ} (a : Joined x y) (b : Joined y z) : Joined x z :=
  (TriplingReceiverUnionGraph.eqvGen_iff_meet _ _ _).mp
    (.trans _ _ _ ((TriplingReceiverUnionGraph.eqvGen_iff_meet _ _ _).mpr a)
    ((TriplingReceiverUnionGraph.eqvGen_iff_meet _ _ _).mpr b))
private theorem exists_endpoint (x : ℕ) : ∃ y,Joined x y := ⟨x,refl x⟩
noncomputable def rep (x : ℕ) : ℕ := by classical exact Nat.find (exists_endpoint x)
theorem hit (x : ℕ) : Joined x (rep x) := by classical exact Nat.find_spec (exists_endpoint x)
private theorem least {x y : ℕ} (joined : Joined x y) : rep x≤y := by
  classical exact Nat.find_min' (exists_endpoint x) joined
theorem rep_iff {x y : ℕ} : rep x=rep y ↔ Joined x y := by
  constructor
  · intro eq
    have a:=hit x
    rw [eq] at a
    exact trans a (symm (hit y))
  · intro e
    exact Nat.le_antisymm (least (trans e (hit y))) (least (trans (symm e) (hit x)))
theorem step (x : ℕ) : rep x=rep (shortcutStep x) := rep_iff.mpr ⟨1,0,rfl⟩
theorem basin {x : ℕ} : rep x=rep 1 ↔ ReachesOne x := by
  rw [rep_iff]
  constructor
  · rintro ⟨i,j,eq⟩
    have inv (n : ℕ) : ReachesOne n↔ReachesOne (shortcutStep n) := by
      rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
      exact (shortcutReachesOne_step_iff n).symm
    have iter (n k : ℕ) : ReachesOne n↔ReachesOne (shortcutStep^[k] n) := by
      induction k with
      | zero => rfl
      | succ k ih =>rw [iterate_succ_apply'];exact ih.trans (inv _)
    exact (iter x i).mpr (eq ▸ (iter 1 j).mp ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩))
  · intro ok
    obtain ⟨i,hi⟩:=(reachesOne_iff_shortcut x).mp ok
    exact ⟨i,0,hi⟩
noncomputable def classes (X : ℕ) : Finset ℕ := (Icc 1 X).image rep
noncomputable def bad (X : ℕ) : Finset ℕ := (classes X).erase (rep 1)
theorem bad_iff {X v : ℕ} : v∈bad X ↔ ∃ n,0<n ∧ n≤X ∧ ¬ReachesOne n ∧ rep n=v := by
  simp only [bad,classes,mem_erase,mem_image,mem_Icc]
  constructor
  · rintro ⟨diff,n,⟨lo,hi⟩,rfl⟩
    exact ⟨n,lo,hi,fun h=>diff (basin.mpr h),rfl⟩
  · rintro ⟨n,lo,hi,fail,rfl⟩
    exact ⟨fun e=>fail (basin.mp e),n,⟨lo,hi⟩,rfl⟩
theorem card_bad {X : ℕ} (pos : 0<X) : (bad X).card=(classes X).card-1 := by
  have mem : rep 1∈classes X := mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,pos⟩,rfl⟩
  exact card_erase_of_mem mem
#print axioms rep_iff
#print axioms basin
#print axioms bad_iff
end CollatzConjecture.OriginalPhysicalComponents
