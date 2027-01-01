import Collatz.Community.Ledger.RayFortyPaidDoors
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
namespace CollatzConjecture.RayFortyPredecessorWall
open Function
open Row314SmallerTransfers (Meets)
open Row314CommonRank (parent)
noncomputable abbrev old := Row314CrossedFloorBatchCriterion.weight
open RayFortyPaidDoors (b x d e)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

private theorem invariant (z a : ℕ) : Meets a z ↔ Meets (shortcutStep a) z := by
  constructor
  · rintro ⟨i,j,eq⟩
    cases i with
    | zero =>
      refine ⟨0,j+1,?_⟩
      simpa only [iterate_succ_apply',iterate_zero_apply] using congrArg shortcutStep eq
    | succ i => exact ⟨i,j,by simpa only [iterate_succ_apply] using eq⟩
  · rintro ⟨i,j,eq⟩
    exact ⟨i+1,j,by simpa only [iterate_succ_apply] using eq⟩

def Same (a b : ℕ) : Prop := ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → (P a ↔ P b)

theorem same_iff (a z : ℕ) : Same a z ↔ Meets a z := by
  constructor
  · intro action
    exact (action (fun n=>Meets n z) (invariant z)).mpr ⟨0,0,rfl⟩
  · rintro ⟨i,j,eq⟩ P inv
    have go (n k : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
    exact (go a i).trans (eq ▸ (go z j).symm)

/-- Both clauses use already cheaper helpers and genuine ordinary contacts
on their opposite arm. They hold for a literal live original source with no
extra valuation, depth, or below assumption. -/
theorem walls {h t : ℕ} (src : ¬Row314PaidCrossed.PaidCrossed old h) (atRay : parent h=b t) :
    ¬Meets (x t) (9*x t-1) ∧ ¬Meets (3*x t-4) (243*x t-1) := by
  have prices := RayFortyPaidDoors.funded Extra t
  have buy (c : ℕ) (pos : 0<c) (unit : c%9=1) (fee : old c<old (b t))
      (lo : Same (b t) c) (hi : Same (9*b t-1) (9*c-1)) : False := by
    apply src
    apply Or.inl
    apply Or.inr;apply Or.inr;apply Or.inl
    exact ⟨c,pos,unit,by simpa only [atRay] using fee,by simpa only [atRay] using (same_iff _ _).mp lo,
      by simpa only [atRay] using (same_iff _ _).mp hi⟩
  constructor
  · intro meeting
    refine buy (e t) (by unfold e;omega) (by unfold e;omega) prices.2 ?_ ?_
    · intro P inv
      obtain ⟨x0,_,_,_,e0,_⟩:=RayFortyPaidDoors.arms inv t
      exact x0.trans (((same_iff _ _).mpr meeting P inv).trans e0.symm)
    · intro P inv
      obtain ⟨_,x1,_,_,_,e1⟩:=RayFortyPaidDoors.arms inv t
      exact x1.trans e1.symm
  · intro meeting
    refine buy (d t) (by unfold d;omega) (by unfold d;omega) prices.1 ?_ ?_
    · intro P inv
      obtain ⟨x0,_,d0,_,_,_⟩:=RayFortyPaidDoors.arms inv t
      exact x0.trans d0.symm
    · intro P inv
      obtain ⟨_,x1,_,d1,_,_⟩:=RayFortyPaidDoors.arms inv t
      exact x1.trans (((same_iff _ _).mpr meeting P inv).trans d1.symm)

private theorem either_fails {a z : ℕ} (no : ¬Meets a z) : ¬ReachesOne a ∨ ¬ReachesOne z := by
  by_cases left : ReachesOne a
  · right;intro right
    obtain ⟨i,hi⟩:=(reachesOne_iff_shortcut a).mp left
    obtain ⟨j,hj⟩:=(reachesOne_iff_shortcut z).mp right
    exact no ⟨i,j,hi.trans hj.symm⟩
  · exact .inl left

theorem smaller_failures {h t : ℕ} (src : ¬Row314PaidCrossed.PaidCrossed old h) (atRay : parent h=b t) :
    ∃ a z, 0<a ∧ a<parent h ∧ 0<z ∧ z<parent h ∧ a≠z ∧
      (a=x t ∨ a=9*x t-1) ∧ (z=3*x t-4 ∨ z=243*x t-1) ∧
      ¬ReachesOne a ∧ ¬ReachesOne z := by
  obtain ⟨l,r⟩:=walls src atRay
  obtain left|left:=either_fails l <;> obtain right|right:=either_fails r
  · refine ⟨x t,3*x t-4,?_,?_,?_,?_,?_,.inl rfl,.inl rfl,left,right⟩
    all_goals simp only [atRay,x,b] <;> omega
  · refine ⟨x t,243*x t-1,?_,?_,?_,?_,?_,.inl rfl,.inr rfl,left,right⟩
    all_goals simp only [atRay,x,b] <;> omega
  · refine ⟨9*x t-1,3*x t-4,?_,?_,?_,?_,?_,.inr rfl,.inl rfl,left,right⟩
    all_goals simp only [atRay,x,b] <;> omega
  · refine ⟨9*x t-1,243*x t-1,?_,?_,?_,?_,?_,.inr rfl,.inr rfl,left,right⟩
    all_goals simp only [atRay,x,b] <;> omega
#print axioms walls
#print axioms smaller_failures
end CollatzConjecture.RayFortyPredecessorWall
