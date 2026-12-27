import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Iterate
namespace CollatzConjecture.BatchOrdinarySegments
open Function
variable {α : Type*} (T : α→α)
def Meet (x y : α) := ∃ i j : ℕ,T^[i] x=T^[j] y

theorem refl (x : α) : Meet T x x := ⟨0,0,rfl⟩
theorem symm {x y : α} (h : Meet T x y) : Meet T y x := by
  obtain ⟨i,j,e⟩:=h;exact ⟨j,i,e.symm⟩
theorem trans {x y z : α} (a : Meet T x y) (b : Meet T y z) : Meet T x z := by
  obtain ⟨i,j,e⟩:=a
  obtain ⟨k,l,f⟩:=b
  refine ⟨k+i,j+l,?_⟩
  calc T^[k+i] x = T^[k] (T^[i] x) := iterate_add_apply ..
       _ = T^[k] (T^[j] y) := congrArg _ e
       _ = T^[j] (T^[k] y) := (iterate_add_apply ..).symm.trans ((Nat.add_comm k j) ▸ iterate_add_apply T j k y)
       _ = T^[j] (T^[l] z) := congrArg _ f
       _ = T^[j+l] z := (iterate_add_apply ..).symm
theorem ordinary_iff (x y : α) : Relation.EqvGen (fun m n=>T m=n) x y ↔ Meet T x y := by
  constructor
  · intro proof
    induction proof with
    | rel a b e=>exact ⟨1,0,e⟩
    | refl a=>exact refl T a
    | symm a b _ ih=>exact symm T ih
    | trans a b c _ _ ih jk=>exact trans T ih jk
  · rintro ⟨i,j,e⟩
    have toIter (n : ℕ) (a : α) : Relation.EqvGen (fun m q=>T m=q) a (T^[n] a) := by
      induction n with
      | zero=>exact .refl _
      | succ n ih=>rw [iterate_succ_apply'];exact .trans _ _ _ ih (.rel _ _ rfl)
    have a:=toIter i x;rw [e] at a
    exact .trans _ _ _ a (.symm _ _ (toIter j y))
#print axioms ordinary_iff
end CollatzConjecture.BatchOrdinarySegments
