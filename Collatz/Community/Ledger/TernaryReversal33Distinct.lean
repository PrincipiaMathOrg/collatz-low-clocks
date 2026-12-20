import Collatz.Community.Ledger.TernaryReversal33Book
import Collatz.Community.Ledger.TernaryReversal30Book
namespace CollatzConjecture.TernaryReversal33Distinct
open PositiveReversalCells (Cell)
set_option maxRecDepth 90000
set_option maxHeartbeats 20000000

def apart (x y : Cell) : Bool :=
  if x.parent.2 ≤ y.parent.2 then
    decide (x.parent.2∣y.parent.2 ∧ y.parent.1%x.parent.2≠x.parent.1)
  else
    decide (y.parent.2∣x.parent.2 ∧ x.parent.1%y.parent.2≠y.parent.1)

theorem excludes {x y : Cell} (h : apart x y=true) {b : ℕ} (hx : b%x.parent.2=x.parent.1) :
    b%y.parent.2≠y.parent.1 := by
  intro hy
  unfold apart at h;split at h
  · obtain ⟨dvd,ne⟩:=of_decide_eq_true h
    apply ne;rw [←hy,Nat.mod_mod_of_dvd _ dvd,hx]
  obtain ⟨dvd,ne⟩:=of_decide_eq_true h
  apply ne;rw [←hx,Nat.mod_mod_of_dvd _ dvd,hy]

def checked (xs : List Cell) : Bool :=
  match xs with
  | [] => true
  | x::rest => rest.all (apart x) && checked rest

theorem pairwise {xs : List Cell} (yes : checked xs=true) :
    xs.Pairwise (fun x y => apart x y=true) := by
  induction xs with
  | nil=>exact List.Pairwise.nil
  | cons x xs ih=>
    obtain ⟨all,tail⟩:=Bool.and_eq_true_iff.mp yes
    exact List.Pairwise.cons (List.all_eq_true.mp all) (ih tail)

theorem distinct : (TernaryReversal30Book.rows ++ TernaryReversal33Book.rows).Pairwise (fun x y => apart x y=true) :=
  pairwise (by decide +kernel)

theorem baseline_misses {b : ℕ} (h : TernaryReversal33Book.covers b=true) :
    TernaryReversal30Book.covers b=false := by
  apply Bool.eq_false_iff.mpr
  intro old
  obtain ⟨w,mw,hit⟩:=List.any_eq_true.mp h
  obtain ⟨z,mz,prior⟩:=List.any_eq_true.mp old
  have sep := (List.pairwise_append.mp distinct).2.2 z mz w mw
  exact excludes sep (beq_iff_eq.mp prior) (beq_iff_eq.mp hit)

theorem level : (TernaryReversal30Book.rows ++ TernaryReversal33Book.rows).all
    (fun w=>decide (w.parent.2∣7625597484987))=true := by decide +kernel

theorem mass : ((TernaryReversal30Book.rows ++ TernaryReversal33Book.rows).map
    (fun w=>7625597484987/w.parent.2)).sum=570095 := by decide +kernel
#print axioms distinct
#print axioms mass
end CollatzConjecture.TernaryReversal33Distinct
