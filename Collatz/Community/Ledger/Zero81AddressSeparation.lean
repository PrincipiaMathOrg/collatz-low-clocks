import Collatz.Community.Ledger.Zero81ClassBook
namespace CollatzConjecture.Zero81AddressSeparation
open Zero81ClassBook Zero81HeightThreeCells
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def apart (a b : Cell) : Bool :=
  (a.first%(min a.period b.period)!=b.first%(min a.period b.period)) &&
  (a.k%(min a.stride b.stride)!=b.k%(min a.stride b.stride))
def scan : List Cell → Bool
 | [] => true
 | a::as => as.all (apart a) && scan as
theorem sound {xs : List Cell} (h : scan xs=true) : xs.Pairwise (fun a b=>apart a b=true) := by
  induction xs with
  | nil=>exact .nil
  | cons a as ih=>
    obtain ⟨row,rest⟩:=Bool.and_eq_true_iff.mp h
    exact .cons (List.all_eq_true.mp row) (ih rest)
theorem distinct : rows.Pairwise (fun a b=>apart a b=true) := sound (by decide +kernel : scan rows=true)
#print axioms distinct
end CollatzConjecture.Zero81AddressSeparation
