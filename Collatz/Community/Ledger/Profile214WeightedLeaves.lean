import Collatz.Community.Ledger.TriplingProfile214Words
import Collatz.Community.Ledger.Return214Cylinders
import Collatz.Community.Ledger.OneFamilyEvenCoverLow0
import Mathlib.Analysis.Real.Sqrt
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

namespace CollatzConjecture.Profile214WeightedLeaves
open Function TriplingAffineRoute
open TriplingProfile214 (Q target_iff toOne toOne_sound unpack look)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000

structure Cell where
  a : ℕ
  s : ℕ
  w : ℕ

structure Route where
  cell : Cell
  left : ℕ
  right : ℕ

structure OldReturn where
  cell : Cell
  donor : Form

def routes0 : List Route := [
  ⟨⟨5664, 20736, 304⟩, 337, 521⟩,
  ⟨⟨8256, 20736, 304⟩, 337, 521⟩,
  ⟨⟨18624, 20736, 304⟩, 337, 521⟩,
  ⟨⟨13440, 20736, 304⟩, 337, 521⟩,
  ⟨⟨19920, 20736, 304⟩, 337, 521⟩,
  ⟨⟨608, 20736, 15⟩, 162, 493⟩,
  ⟨⟨2912, 20736, 15⟩, 162, 493⟩,
  ⟨⟨16736, 20736, 15⟩, 162, 493⟩,
  ⟨⟨12128, 20736, 15⟩, 162, 493⟩,
  ⟨⟨19040, 20736, 15⟩, 162, 493⟩,
  ⟨⟨896, 20736, 15⟩, 104, 150⟩,
  ⟨⟨14720, 20736, 15⟩, 104, 150⟩,
  ⟨⟨3200, 20736, 15⟩, 104, 150⟩,
  ⟨⟨10112, 124416, 12946⟩, 1437, 1438⟩,
  ⟨⟨72320, 124416, 12946⟩, 1437, 1438⟩,
  ⟨⟨30848, 62208, 15⟩, 104, 150⟩,
  ⟨⟨51584, 62208, 15⟩, 104, 150⟩,
  ⟨⟨17024, 20736, 15⟩, 104, 150⟩,
  ⟨⟨5504, 20736, 15⟩, 104, 150⟩,
  ⟨⟨19328, 20736, 15⟩, 104, 150⟩,
  ⟨⟨8960, 20736, 15⟩, 104, 150⟩,
  ⟨⟨15872, 20736, 15⟩, 104, 150⟩,
  ⟨⟨4352, 20736, 15⟩, 104, 150⟩,
  ⟨⟨6656, 20736, 15⟩, 104, 150⟩,
  ⟨⟨13568, 20736, 15⟩, 104, 150⟩,
  ⟨⟨20480, 20736, 911⟩, 2504, 2505⟩,
  ⟨⟨118880, 124416, 810⟩, 2717, 2718⟩,
  ⟨⟨12896, 124416, 405⟩, 1444, 1445⟩,
  ⟨⟨95840, 124416, 405⟩, 1444, 1445⟩,
  ⟨⟨717344, 746496, 720⟩, 113, 114⟩,
  ⟨⟨250784, 746496, 720⟩, 113, 114⟩,
  ⟨⟨64160, 746496, 720⟩, 113, 114⟩]

def routes1 : List Route := [
  ⟨⟨2755232, 4478976, 405⟩, 2834, 2835⟩,
  ⟨⟨56960, 124416, 405⟩, 694, 1487⟩,
  ⟨⟨98432, 124416, 405⟩, 694, 1487⟩,
  ⟨⟨17792, 124416, 810⟩, 704, 705⟩,
  ⟨⟨100736, 124416, 810⟩, 704, 705⟩,
  ⟨⟨38528, 124416, 810⟩, 704, 705⟩,
  ⟨⟨80000, 124416, 810⟩, 704, 705⟩,
  ⟨⟨5360, 20736, 1214⟩, 504, 632⟩,
  ⟨⟨12272, 20736, 1214⟩, 504, 632⟩,
  ⟨⟨1904, 20736, 1214⟩, 504, 632⟩,
  ⟨⟨15728, 20736, 1214⟩, 504, 632⟩,
  ⟨⟨20048, 20736, 1214⟩, 504, 2492⟩,
  ⟨⟨13928, 20736, 38⟩, 1236, 1237⟩,
  ⟨⟨3560, 20736, 38⟩, 1236, 1237⟩,
  ⟨⟨440, 20736, 5⟩, 483, 484⟩,
  ⟨⟨3896, 6912, 5⟩, 483, 484⟩,
  ⟨⟨25208, 41472, 19⟩, 2566, 2567⟩,
  ⟨⟨9080, 62208, 5⟩, 483, 484⟩,
  ⟨⟨50552, 62208, 5⟩, 483, 484⟩,
  ⟨⟨15992, 20736, 5⟩, 483, 484⟩,
  ⟨⟨55988, 124416, 405⟩, 692, 693⟩,
  ⟨⟨97460, 124416, 405⟩, 692, 693⟩,
  ⟨⟨4148, 124416, 405⟩, 692, 693⟩,
  ⟨⟨87092, 124416, 405⟩, 692, 693⟩,
  ⟨⟨2228, 20736, 15⟩, 96, 97⟩,
  ⟨⟨9140, 124416, 19⟩, 2634, 2635⟩,
  ⟨⟨29876, 62208, 15⟩, 96, 97⟩,
  ⟨⟨50612, 62208, 15⟩, 96, 97⟩,
  ⟨⟨12596, 20736, 15⟩, 96, 97⟩,
  ⟨⟨19508, 62208, 15⟩, 96, 97⟩,
  ⟨⟨60980, 62208, 15⟩, 96, 97⟩,
  ⟨⟨8276, 20736, 15⟩, 96, 97⟩]

def routes2 : List Route := [
  ⟨⟨15188, 20736, 15⟩, 96, 97⟩,
  ⟨⟨4820, 20736, 15⟩, 96, 97⟩,
  ⟨⟨18644, 20736, 15⟩, 96, 97⟩,
  ⟨⟨16916, 124416, 12946⟩, 1453, 1454⟩,
  ⟨⟨37652, 62208, 15⟩, 96, 97⟩,
  ⟨⟨58388, 62208, 15⟩, 96, 97⟩,
  ⟨⟨6548, 62208, 15⟩, 96, 97⟩,
  ⟨⟨27284, 62208, 15⟩, 96, 97⟩,
  ⟨⟨110228, 124416, 12946⟩, 1453, 1454⟩,
  ⟨⟨3380, 20736, 15⟩, 96, 97⟩,
  ⟨⟨10292, 20736, 15⟩, 96, 97⟩,
  ⟨⟨13748, 20736, 15⟩, 96, 97⟩,
  ⟨⟨20660, 20736, 15⟩, 96, 97⟩,
  ⟨⟨51908, 1492992, 6⟩, 2810, 2811⟩,
  ⟨⟨8708, 41472, 8⟩, 536, 537⟩,
  ⟨⟨36356, 41472, 8⟩, 536, 537⟩,
  ⟨⟨84164, 124416, 68⟩, 211, 212⟩,
  ⟨⟨21956, 124416, 68⟩, 211, 212⟩,
  ⟨⟨99716, 124416, 68⟩, 211, 212⟩,
  ⟨⟨37508, 124416, 68⟩, 211, 212⟩,
  ⟨⟨27140, 41472, 8⟩, 536, 537⟩,
  ⟨⟨40964, 124416, 8⟩, 536, 537⟩,
  ⟨⟨123908, 124416, 8⟩, 536, 537⟩,
  ⟨⟨60836, 124416, 68⟩, 211, 212⟩,
  ⟨⟨123044, 124416, 68⟩, 211, 212⟩,
  ⟨⟨137348, 248832, 76⟩, 2749, 2750⟩,
  ⟨⟨100268, 746496, 1619⟩, 2778, 14⟩,
  ⟨⟨10700, 20736, 152⟩, 2304, 2305⟩,
  ⟨⟨306188, 746496, 720⟩, 113, 114⟩,
  ⟨⟨679436, 746496, 720⟩, 113, 114⟩,
  ⟨⟨119564, 746496, 720⟩, 113, 114⟩,
  ⟨⟨586124, 746496, 720⟩, 113, 114⟩]

def routes3 : List Route := [
  ⟨⟨212876, 746496, 720⟩, 113, 114⟩,
  ⟨⟨26252, 746496, 720⟩, 113, 114⟩,
  ⟨⟨399500, 746496, 720⟩, 113, 114⟩,
  ⟨⟨6092, 124416, 405⟩, 694, 1431⟩,
  ⟨⟨89036, 124416, 405⟩, 694, 1431⟩,
  ⟨⟨89996, 124416, 68⟩, 211, 212⟩,
  ⟨⟨27788, 124416, 68⟩, 211, 212⟩,
  ⟨⟨69260, 248832, 183⟩, 720, 721⟩,
  ⟨⟨78476, 248832, 183⟩, 720, 721⟩,
  ⟨⟨493196, 746496, 183⟩, 720, 721⟩,
  ⟨⟨742028, 746496, 183⟩, 720, 721⟩,
  ⟨⟨58892, 124416, 68⟩, 211, 212⟩,
  ⟨⟨121100, 124416, 68⟩, 211, 212⟩,
  ⟨⟨7628, 20736, 15⟩, 104, 670⟩,
  ⟨⟨14540, 20736, 15⟩, 104, 670⟩,
  ⟨⟨4172, 20736, 15⟩, 104, 670⟩,
  ⟨⟨17996, 20736, 15⟩, 104, 670⟩,
  ⟨⟨101804, 248832, 15⟩, 2743, 2744⟩,
  ⟨⟨22316, 41472, 15⟩, 963, 964⟩,
  ⟨⟨17708, 41472, 15⟩, 963, 964⟩,
  ⟨⟨123692, 124416, 15⟩, 963, 964⟩,
  ⟨⟨2156, 20736, 15⟩, 162, 641⟩,
  ⟨⟨9068, 20736, 15⟩, 162, 641⟩,
  ⟨⟨6764, 20736, 15⟩, 162, 641⟩,
  ⟨⟨20588, 20736, 15⟩, 162, 641⟩,
  ⟨⟨61244, 746496, 720⟩, 113, 114⟩,
  ⟨⟨14588, 746496, 720⟩, 113, 114⟩,
  ⟨⟨284, 20736, 15⟩, 857, 858⟩,
  ⟨⟨10652, 20736, 15⟩, 857, 858⟩,
  ⟨⟨5468, 20736, 15⟩, 857, 858⟩,
  ⟨⟨512882, 746496, 899⟩, 305, 306⟩,
  ⟨⟨139634, 746496, 899⟩, 305, 306⟩]

def routes4 : List Route := [
  ⟨⟨606194, 746496, 899⟩, 305, 306⟩,
  ⟨⟨232946, 746496, 899⟩, 305, 306⟩,
  ⟨⟨559538, 746496, 899⟩, 305, 306⟩,
  ⟨⟨186290, 746496, 899⟩, 305, 306⟩,
  ⟨⟨372914, 746496, 899⟩, 305, 306⟩,
  ⟨⟨746162, 746496, 899⟩, 305, 306⟩,
  ⟨⟨1086, 746496, 17261⟩, 2772, 2773⟩,
  ⟨⟨249713, 746496, 1619⟩, 1519, 1520⟩,
  ⟨⟨622961, 746496, 1619⟩, 1519, 1520⟩,
  ⟨⟨18249, 124416, 4⟩, 1455, 1456⟩,
  ⟨⟨225609, 373248, 4⟩, 1455, 1456⟩,
  ⟨⟨8709, 20736, 607⟩, 2263, 2264⟩,
  ⟨⟨181149, 373248, 17261⟩, 557, 558⟩,
  ⟨⟨367773, 373248, 17261⟩, 557, 558⟩,
  ⟨⟨87837, 373248, 17261⟩, 557, 558⟩,
  ⟨⟨274461, 373248, 17261⟩, 557, 558⟩,
  ⟨⟨321117, 373248, 17261⟩, 557, 558⟩,
  ⟨⟨15755, 20736, 15⟩, 162, 933⟩,
  ⟨⟨11147, 20736, 15⟩, 162, 933⟩,
  ⟨⟨6539, 20736, 15⟩, 162, 933⟩,
  ⟨⟨5259, 20736, 304⟩, 2196, 2197⟩,
  ⟨⟨21371, 124416, 135⟩, 992, 993⟩,
  ⟨⟨54683, 746496, 720⟩, 113, 114⟩,
  ⟨⟨427931, 746496, 720⟩, 113, 114⟩,
  ⟨⟨614555, 746496, 720⟩, 113, 114⟩,
  ⟨⟨80663, 124416, 135⟩, 992, 993⟩,
  ⟨⟨312839, 1492992, 304⟩, 1531, 1532⟩,
  ⟨⟨1308167, 1492992, 304⟩, 1531, 1532⟩,
  ⟨⟨84551, 124416, 135⟩, 992, 993⟩,
  ⟨⟨3687, 20736, 607⟩, 71, 72⟩,
  ⟨⟨8871, 20736, 607⟩, 71, 72⟩,
  ⟨⟨19239, 20736, 607⟩, 71, 72⟩]

def routes5 : List Route := [
  ⟨⟨1095, 20736, 607⟩, 71, 72⟩,
  ⟨⟨8007, 62208, 607⟩, 71, 72⟩,
  ⟨⟨49479, 62208, 607⟩, 71, 72⟩,
  ⟨⟨11463, 20736, 607⟩, 71, 72⟩,
  ⟨⟨18375, 20736, 3035⟩, 71, 72⟩,
  ⟨⟨2823, 62208, 607⟩, 71, 72⟩,
  ⟨⟨23559, 62208, 607⟩, 71, 72⟩,
  ⟨⟨130119, 186624, 17261⟩, 1006, 1007⟩,
  ⟨⟨17367, 20736, 22⟩, 948, 949⟩,
  ⟨⟨14487, 62208, 607⟩, 71, 72⟩,
  ⟨⟨35223, 62208, 607⟩, 71, 72⟩,
  ⟨⟨16599, 20736, 22⟩, 948, 949⟩,
  ⟨⟨11223, 20736, 22⟩, 948, 949⟩,
  ⟨⟨24207, 62208, 607⟩, 71, 72⟩,
  ⟨⟨44943, 62208, 607⟩, 71, 72⟩,
  ⟨⟨8655, 62208, 607⟩, 71, 72⟩,
  ⟨⟨29391, 62208, 607⟩, 71, 72⟩,
  ⟨⟨39759, 62208, 607⟩, 71, 72⟩,
  ⟨⟨60495, 62208, 607⟩, 71, 72⟩,
  ⟨⟨879, 62208, 607⟩, 71, 72⟩,
  ⟨⟨21615, 62208, 607⟩, 71, 72⟩,
  ⟨⟨14703, 20736, 607⟩, 71, 72⟩,
  ⟨⟨4335, 20736, 607⟩, 71, 72⟩,
  ⟨⟨31983, 62208, 607⟩, 71, 72⟩,
  ⟨⟨52719, 62208, 607⟩, 71, 72⟩,
  ⟨⟨112623, 186624, 17261⟩, 1006, 1007⟩,
  ⟨⟨19311, 186624, 17261⟩, 1006, 1007⟩,
  ⟨⟨12543, 62208, 607⟩, 71, 72⟩,
  ⟨⟨33279, 62208, 607⟩, 71, 72⟩,
  ⟨⟨115919, 746496, 720⟩, 113, 114⟩]

def routes : List Route := routes0 ++ routes1 ++ routes2 ++ routes3 ++ routes4 ++ routes5

private def old0 : OldReturn := ⟨⟨182, 512, 152⟩, (9370, 6912)⟩

private def old1 : OldReturn := ⟨⟨246, 512, 29⟩, (10234, 6912)⟩

private def old2 : OldReturn := ⟨⟨502, 512, 68⟩, (13690, 6912)⟩

private def old3 : OldReturn := ⟨⟨22, 2048, 1⟩, (27946, 27648)⟩

private def old4 : OldReturn := ⟨⟨40, 2048, 1⟩, (225514, 221184)⟩

private def old5 : OldReturn := ⟨⟨52, 2048, 456⟩, (226810, 221184)⟩

private def old6 : OldReturn := ⟨⟨54, 2048, 1⟩, (28378, 27648)⟩

private def old7 : OldReturn := ⟨⟨310, 2048, 1⟩, (31834, 27648)⟩

private def old8 : OldReturn := ⟨⟨790, 2048, 1⟩, (38314, 27648)⟩

private def old9 : OldReturn := ⟨⟨1064, 2048, 1⟩, (336106, 221184)⟩

private def old10 : OldReturn := ⟨⟨1334, 2048, 1⟩, (45658, 27648)⟩

private def old11 : OldReturn := ⟨⟨1712, 2048, 1⟩, (406090, 221184)⟩

private def old12 : OldReturn := ⟨⟨1814, 2048, 1⟩, (52138, 27648)⟩

private def older : List OldReturn := [old0, old1, old2, old3, old4, old5, old6, old7, old8, old9, old10, old11, old12]

def cells : List Cell := routes.map Route.cell ++ older.map OldReturn.cell

private def atCell (r : Cell) (k : ℕ) : Bool := k % r.s == r.a

def factorOn (cs : List Cell) (k : ℕ) : ℕ :=
  cs.foldr (fun r w => if atCell r k then max r.w w else w) 1

def factor (k : ℕ) : ℕ := factorOn cells k

def rank (c : ℕ) : ℕ := if c%144=10 then factor (c/144)*c else 9*196609*c

private def pa (r : Cell) : ℕ := 10+144*(r.a+r.s)
private def ps (r : Cell) : ℕ := 144*r.s

private def fits (r : Cell) (c : Form) (w : ℕ) : Bool :=
  decide (w*c.1 < r.w*pa r ∧ w*c.2 ≤ r.w*ps r)

private def touches (g : Form) (r : Cell) : Bool :=
  let d:=Nat.gcd (g.2/144) r.s
  g.1/144%d == r.a%d

private def paid (r : Cell) (c : Form) : Bool :=
  decide (c.1%144=10 ∧ c.2%144=0) && fits r c 1 &&
    cells.all (fun dst=> !touches c dst || fits r c dst.w)

private def valid (r : Route) : Bool :=
  decide (r.cell.a<r.cell.s) &&
  toOne 400 (5+72*r.cell.a) && toOne 400 (101+1458*r.cell.a) &&
  (match follow (paid r.cell) (5+72*(r.cell.a+r.cell.s),72*r.cell.s) (unpack 64 (look r.left)),
         follow (paid r.cell) (101+1458*(r.cell.a+r.cell.s),1458*r.cell.s) (unpack 64 (look r.right)) with
   | some x, some y => decide (x=y)
   | _, _ => false)

private theorem factorOn_ge {cs : List Cell} {r : Cell} {k : ℕ} (mem : r∈cs) (matchRow : k%r.s=r.a) :
    r.w≤factorOn cs k := by
  induction cs with
  | nil => simp at mem
  | cons head tail ih =>
    have hm : r=head ∨ r∈tail := List.mem_cons.mp mem
    simp only [factorOn,List.foldr_cons]
    rcases hm with same|rest
    · subst head
      have hit : atCell r k=true := by unfold atCell;exact beq_iff_eq.mpr matchRow
      rw [hit,if_pos rfl]
      exact le_max_left ..
    · split
      · exact (ih rest).trans (le_max_right ..)
      · exact ih rest

private theorem factorOn_mul_lt {cs : List Cell} {k c bound : ℕ} (base : c<bound)
    (cost : ∀ r∈cs, k%r.s=r.a → r.w*c<bound) : factorOn cs k*c<bound := by
  induction cs with
  | nil => simpa [factorOn] using base
  | cons row rest ih =>
    have lt : factorOn rest k*c<bound := ih
      (fun r mem => cost r (List.mem_cons_of_mem row mem))
    simp only [factorOn,List.foldr_cons]
    by_cases hit : atCell row k=true
    · rw [hit,if_pos rfl]
      change max row.w (factorOn rest k)*c<bound
      have rowLt := cost row List.mem_cons_self (by unfold atCell at hit;exact beq_iff_eq.mp hit)
      rcases le_total row.w (factorOn rest k) with low|high
      · rw [max_eq_right low];exact lt
      · rw [max_eq_left high];exact rowLt
    · rw [if_neg hit];exact lt

private theorem factorOn_le {cs : List Cell} {M k : ℕ} (pos : 1≤M)
    (h : ∀ r∈cs,r.w≤M) : factorOn cs k≤M := by
  induction cs with
  | nil => exact pos
  | cons row rest ih =>
    have tail : factorOn rest k≤M := ih (fun r mem=>h r (List.mem_cons_of_mem row mem))
    simp only [factorOn,List.foldr_cons]
    split
    · exact max_le (h row List.mem_cons_self) tail
    · exact tail

private theorem fits_sound {r : Cell} {c : Form} {w t : ℕ} (h : fits r c w=true) :
    w*value c t < r.w*(pa r+ps r*t) := by
  obtain ⟨base,slope⟩:=of_decide_eq_true h
  change w*(c.1+c.2*t)<r.w*(pa r+ps r*t)
  calc
    _ = w*c.1+(w*c.2)*t := by ring
    _ < r.w*pa r+(r.w*ps r)*t := Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t slope)
    _ = _ := by ring

private theorem touches_of_hit {g : Form} {r : Cell} {t : ℕ}
    (h : (g.1/144+(g.2/144)*t)%r.s=r.a) : touches g r=true := by
  let d:=Nat.gcd (g.2/144) r.s
  have left : d∣g.2/144 := Nat.gcd_dvd_left ..
  have right : d∣r.s := Nat.gcd_dvd_right ..
  have eq : (g.1/144+(g.2/144)*t)%d=r.a%d := by rw [←Nat.mod_mod_of_dvd _ right,h]
  obtain ⟨r',shape⟩:=left
  have src : (g.1/144+(g.2/144)*t)%d=(g.1/144)%d := by
    rw [shape,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  change (g.1/144%d==r.a%d)=true
  exact beq_iff_eq.mpr (src.symm.trans eq)

private theorem paid_cost {r : Cell} {g : Form} {t : ℕ} (mem : r∈cells) (normal : r.a<r.s)
    (ok : paid r g=true) :
    rank (value g t) < rank (pa r+ps r*t) := by
  simp only [paid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ar,sr⟩,base⟩,safe⟩:=ok
  let k:=g.1/144+(g.2/144)*t
  have ga : g.1=10+144*(g.1/144) := by omega
  have gs : g.2=144*(g.2/144) := by omega
  have gateForm : value g t=10+144*k := by
    change g.1+g.2*t=10+144*k
    conv_lhs => rw [ga,gs]
    unfold k
    ring
  let kp:=r.a+r.s+r.s*t
  have callerForm : pa r+ps r*t=10+144*kp := by unfold pa ps kp;ring
  have rm : kp%r.s=r.a := by
    have e : kp=r.a+r.s*(1+t) := by unfold kp;ring
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt normal]
  have callerWeight : r.w≤factor kp := factorOn_ge mem rm
  have cheaper : factor k*value g t < r.w*(pa r+ps r*t) := by
    apply factorOn_mul_lt (by simpa using fits_sound (t:=t) base)
    intro dst dstMem actual
    have touch := touches_of_hit (g:=g) (r:=dst) (t:=t) actual
    have accepted := List.all_eq_true.mp safe dst dstMem
    rw [touch] at accepted
    exact fits_sound (by simpa using accepted)
  have lhs : rank (value g t)=factor k*value g t := by
    have residue : (value g t)%144=10 := by rw [gateForm];omega
    have index : (value g t)/144=k := by rw [gateForm];omega
    rw [rank,if_pos residue,index]
  have rhs : rank (pa r+ps r*t)=factor kp*(pa r+ps r*t) := by
    have residue : (pa r+ps r*t)%144=10 := by rw [callerForm];omega
    have index : (pa r+ps r*t)/144=kp := by rw [callerForm];omega
    rw [rank,if_pos residue,index]
  rw [lhs,rhs]
  exact cheaper.trans_le (Nat.mul_le_mul_right _ callerWeight)

private theorem paid_profile {r : Cell} {g : Form} {t : ℕ} (ok : paid r g=true) :
    value g t%144=10 := by
  simp only [paid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ar,sr⟩,_⟩,_⟩:=ok
  change (g.1+g.2*t)%144=10
  rw [Nat.add_mod,Nat.mul_mod,ar,sr,zero_mul,Nat.zero_mod,add_zero]

private theorem route_cell_mem {r : Route} (h : r∈routes) : r.cell∈cells :=
  List.mem_append_left _ (List.mem_map.mpr ⟨r,h,rfl⟩)

private theorem old_cell_mem {r : OldReturn} (h : r∈older) : r.cell∈cells :=
  List.mem_append_right _ (List.mem_map.mpr ⟨r,h,rfl⟩)

private theorem weightBound : cells.all (fun r=>decide (r.w≤17261))=true := by decide +kernel

theorem factor_bound (k : ℕ) : factor k≤17261 :=
  factorOn_le (by decide) (fun r mem=>of_decide_eq_true (List.all_eq_true.mp weightBound r mem))

/-- The off-profile tariff is linear. The target class uses a sublinear representation
of its weighted natural rank. The squared key makes the mixed order well-founded. -/
def potentialKey (c : ℕ) : ℕ := if c%144=10 then rank c else (rank c)^2

noncomputable def potential (c : ℕ) : ℝ := Real.sqrt (potentialKey c)

theorem potential_lt_iff (c B : ℕ) : potential c<potential B ↔ potentialKey c<potentialKey B := by
  change Real.sqrt (potentialKey c : ℝ)<Real.sqrt (potentialKey B : ℝ) ↔ _
  rw [Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg _),Nat.cast_lt]

theorem potential_wf : WellFounded (fun c B : ℕ=>potential c<potential B) :=
  Subrelation.wf (fun h=>(potential_lt_iff _ _).mp h) (measure potentialKey).wf

theorem potential_off_profile {c : ℕ} (off : c%144≠10) :
    potential c=(9*196609*c : ℕ) := by
  rw [potential,potentialKey,if_neg off,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _),rank,if_neg off]

theorem potential_bound {c : ℕ} (profile : c%144=10) :
    potential c≤Real.sqrt ((17261*c : ℕ) : ℝ) := by
  rw [potential,potentialKey,if_pos profile,rank,if_pos profile]
  apply Real.sqrt_le_sqrt
  exact_mod_cast Nat.mul_le_mul_right c (factor_bound (c/144))

private def oldValid (r : OldReturn) : Bool :=
  decide (r.cell.a<r.cell.s) &&
    toOne 400 (5+72*r.cell.a) && toOne 400 (101+1458*r.cell.a) && paid r.cell r.donor

private theorem old_checked : older.all oldValid = true := by decide +kernel

private theorem parameter {r : Cell} {k : ℕ} (hk : k%r.s=r.a) (pos : 0<k/r.s) :
    k=r.a+r.s+r.s*(k/r.s-1) := by
  have e:=Nat.div_add_mod k r.s
  rw [hk] at e
  have d : k/r.s=1+(k/r.s-1) := by omega
  rw [d,Nat.mul_add,Nat.mul_one] at e
  omega

private theorem caller_eq {r : Cell} {k : ℕ} (hk : k%r.s=r.a) (pos : 0<k/r.s) :
    pa r+ps r*(k/r.s-1)=10+144*k := by
  conv_rhs => rw [parameter hk pos]
  unfold pa ps
  ring

private theorem route_sound {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {r : Route} (mem : r∈routes) (ok : valid r=true) {k : ℕ} (hk : k%r.cell.s=r.cell.a)
    (below : ∀ c, c%144=10 → rank c<rank (10+144*k) → Q P c) : Q P (10+144*k) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨normal,b1⟩,b2⟩,words⟩:=ok
  rw [target_iff inv]
  rcases Nat.eq_zero_or_pos (k/r.cell.s) with zero|pos
  · have eq : k=r.cell.a := by have h:=Nat.div_add_mod k r.cell.s;rw [zero,hk,Nat.mul_zero,zero_add] at h;exact h.symm
    rw [eq]
    exact (toOne_sound inv _ _ b1).trans (toOne_sound inv _ _ b2).symm
  · let t:=k/r.cell.s-1
    have money : pa r.cell+ps r.cell*t=10+144*k := caller_eq hk pos
    have payGate : ∀ c : Form, 0<value c t → value c t%9=1 → paid r.cell c=true → Q P (value c t) := by
      intro c _ _ covered
      have cost := paid_cost (t:=t) (route_cell_mem mem) normal covered
      rw [money] at cost
      exact below _ (paid_profile covered) cost
    split at words
    · rename_i x y left right
      have equal : x=y := of_decide_eq_true words
      have lu := walk_label inv payGate _ _ _ left
      have rv := walk_label inv payGate _ _ _ right
      have p := parameter hk pos
      change k=r.cell.a+r.cell.s+r.cell.s*t at p
      have eqL : value (5+72*(r.cell.a+r.cell.s),72*r.cell.s) t=5+72*k := by
        conv_rhs => rw [p]
        simp only [value]
        ring
      have eqR : value (101+1458*(r.cell.a+r.cell.s),1458*r.cell.s) t=101+1458*k := by
        conv_rhs => rw [p]
        simp only [value]
        ring
      rw [eqL] at lu
      rw [eqR,←equal] at rv
      exact lu.trans rv.symm
    · exact absurd words (by simp)

private theorem old_replay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {r : OldReturn} (mem : r∈older) (t : ℕ) (pay : Q P (value r.donor t)) :
    Q P (pa r.cell+ps r.cell*t) := by
  simp only [older,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have shape : pa old0.cell+ps old0.cell*t=10+144*(694+512*t) := by
      unfold old0 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c182m512 inv t pay
  · have shape : pa old1.cell+ps old1.cell*t=10+144*(758+512*t) := by
      unfold old1 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c246m512 inv t pay
  · have shape : pa old2.cell+ps old2.cell*t=10+144*(1014+512*t) := by
      unfold old2 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c502m512 inv t pay
  · have shape : pa old3.cell+ps old3.cell*t=10+144*(2070+2048*t) := by
      unfold old3 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c22m2048 inv t pay
  · have shape : pa old4.cell+ps old4.cell*t=10+144*(2088+2048*t) := by
      unfold old4 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c40m2048 inv t pay
  · have shape : pa old5.cell+ps old5.cell*t=10+144*(2100+2048*t) := by
      unfold old5 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c52m2048 inv t pay
  · have shape : pa old6.cell+ps old6.cell*t=10+144*(2102+2048*t) := by
      unfold old6 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c54m2048 inv t pay
  · have shape : pa old7.cell+ps old7.cell*t=10+144*(2358+2048*t) := by
      unfold old7 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c310m2048 inv t pay
  · have shape : pa old8.cell+ps old8.cell*t=10+144*(2838+2048*t) := by
      unfold old8 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c790m2048 inv t pay
  · have shape : pa old9.cell+ps old9.cell*t=10+144*(3112+2048*t) := by
      unfold old9 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c1064m2048 inv t pay
  · have shape : pa old10.cell+ps old10.cell*t=10+144*(3382+2048*t) := by
      unfold old10 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c1334m2048 inv t pay
  · have shape : pa old11.cell+ps old11.cell*t=10+144*(3760+2048*t) := by
      unfold old11 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c1712m2048 inv t pay
  · have shape : pa old12.cell+ps old12.cell*t=10+144*(3862+2048*t) := by
      unfold old12 pa ps
      ring
    rw [shape]
    exact Return214Cylinders.c1814m2048 inv t pay

private theorem old_sound {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {r : OldReturn} (mem : r∈older) {k : ℕ} (hk : k%r.cell.s=r.cell.a)
    (below : ∀ c, c%144=10 → rank c<rank (10+144*k) → Q P c) : Q P (10+144*k) := by
  have ok := List.all_eq_true.mp old_checked r mem
  simp only [oldValid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨normal,b1⟩,b2⟩,afford⟩:=ok
  rcases Nat.eq_zero_or_pos (k/r.cell.s) with zero|pos
  · have eq : k=r.cell.a := by have h:=Nat.div_add_mod k r.cell.s;rw [zero,hk,Nat.mul_zero,zero_add] at h;exact h.symm
    rw [target_iff inv,eq]
    exact (toOne_sound inv _ _ b1).trans (toOne_sound inv _ _ b2).symm
  · let t:=k/r.cell.s-1
    have money : pa r.cell+ps r.cell*t=10+144*k := caller_eq hk pos
    have lt := paid_cost (t:=t) (old_cell_mem mem) normal afford
    rw [money] at lt
    have outcome := old_replay inv mem t (below _ (paid_profile afford) lt)
    rwa [money] at outcome

def covered (k : ℕ) : Bool := cells.any fun r=>atCell r k

private theorem checked0 : routes0.all valid = true := by decide +kernel
private theorem checked1 : routes1.all valid = true := by decide +kernel
private theorem checked2 : routes2.all valid = true := by decide +kernel
private theorem checked3 : routes3.all valid = true := by decide +kernel
private theorem checked4 : routes4.all valid = true := by decide +kernel
private theorem checked5 : routes5.all valid = true := by decide +kernel

private theorem all_checked : routes.all valid=true := by
  simp only [routes,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,Bool.and_true]

theorem covered_step {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {k : ℕ}
    (hit : covered k=true)
    (below : ∀ c, c%144=10 → rank c<rank (10+144*k) → Q P c) : Q P (10+144*k) := by
  obtain ⟨r,mem,exactHit⟩:=List.any_eq_true.mp hit
  have hk : k%r.s=r.a := beq_iff_eq.mp exactHit
  rcases List.mem_append.mp mem with here|olderHere
  · obtain ⟨route,present,eq⟩:=List.mem_map.mp here
    subst r
    exact route_sound inv present (List.all_eq_true.mp all_checked route present) hk below
  · obtain ⟨record,present,eq⟩:=List.mem_map.mp olderHere
    subst r
    exact old_sound inv present hk below

theorem covered_step_at_potential {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {k : ℕ}
    (hit : covered k=true)
    (below : ∀ c, c%144=10 → potential c<potential (10+144*k) → Q P c) : Q P (10+144*k) := by
  apply covered_step inv hit
  intro c pc lt
  apply below c pc
  apply (potential_lt_iff _ _).mpr
  simpa only [potentialKey,if_pos pc,if_pos (show (10+144*k)%144=10 by omega)] using lt

/-- The accepted pure and previously known below-parent leaves can all be removed at once. -/
theorem all214_of_remaining {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (remaining : ∀ k, covered k=false → Q P (10+144*k)) (k : ℕ) : Q P (10+144*k) := by
  induction k using (measure (fun m : ℕ=>rank (10+144*m))).wf.induction with
  | h k ih =>
    cases test : covered k with
    | false => exact remaining k test
    | true =>
      apply covered_step inv test
      intro c profile cheaper
      have form : c=10+144*(c/144) := by omega
      rw [form] at cheaper ⊢
      exact ih _ cheaper

theorem pure_count : routes.length=190 := by decide +kernel

theorem comparison_criterion :
    (∀ n,0<n → ReachesOne n) ↔
      (∀ k,covered k=false → Q ReachesOne (10+144*k)) := by
  constructor
  · intro all k _
    exact ⟨fun _=>all _ (by omega),fun _=>all _ (by omega)⟩
  · intro remaining
    apply EvenCoverCert.collatz_of_low0
    intro k
    have inv (x : ℕ) : ReachesOne x↔ReachesOne (shortcutStep x) := by
      rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
      exact (shortcutReachesOne_step_iff x).symm
    have proved := all214_of_remaining inv remaining (2 * k)
    change ReachesOne (10 + 144 * (2 * k)) ↔
      ReachesOne (9 * (10 + 144 * (2 * k)) - 1) at proved
    simpa only [show 144 * (2 * k) = 288 * k by ring] using proved

#print axioms factor_bound
#print axioms potential_wf
#print axioms potential_off_profile
#print axioms potential_bound
#print axioms covered_step
#print axioms covered_step_at_potential
#print axioms all214_of_remaining
#print axioms pure_count
#print axioms comparison_criterion
end CollatzConjecture.Profile214WeightedLeaves


/-! The original paper source rule still pays from every non-214 caller at the
weighted 214 potential. The source algorithm, rays and descent cutoff are unchanged. -/

namespace CollatzConjecture.Profile214WeightedPaperSource
open TriplingAffineRoute
open Profile214WeightedLeaves (covered covered_step factor factor_bound potentialKey rank)
open TriplingOneFamilySparseRequests (Q drops drops_sound source parent)

/-- A request under the old numerical interval fits the mixed potential at the
same non-214 caller. -/
theorem request_cheaper {c B : ℕ} (pos : 0 < B) (outside : B % 144 ≠ 10)
    (target : c % 144 = 10) (size : c < (9 * 196609) * B) :
    potentialKey c < potentialKey B := by
  unfold potentialKey rank
  rw [if_pos target, if_neg outside, if_pos target, if_neg outside]
  have cap : factor (c / 144) ≤ (9 * 196609) * B := by
    have numeric := factor_bound (c / 144)
    omega
  calc
    factor (c / 144) * c ≤ ((9 * 196609) * B) * c := Nat.mul_le_mul_right c cap
    _ < ((9 * 196609) * B) * ((9 * 196609) * B) :=
      Nat.mul_lt_mul_of_pos_left size (by positivity)
    _ = ((9 * 196609) * B) ^ 2 := by rw [pow_two]

/-- The original initial-segment proof with its actual rays and source cutoff,
at the new potential and the same caller. -/
theorem interval {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B n : ℕ} (pos : 0 < B) (outside : B % 144 ≠ 10) (pn : 0 < n)
    (cash : n ≤ 9 * B) (below : TriplingAgreementBelowWith potentialKey P B) :
    P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N := n) ?_ n pn le_rfl
  intro x hx le
  cases test : drops x (Nat.size x) x with
  | true => exact drops_sound inv x _ _ test
  | false =>
    apply OneFamilyPaperSourceRule.sourceRule_paperRequests P inv x (by omega)
    intro r mem t src
    obtain ⟨_, h⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
    obtain ⟨pc, profile, bound⟩ := h t
    have callerBound : parent r t < (9 * 196609) * B := by
      rw [src] at bound
      exact bound.trans_le (by omega)
    exact below _ pc (by omega) (request_cheaper pos outside profile callerBound)

/-- Every non-214 comparison is still discharged at the caller's original
linear real tariff. -/
theorem outside_step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (pos : 0 < B) (outside : B % 144 ≠ 10)
    (below : TriplingAgreementBelowWith potentialKey P B) : Q P B := by
  have lo := interval inv pos outside pos (by omega) below
  have hi := interval inv pos outside (n := 9 * B - 1) (by omega) (by omega) below
  exact lo.trans hi.symm

/-- The exact local obligation at the mixed potential. The inequality guard is
at each actual remaining caller. -/
def Remaining : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ k, covered k = false →
      TriplingAgreementBelowWith potentialKey P (10 + 144 * k) → Q P (10 + 144 * k)

/-- Retain every non-214 source discharge and use the selected, verified 214
returns whenever the coverage checker succeeds. -/
theorem rank_step (remaining : Remaining) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (pos : 0 < B)
    (below : TriplingAgreementBelowWith potentialKey P B) : Q P B := by
  by_cases profile : B % 144 = 10
  · have form : B = 10 + 144 * (B / 144) := by omega
    obtain ⟨k, rfl⟩ : ∃ k, B = 10 + 144 * k := ⟨B / 144, form⟩
    cases test : covered k with
    | false => exact remaining P inv k test below
    | true =>
      apply covered_step inv test
      intro c pc cheaper
      have key_lt : potentialKey c < potentialKey (10 + 144 * k) := by
        simpa only [potentialKey, if_pos pc,
          if_pos (show (10 + 144 * k) % 144 = 10 by omega)] using cheaper
      exact below c (by omega) (by omega) key_lt
  · exact outside_step inv pos profile below

/-- Well-founded induction yields the comparisons at the paper's live requests,
then its published source rule yields universal positive convergence. -/
theorem reachesOne_of_remaining (remaining : Remaining) (n : ℕ) (pn : 0 < n) : ReachesOne n := by
  have comparisons (B : ℕ) : 0 < B → Q ReachesOne B := by
    induction B using (measure potentialKey).wf.induction with
    | h B ih =>
      intro pos
      apply rank_step remaining OneFamilyChainEndToEnd.reachesOne_shortcut_invariant pos
      intro c pc _ lt
      exact ih c lt pc
  exact OneFamilyPaperSourceRule.reachesOne_of_S (fun B pos _ => comparisons B pos) n pn

theorem criterion : (∀ n, 0 < n → ReachesOne n) ↔ Remaining := by
  refine ⟨?_, reachesOne_of_remaining⟩
  intro all P inv k _ _
  have label_eq (n : ℕ) (pos : 0 < n) : P n ↔ P 1 := by
    obtain ⟨clock, hit⟩ := (reachesOne_iff_shortcut n).mp (all n pos)
    have label := OneFamilyChainEndToEnd.label_iterate inv clock n
    rwa [hit] at label
  exact (label_eq _ (by omega)).trans (label_eq _ (by omega)).symm

#print axioms request_cheaper
#print axioms interval
#print axioms outside_step
#print axioms rank_step
#print axioms reachesOne_of_remaining
#print axioms criterion
end CollatzConjecture.Profile214WeightedPaperSource
