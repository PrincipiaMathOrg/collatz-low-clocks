/- R329 merged chunks group 30 chunks [13]: leaves+tables, identical
   declarations/statements to the individual chunk files, merged
   4-at-a-time to cut poller submissions (merge audit 2026-12-12).
   No callback discharged by this file alone. -/
import Collatz.Community.Ledger.R329ForestData
import Collatz.Community.Ledger.R329HelperIndex

namespace R329Forest
/- R329 forest leaves group 30 chunk 13
   (2 of 602 group leaves, 22
   distinct helpers; signed paths over local endpoint table,
   BFS-generated and exact-replayed).  Standalone apart from
   R329ForestData.  No callback discharged by this file alone. -/


/- Local endpoint table: (compact helper index, normalized arms). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def table30_13 : Array (Nat × (Form × Form)) := #[
    (1, ((546565128502, 847288609443), (398445978677282, 617673396283947))),
    (6, ((546565128502, 847288609443), (10758041424289799, 16677181699666569))),
    (29, ((96822372818608175, 150094635296999121), (32274124272869393, 50031545098999707))),
    (246, ((1639695385504, 2541865828329), (10758041424288197, 16677181699666569))),
    (268, ((44271775408601, 68630377364883), (70583509784758430458, 109418989131512359209))),
    (290, ((14757258469532, 22876792454961), (3586013808096215, 5559060566555523))),
    (296, ((14757258469532, 22876792454961), (10758041424288590, 16677181699666569))),
    (379, ((3586013808096215, 5559060566555523), (1195337936032070, 1853020188851841))),
    (468, ((1195337936032066, 1853020188851841), (3586013808096197, 5559060566555523))),
    (470, ((3586013808096196, 5559060566555523), (2614204066102126451, 4052555153018976267))),
    (471, ((70583509784757414311, 109418989131512359209), (3586013808096197, 5559060566555523))),
    (474, ((132815326225787, 205891132094649), (1195337936032066, 1853020188851841))),
    (621, ((1195337936031869, 1853020188851841), (290467118455741712, 450283905890997363))),
    (639, ((10758041424286802, 16677181699666569), (1195337936031869, 1853020188851841))),
    (818, ((132815326225762, 205891132094649), (96822372818580490, 150094635296999121))),
    (871, ((3586013808096067, 5559060566555523), (132815326225781, 205891132094649))),
    (956, ((1195337936032024, 1853020188851841), (3586013808096067, 5559060566555523))),
    (960, ((398445978677341, 617673396283947), (32274124272864586, 50031545098999707))),
    (1045, ((132815326225781, 205891132094649), (2614204066102035374, 4052555153018976267))),
    (1280, ((132815326225787, 205891132094649), (23527836594919476814, 36472996377170786403))),
    (1678, ((290467118455824575, 450283905890997363), (44271775408600, 68630377364883))),
    (1742, ((32274124272869393, 50031545098999707), (10758041424289799, 16677181699666569)))]

def endsAt30_13 (j : Int) : Form × Form :=
  (table30_13.getD (j.natAbs - 1) (0, ((0, 0), (0, 0)))).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leavesChunk30_13 : List (Nat × Nat × List Int) := [
    (15870, 14, [1, 14, 13, -15, 16, 19, -4]),
    (1022, 10, [2, -22, -3, 21, 5, -20, 12, 9, -11, -10, -7, 6, 8, -16, -17, 18, -4])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk30_13_shape :
    leavesChunk30_13.length = 2 ∧
    (leavesChunk30_13.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 28 ∧
        leaf.1 % 32 = 30) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 22)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk30_13_all_local :
    (leavesChunk30_13.all
      (leafCheckImg endsAt30_13)) = true := by
  decide +kernel

/- Global-index leaves (local path indices mapped through table). -/
def leavesGlobal30_13 : List (Nat × Nat × List Int) :=
  leavesChunk30_13.map fun leaf =>
    (leaf.1, leaf.2.1, leaf.2.2.map fun j =>
      if j < 0 then -(table30_13.getD
        (j.natAbs - 1) (0, ((0, 0), (0, 0)))).1
      else (table30_13.getD
        (j.natAbs - 1) (0, ((0, 0), (0, 0)))).1)

theorem table30_13_shape :
    table30_13.size = 22 ∧
    (table30_13.all fun row =>
      decide (1 ≤ row.1 ∧ row.1 ≤ 1885)) = true := by
  decide +kernel

theorem leavesGlobal30_13_all
    (endsAtG : Int -> Form × Form)
    (hnat : ∀ j, endsAtG j = endsAtG (j.natAbs : Int))
    (htab : (table30_13.all fun row =>
      decide (endsAtG (row.1 : Int) = row.2)) = true) :
    (leavesGlobal30_13.all
      (leafCheckImg endsAtG)) = true := by
  rw [List.all_eq_true]
  intro leaf hleaf
  obtain ⟨leaf0, hleaf0, rfl⟩ := List.mem_map.mp hleaf
  have hlocal := List.all_eq_true.mp
    leavesChunk30_13_all_local leaf0 hleaf0
  have hshape := List.all_eq_true.mp
    leavesChunk30_13_shape.2 leaf0 hleaf0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  unfold leafCheckImg at hlocal ⊢
  rw [chainCheckImg_map leaf0.2.2 _ leaf0.1 leaf0.2.1]
  · exact hlocal
  · intro j hj
    have hjshape := List.all_eq_true.mp hshape.2 j hj
    simp only [decide_eq_true_eq] at hjshape
    obtain ⟨row, hrowdef⟩ : ∃ row, row =
        table30_13.getD (j.natAbs - 1)
          (0, ((0, 0), (0, 0))) := ⟨_, rfl⟩
    rw [← hrowdef]
    have hidx : j.natAbs - 1 < table30_13.size := by
      rw [table30_13_shape.1]; omega
    have hrow_eq : row = table30_13[j.natAbs - 1] := by
      rw [hrowdef]
      exact (Array.getElem_eq_getD (0, ((0, 0), (0, 0)))).symm
    have hrowshape := Array.all_eq_true.mp
      table30_13_shape.2 (j.natAbs - 1) hidx
    rw [← hrow_eq] at hrowshape
    simp only [decide_eq_true_eq] at hrowshape
    have htabrow := Array.all_eq_true.mp htab (j.natAbs - 1) hidx
    rw [← hrow_eq] at htabrow
    simp only [decide_eq_true_eq] at htabrow
    unfold endsAt30_13
    rw [← hrowdef]
    constructor
    · by_cases hjneg : j < 0 <;> simp [hjneg] <;> omega
    · by_cases hjneg : j < 0
      · simp only [hjneg, ite_true]
        rw [hnat]
        have habs : (-(row.1 : Int)).natAbs = row.1 := by
          rw [Int.natAbs_neg, Int.natAbs_natCast]
        rw [habs]
        exact htabrow
      · simp only [hjneg, ite_false]
        rw [hnat, Int.natAbs_natCast]
        exact htabrow

#print axioms leavesChunk30_13_all_local
#print axioms leavesGlobal30_13_all


/- R329 endpoint-table discharge for R329Leaves30_13:
   global endsAt equals the chunk local table, via HelperIndex
   endsAtFast chunk-matched stored-endpoint lookup.
   No callback discharged by this file alone. -/


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem table30_13_endsAt :
    (table30_13.all fun row =>
      decide (endsAt (row.1 : Int) = row.2)) = true :=
  table_endsAt_of_fast
    (by decide +kernel : (table30_13.all fun row =>
      decide (endsAtFast (row.1 : Int) = row.2)) = true)
    table30_13_shape.2

#print axioms table30_13_endsAt


end R329Forest
