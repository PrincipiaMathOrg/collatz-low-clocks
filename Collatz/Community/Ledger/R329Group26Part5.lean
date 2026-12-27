/- R329 merged chunks group 26 chunks [17]: leaves+tables, identical
   declarations/statements to the individual chunk files, merged
   4-at-a-time to cut poller submissions (merge audit 2026-12-12).
   No callback discharged by this file alone. -/
import Collatz.Community.Ledger.R329ForestData
import Collatz.Community.Ledger.R329HelperIndex

namespace R329Forest
/- R329 forest leaves group 26 chunk 17
   (16 of 816 group leaves, 39
   distinct helpers; signed paths over local endpoint table,
   BFS-generated and exact-replayed).  Standalone apart from
   R329ForestData.  No callback discharged by this file alone. -/


/- Local endpoint table: (compact helper index, normalized arms). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def table26_17 : Array (Nat × (Form × Form)) := #[
    (1, ((546565128502, 847288609443), (398445978677282, 617673396283947))),
    (2, ((871401355367232107, 1350851717672992089), (546565128502, 847288609443))),
    (19, ((398445978677282, 617673396283947), (32274124272859724, 50031545098999707))),
    (51, ((1195337936031848, 1853020188851841), (871401355367213546, 1350851717672992089))),
    (70, ((871401355367204006, 1350851717672992089), (132815326225760, 205891132094649))),
    (243, ((1639695385504, 2541865828329), (290467118455770730, 450283905890997363))),
    (244, ((1639695385504, 2541865828329), (10758041424288062, 16677181699666569))),
    (246, ((1639695385504, 2541865828329), (10758041424288197, 16677181699666569))),
    (247, ((1639695385504, 2541865828329), (1195337936032022, 1853020188851841))),
    (290, ((14757258469532, 22876792454961), (3586013808096215, 5559060566555523))),
    (315, ((14757258469532, 22876792454961), (1195337936032075, 1853020188851841))),
    (318, ((32274124272867106, 50031545098999707), (44271775408597, 68630377364883))),
    (336, ((1195337936032022, 1853020188851841), (7842612198306095024, 12157665459056928801))),
    (341, ((10758041424288202, 16677181699666569), (871401355367344199, 1350851717672992089))),
    (379, ((3586013808096215, 5559060566555523), (1195337936032070, 1853020188851841))),
    (425, ((1195337936031979, 1853020188851841), (290467118455770730, 450283905890997363))),
    (457, ((23527836594918282962, 36472996377170786403), (32274124272864587, 50031545098999707))),
    (571, ((14757258469529, 22876792454961), (290467118455734602, 450283905890997363))),
    (581, ((132815326225763, 205891132094649), (2614204066101675193, 4052555153018976267))),
    (626, ((3586013808095576, 5559060566555523), (871401355367224924, 1350851717672992089))),
    (645, ((7842612198305025110, 12157665459056928801), (132815326225763, 205891132094649))),
    (726, ((3586013808095557, 5559060566555523), (290467118455739954, 450283905890997363))),
    (769, ((44271775408589, 68630377364883), (3586013808095603, 5559060566555523))),
    (770, ((44271775408589, 68630377364883), (10758041424286793, 16677181699666569))),
    (810, ((132815326225763, 205891132094649), (32274124272860008, 50031545098999707))),
    (815, ((10758041424286730, 16677181699666569), (871401355367225059, 1350851717672992089))),
    (870, ((44271775408586, 68630377364883), (1195337936031803, 1853020188851841))),
    (912, ((32274124272860372, 50031545098999707), (4919086156510, 7625597484987))),
    (956, ((1195337936032024, 1853020188851841), (3586013808096067, 5559060566555523))),
    (959, ((398445978677341, 617673396283947), (290467118455781260, 450283905890997363))),
    (1189, ((10758041424288281, 16677181699666569), (1195337936032031, 1853020188851841))),
    (1196, ((3586013808096094, 5559060566555523), (32274124272864845, 50031545098999707))),
    (1307, ((44271775408594, 68630377364883), (871401355367343160, 1350851717672992089))),
    (1393, ((44271775408594, 68630377364883), (3586013808096091, 5559060566555523))),
    (1397, ((32274124272864838, 50031545098999707), (44271775408594, 68630377364883))),
    (1547, ((96822372818581334, 150094635296999121), (96822372818581328, 150094635296999121))),
    (1637, ((290467118455744060, 450283905890997363), (3586013808095606, 5559060566555523))),
    (1705, ((871401355367343161, 1350851717672992089), (10758041424288188, 16677181699666569))),
    (1783, ((10758041424289223, 16677181699666569), (398445978677381, 617673396283947)))]

def endsAt26_17 (j : Int) : Form × Form :=
  (table26_17.getD (j.natAbs - 1) (0, ((0, 0), (0, 0)))).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leavesChunk26_17 : List (Nat × Nat × List Int) := [
    (6522, 15, [1, 3, -4, 32, 35, 33, 38, -7]),
    (22906, 15, [1, 19, -26, 28, 33, 38, -8]),
    (14714, 14, [-2, 36, -23, 16, -6]),
    (1402, 13, [-2, 36, -23, 24, 28, 33, 38, -7]),
    (5498, 13, [-2, 36, -23, 24, 28, -35, -32, -9]),
    (3450, 14, [-2, -23, 24, 28, 34, 31, -9]),
    (11642, 14, [-2, -23, 24, 28, 34, 31, -7]),
    (7546, 13, [-2, -23, 24, 28, 34, 29, -7]),
    (890, 14, [-2, 36, 37, -27, -9]),
    (9082, 14, [1, -5, -18, 12, 33, 38, -8]),
    (4986, 13, [1, 25, -22, -27, 12, 34, 29, 14, -8]),
    (2938, 13, [1, 11, 12, 33, 38, -8]),
    (7034, 13, [1, -21, -20, -27, 12, 34, 29, 14, -8]),
    (1914, 12, [1, -11, 10, 15, 12, 33, 38, -8]),
    (3962, 12, [1, -39, 12, 34, 31, 30, 17, -13, -9]),
    (250, 8, [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk26_17_shape :
    leavesChunk26_17.length = 16 ∧
    (leavesChunk26_17.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 28 ∧
        leaf.1 % 32 = 26) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 39)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk26_17_all_local :
    (leavesChunk26_17.all
      (leafCheckImg endsAt26_17)) = true := by
  decide +kernel

/- Global-index leaves (local path indices mapped through table). -/
def leavesGlobal26_17 : List (Nat × Nat × List Int) :=
  leavesChunk26_17.map fun leaf =>
    (leaf.1, leaf.2.1, leaf.2.2.map fun j =>
      if j < 0 then -(table26_17.getD
        (j.natAbs - 1) (0, ((0, 0), (0, 0)))).1
      else (table26_17.getD
        (j.natAbs - 1) (0, ((0, 0), (0, 0)))).1)

theorem table26_17_shape :
    table26_17.size = 39 ∧
    (table26_17.all fun row =>
      decide (1 ≤ row.1 ∧ row.1 ≤ 1885)) = true := by
  decide +kernel

theorem leavesGlobal26_17_all
    (endsAtG : Int -> Form × Form)
    (hnat : ∀ j, endsAtG j = endsAtG (j.natAbs : Int))
    (htab : (table26_17.all fun row =>
      decide (endsAtG (row.1 : Int) = row.2)) = true) :
    (leavesGlobal26_17.all
      (leafCheckImg endsAtG)) = true := by
  rw [List.all_eq_true]
  intro leaf hleaf
  obtain ⟨leaf0, hleaf0, rfl⟩ := List.mem_map.mp hleaf
  have hlocal := List.all_eq_true.mp
    leavesChunk26_17_all_local leaf0 hleaf0
  have hshape := List.all_eq_true.mp
    leavesChunk26_17_shape.2 leaf0 hleaf0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  unfold leafCheckImg at hlocal ⊢
  rw [chainCheckImg_map leaf0.2.2 _ leaf0.1 leaf0.2.1]
  · exact hlocal
  · intro j hj
    have hjshape := List.all_eq_true.mp hshape.2 j hj
    simp only [decide_eq_true_eq] at hjshape
    obtain ⟨row, hrowdef⟩ : ∃ row, row =
        table26_17.getD (j.natAbs - 1)
          (0, ((0, 0), (0, 0))) := ⟨_, rfl⟩
    rw [← hrowdef]
    have hidx : j.natAbs - 1 < table26_17.size := by
      rw [table26_17_shape.1]; omega
    have hrow_eq : row = table26_17[j.natAbs - 1] := by
      rw [hrowdef]
      exact (Array.getElem_eq_getD (0, ((0, 0), (0, 0)))).symm
    have hrowshape := Array.all_eq_true.mp
      table26_17_shape.2 (j.natAbs - 1) hidx
    rw [← hrow_eq] at hrowshape
    simp only [decide_eq_true_eq] at hrowshape
    have htabrow := Array.all_eq_true.mp htab (j.natAbs - 1) hidx
    rw [← hrow_eq] at htabrow
    simp only [decide_eq_true_eq] at htabrow
    unfold endsAt26_17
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

#print axioms leavesChunk26_17_all_local
#print axioms leavesGlobal26_17_all


/- R329 endpoint-table discharge for R329Leaves26_17:
   global endsAt equals the chunk local table, via HelperIndex
   endsAtFast chunk-matched stored-endpoint lookup.
   No callback discharged by this file alone. -/


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem table26_17_endsAt :
    (table26_17.all fun row =>
      decide (endsAt (row.1 : Int) = row.2)) = true :=
  table_endsAt_of_fast
    (by decide +kernel : (table26_17.all fun row =>
      decide (endsAtFast (row.1 : Int) = row.2)) = true)
    table26_17_shape.2

#print axioms table26_17_endsAt


end R329Forest
