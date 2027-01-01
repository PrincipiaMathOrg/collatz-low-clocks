/- R329 merged chunks group 23 chunks [9]: leaves+tables, identical
   declarations/statements to the individual chunk files, merged
   4-at-a-time to cut poller submissions (merge audit 2026-12-12).
   No callback discharged by this file alone. -/
import Collatz.Community.Ledger.R329ForestData
import Collatz.Community.Ledger.R329HelperIndex

namespace R329Forest
/- R329 forest leaves group 23 chunk 9
   (10 of 410 group leaves, 43
   distinct helpers; signed paths over local endpoint table,
   BFS-generated and exact-replayed).  Standalone apart from
   R329ForestData.  No callback discharged by this file alone. -/


/- Local endpoint table: (compact helper index, normalized arms). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def table23_09 : Array (Nat × (Form × Form)) := #[
    (1, ((546565128502, 847288609443), (398445978677282, 617673396283947))),
    (6, ((546565128502, 847288609443), (10758041424289799, 16677181699666569))),
    (10, ((1639695385507, 2541865828329), (3586013808097648, 5559060566555523))),
    (12, ((290467118455826030, 450283905890997363), (1639695385507, 2541865828329))),
    (23, ((10758041424286580, 16677181699666569), (10758041424286577, 16677181699666569))),
    (55, ((10758041424286600, 16677181699666569), (1195337936031848, 1853020188851841))),
    (66, ((398445978677278, 617673396283947), (1195337936031833, 1853020188851841))),
    (72, ((96822372818578229, 150094635296999121), (132815326225760, 205891132094649))),
    (141, ((10758041424286571, 16677181699666569), (398445978677282, 617673396283947))),
    (177, ((96822372818607254, 150094635296999121), (3586013808096565, 5559060566555523))),
    (213, ((1195337936031830, 1853020188851841), (290467118455734683, 450283905890997363))),
    (243, ((1639695385504, 2541865828329), (290467118455770730, 450283905890997363))),
    (247, ((1639695385504, 2541865828329), (1195337936032022, 1853020188851841))),
    (290, ((14757258469532, 22876792454961), (3586013808096215, 5559060566555523))),
    (296, ((14757258469532, 22876792454961), (10758041424288590, 16677181699666569))),
    (377, ((3586013808096215, 5559060566555523), (290467118455793333, 450283905890997363))),
    (425, ((1195337936031979, 1853020188851841), (290467118455770730, 450283905890997363))),
    (430, ((1195337936032193, 1853020188851841), (871401355367465297, 1350851717672992089))),
    (468, ((1195337936032066, 1853020188851841), (3586013808096197, 5559060566555523))),
    (474, ((132815326225787, 205891132094649), (1195337936032066, 1853020188851841))),
    (483, ((398445978677357, 617673396283947), (32274124272865835, 50031545098999707))),
    (496, ((44271775408595, 68630377364883), (290467118455790347, 450283905890997363))),
    (561, ((32274124272869399, 50031545098999707), (871401355367473547, 1350851717672992089))),
    (568, ((10758041424286579, 16677181699666569), (1195337936031848, 1853020188851841))),
    (634, ((10758041424286802, 16677181699666569), (32274124272860345, 50031545098999707))),
    (653, ((44271775408589, 68630377364883), (398445978677294, 617673396283947))),
    (770, ((44271775408589, 68630377364883), (10758041424286793, 16677181699666569))),
    (791, ((1195337936031869, 1853020188851841), (1195337936031868, 1853020188851841))),
    (800, ((7842612198305088317, 12157665459056928801), (1195337936031869, 1853020188851841))),
    (870, ((44271775408586, 68630377364883), (1195337936031803, 1853020188851841))),
    (871, ((3586013808096067, 5559060566555523), (132815326225781, 205891132094649))),
    (944, ((14757258469534, 22876792454961), (70583509784768203205, 109418989131512359209))),
    (945, ((7842612198305088371, 12157665459056928801), (4919086156510, 7625597484987))),
    (1235, ((2614204066102525997, 4052555153018976267), (398445978677416, 617673396283947))),
    (1456, ((10758041424285760, 16677181699666569), (14757258469529, 22876792454961))),
    (1457, ((132815326225751, 205891132094649), (96822372818571644, 150094635296999121))),
    (1462, ((32274124272857000, 50031545098999707), (14757258469528, 22876792454961))),
    (1470, ((132815326225751, 205891132094649), (1195337936031746, 1853020188851841))),
    (1530, ((1195337936031748, 1853020188851841), (96822372818571551, 150094635296999121))),
    (1582, ((3586013808097642, 5559060566555523), (44271775408613, 68630377364883))),
    (1601, ((96822372818636249, 150094635296999121), (3586013808097643, 5559060566555523))),
    (1609, ((3586013808097646, 5559060566555523), (290467118455909168, 450283905890997363))),
    (1672, ((32274124272869375, 50031545098999707), (32274124272869390, 50031545098999707)))]

def endsAt23_09 (j : Int) : Form × Form :=
  (table23_09.getD (j.natAbs - 1) (0, ((0, 0), (0, 0)))).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leavesChunk23_09 : List (Nat × Nat × List Int) := [
    (471031, 19, [1, -6, 5, -8, -11, -22, 14, -13]),
    (45047, 17, [3, -41, 42, 40]),
    (110583, 17, [3, -41, 42, 40, 32, 34, -31, -13]),
    (28663, 15, [-4, 18, 10, -31, -13]),
    (8183, 16, [2, 23, -43, 18, 10, 36, 35, 14, -19, -20, -31, -13]),
    (40951, 18, [3, -41, 40]),
    (172023, 18, [2, 23, -43, -13]),
    (106487, 17, [1, -9, -30, -28, -29, 33, 15, -21, -31, -13]),
    (24567, 15, [1, -24, 5, 30, 7, -37, -36, 17, -12]),
    (16375, 14, [1, -24, 5, -25, -27, 26, 38, -39, 35, 14, 16, -20, -31, -13])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk23_09_shape :
    leavesChunk23_09.length = 10 ∧
    (leavesChunk23_09.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 28 ∧
        leaf.1 % 32 = 23) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 43)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk23_09_all_local :
    (leavesChunk23_09.all
      (leafCheckImg endsAt23_09)) = true := by
  decide +kernel

/- Global-index leaves (local path indices mapped through table). -/
def leavesGlobal23_09 : List (Nat × Nat × List Int) :=
  leavesChunk23_09.map fun leaf =>
    (leaf.1, leaf.2.1, leaf.2.2.map fun j =>
      if j < 0 then -(table23_09.getD
        (j.natAbs - 1) (0, ((0, 0), (0, 0)))).1
      else (table23_09.getD
        (j.natAbs - 1) (0, ((0, 0), (0, 0)))).1)

theorem table23_09_shape :
    table23_09.size = 43 ∧
    (table23_09.all fun row =>
      decide (1 ≤ row.1 ∧ row.1 ≤ 1885)) = true := by
  decide +kernel

theorem leavesGlobal23_09_all
    (endsAtG : Int -> Form × Form)
    (hnat : ∀ j, endsAtG j = endsAtG (j.natAbs : Int))
    (htab : (table23_09.all fun row =>
      decide (endsAtG (row.1 : Int) = row.2)) = true) :
    (leavesGlobal23_09.all
      (leafCheckImg endsAtG)) = true := by
  rw [List.all_eq_true]
  intro leaf hleaf
  obtain ⟨leaf0, hleaf0, rfl⟩ := List.mem_map.mp hleaf
  have hlocal := List.all_eq_true.mp
    leavesChunk23_09_all_local leaf0 hleaf0
  have hshape := List.all_eq_true.mp
    leavesChunk23_09_shape.2 leaf0 hleaf0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  unfold leafCheckImg at hlocal ⊢
  rw [chainCheckImg_map leaf0.2.2 _ leaf0.1 leaf0.2.1]
  · exact hlocal
  · intro j hj
    have hjshape := List.all_eq_true.mp hshape.2 j hj
    simp only [decide_eq_true_eq] at hjshape
    obtain ⟨row, hrowdef⟩ : ∃ row, row =
        table23_09.getD (j.natAbs - 1)
          (0, ((0, 0), (0, 0))) := ⟨_, rfl⟩
    rw [← hrowdef]
    have hidx : j.natAbs - 1 < table23_09.size := by
      rw [table23_09_shape.1]; omega
    have hrow_eq : row = table23_09[j.natAbs - 1] := by
      rw [hrowdef]
      exact (Array.getElem_eq_getD (0, ((0, 0), (0, 0)))).symm
    have hrowshape := Array.all_eq_true.mp
      table23_09_shape.2 (j.natAbs - 1) hidx
    rw [← hrow_eq] at hrowshape
    simp only [decide_eq_true_eq] at hrowshape
    have htabrow := Array.all_eq_true.mp htab (j.natAbs - 1) hidx
    rw [← hrow_eq] at htabrow
    simp only [decide_eq_true_eq] at htabrow
    unfold endsAt23_09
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

#print axioms leavesChunk23_09_all_local
#print axioms leavesGlobal23_09_all


/- R329 endpoint-table discharge for R329Leaves23_09:
   global endsAt equals the chunk local table, via HelperIndex
   endsAtFast chunk-matched stored-endpoint lookup.
   No callback discharged by this file alone. -/


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem table23_09_endsAt :
    (table23_09.all fun row =>
      decide (endsAt (row.1 : Int) = row.2)) = true :=
  table_endsAt_of_fast
    (by decide +kernel : (table23_09.all fun row =>
      decide (endsAtFast (row.1 : Int) = row.2)) = true)
    table23_09_shape.2

#print axioms table23_09_endsAt


end R329Forest
