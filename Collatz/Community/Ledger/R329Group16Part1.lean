/- R329 merged chunks group 16 chunks [1]: leaves+tables, identical
   declarations/statements to the individual chunk files, merged
   4-at-a-time to cut poller submissions (merge audit 2026-12-12).
   No callback discharged by this file alone. -/
import Collatz.Community.Ledger.R329ForestData
import Collatz.Community.Ledger.R329HelperIndex

namespace R329Forest
/- R329 forest leaves group 16 chunk 1
   (1 of 1 group leaves, 0
   distinct helpers; signed paths over local endpoint table,
   BFS-generated and exact-replayed).  Standalone apart from
   R329ForestData.  No callback discharged by this file alone. -/


/- Local endpoint table: (compact helper index, normalized arms). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def table16_01 : Array (Nat × (Form × Form)) := #[
    ]

def endsAt16_01 (j : Int) : Form × Form :=
  (table16_01.getD (j.natAbs - 1) (0, ((0, 0), (0, 0)))).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leavesChunk16_01 : List (Nat × Nat × List Int) := [
    (16, 5, [])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk16_01_shape :
    leavesChunk16_01.length = 1 ∧
    (leavesChunk16_01.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 28 ∧
        leaf.1 % 32 = 16) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 0)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem leavesChunk16_01_all_local :
    (leavesChunk16_01.all
      (leafCheckImg endsAt16_01)) = true := by
  decide +kernel

/- Global-index leaves (local path indices mapped through table). -/
def leavesGlobal16_01 : List (Nat × Nat × List Int) :=
  leavesChunk16_01.map fun leaf =>
    (leaf.1, leaf.2.1, leaf.2.2.map fun j =>
      if j < 0 then -(table16_01.getD
        (j.natAbs - 1) (0, ((0, 0), (0, 0)))).1
      else (table16_01.getD
        (j.natAbs - 1) (0, ((0, 0), (0, 0)))).1)

theorem table16_01_shape :
    table16_01.size = 0 ∧
    (table16_01.all fun row =>
      decide (1 ≤ row.1 ∧ row.1 ≤ 1885)) = true := by
  decide +kernel

theorem leavesGlobal16_01_all
    (endsAtG : Int -> Form × Form)
    (hnat : ∀ j, endsAtG j = endsAtG (j.natAbs : Int))
    (htab : (table16_01.all fun row =>
      decide (endsAtG (row.1 : Int) = row.2)) = true) :
    (leavesGlobal16_01.all
      (leafCheckImg endsAtG)) = true := by
  rw [List.all_eq_true]
  intro leaf hleaf
  obtain ⟨leaf0, hleaf0, rfl⟩ := List.mem_map.mp hleaf
  have hlocal := List.all_eq_true.mp
    leavesChunk16_01_all_local leaf0 hleaf0
  have hshape := List.all_eq_true.mp
    leavesChunk16_01_shape.2 leaf0 hleaf0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  unfold leafCheckImg at hlocal ⊢
  rw [chainCheckImg_map leaf0.2.2 _ leaf0.1 leaf0.2.1]
  · exact hlocal
  · intro j hj
    have hjshape := List.all_eq_true.mp hshape.2 j hj
    simp only [decide_eq_true_eq] at hjshape
    obtain ⟨row, hrowdef⟩ : ∃ row, row =
        table16_01.getD (j.natAbs - 1)
          (0, ((0, 0), (0, 0))) := ⟨_, rfl⟩
    rw [← hrowdef]
    have hidx : j.natAbs - 1 < table16_01.size := by
      rw [table16_01_shape.1]; omega
    have hrow_eq : row = table16_01[j.natAbs - 1] := by
      rw [hrowdef]
      exact (Array.getElem_eq_getD (0, ((0, 0), (0, 0)))).symm
    have hrowshape := Array.all_eq_true.mp
      table16_01_shape.2 (j.natAbs - 1) hidx
    rw [← hrow_eq] at hrowshape
    simp only [decide_eq_true_eq] at hrowshape
    have htabrow := Array.all_eq_true.mp htab (j.natAbs - 1) hidx
    rw [← hrow_eq] at htabrow
    simp only [decide_eq_true_eq] at htabrow
    unfold endsAt16_01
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

#print axioms leavesChunk16_01_all_local
#print axioms leavesGlobal16_01_all


/- R329 endpoint-table discharge for R329Leaves16_01:
   global endsAt equals the chunk local table, via HelperIndex
   endsAtFast chunk-matched stored-endpoint lookup.
   No callback discharged by this file alone. -/


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem table16_01_endsAt :
    (table16_01.all fun row =>
      decide (endsAt (row.1 : Int) = row.2)) = true :=
  table_endsAt_of_fast
    (by decide +kernel : (table16_01.all fun row =>
      decide (endsAtFast (row.1 : Int) = row.2)) = true)
    table16_01_shape.2

#print axioms table16_01_endsAt


end R329Forest
