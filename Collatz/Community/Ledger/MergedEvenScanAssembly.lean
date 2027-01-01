import Collatz.Community.Ledger.MergedEvenScanChunks0
import Collatz.Community.Ledger.MergedEvenScanChunks1
import Collatz.Community.Ledger.MergedEvenScanChunks2
import Collatz.Community.Ledger.MergedEvenScanChunks3
import Collatz.Community.Ledger.MergedEvenScanChunks4

/-!
# Merged equal-clock finite scan: assembly over the 40 chunks.

Individual chunks are in `MergedEvenScanChunks0`--`MergedEvenScanChunks4`
(40 chunks of 250 values of `t` each, `t < 10000`, `B = 82 + 576 * t`).
This module assembles:

* the Boolean scan count `(List.range 10000).countP mergedB = 5976`;
* the pointwise equivalence `Merged (82 + 576 * t) ↔ mergedB t = true`
  for `t < 10000`, bridging the bounded Bool test to the unbounded landed
  `Merged` through the anti-phase exclusion.

Scope: this finite even slice only (`h = 2t < 20000`). Both row-314
callbacks and ChartAsk remain open; no uniform bound is claimed.
-/

namespace CollatzConjecture.MergedEvenScanAssembly

open CollatzConjecture.MergedEvenScan
open CollatzConjecture.OriginalPaidRayResidual
open CollatzConjecture.MergedEvenScanChunks0
open CollatzConjecture.MergedEvenScanChunks1
open CollatzConjecture.MergedEvenScanChunks2
open CollatzConjecture.MergedEvenScanChunks3
open CollatzConjecture.MergedEvenScanChunks4

set_option maxRecDepth 100000 in
/-- All forty chunk propositions. -/
theorem chunks : ∀ k < 40, chunkProp k := by
  intro k hk
  interval_cases k
  · exact chunk_0
  · exact chunk_1
  · exact chunk_2
  · exact chunk_3
  · exact chunk_4
  · exact chunk_5
  · exact chunk_6
  · exact chunk_7
  · exact chunk_8
  · exact chunk_9
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
  · exact chunk_20
  · exact chunk_21
  · exact chunk_22
  · exact chunk_23
  · exact chunk_24
  · exact chunk_25
  · exact chunk_26
  · exact chunk_27
  · exact chunk_28
  · exact chunk_29
  · exact chunk_30
  · exact chunk_31
  · exact chunk_32
  · exact chunk_33
  · exact chunk_34
  · exact chunk_35
  · exact chunk_36
  · exact chunk_37
  · exact chunk_38
  · exact chunk_39

/-- The Boolean scan count over `t < 10000`: exactly `5976`. -/
theorem scan_countP : (List.range 10000).countP mergedB = 5976 := by
  have hmap : (List.range 40).map (fun k => (chunkList k).countP mergedB)
      = (List.range 40).map (fun k => mergedCounts[k]?.getD 0) := by
    apply map_congr'
    intro k hk
    exact (chunks k (List.mem_range.mp hk)).1
  have hsum : ((List.range 40).map (fun k => mergedCounts[k]?.getD 0)).sum = 5976 := by
    decide
  calc (List.range 10000).countP mergedB
      = ((List.range 40).map (fun k => (chunkList k).countP mergedB)).sum :=
        countP_range_chunks mergedB 40
    _ = ((List.range 40).map (fun k => mergedCounts[k]?.getD 0)).sum := by rw [hmap]
    _ = 5976 := hsum

/-- The scan count as a filtered list length. -/
theorem merged_count_list :
    ((List.range 10000).filter (fun t => mergedB t)).length = 5976 := by
  rw [← List.countP_eq_length_filter]
  exact scan_countP

/-- Every `t < 10000` is decided positively by the diagonal test or
negatively by the anti-phase test (the chunk coverage clause). -/
theorem mergedB_or_anti (t : ℕ) (ht : t < 10000) :
    mergedB t = true ∨
      lockAnti 400 (82 + 576 * t) (9 * (82 + 576 * t) - 1) = true := by
  obtain ⟨k, j, hk, hj, rfl⟩ : ∃ k j, k < 40 ∧ j < 250 ∧ t = 250 * k + j :=
    ⟨t / 250, t % 250, by omega, Nat.mod_lt _ (by norm_num), by omega⟩
  exact (chunks k hk).2 j hj

/-- Pointwise equivalence over the whole scan range: the bounded Bool test
agrees with the unbounded landed `Merged`. -/
theorem merged_iff (t : ℕ) (ht : t < 10000) :
    Merged (82 + 576 * t) ↔ mergedB t = true := by
  constructor
  · intro hm
    rcases mergedB_or_anti t ht with h | h
    · exact h
    · exfalso
      obtain ⟨s, -, hanti⟩ := lockAnti_spec h
      exact not_merged_of_anti hanti hm
  · intro h
    obtain ⟨s, -, he⟩ := lockDiag_spec h
    exact ⟨s, he⟩

/-- The scan count over even heights `h = 2t < 20000`: exactly `5976` of the
parents `82 + 288 * h = 82 + 576 * t` satisfy `Merged`, by `merged_count_list`
(as a list length over `t < 10000`) and the pointwise equivalence `merged_iff`. -/
theorem merged_count_even :
    ((List.range 10000).filter (fun t => mergedB t)).length = 5976 :=
  merged_count_list

theorem merged_iff_even (k : ℕ) (hk : k < 10000) :
    Merged (82 + 288 * (2 * k)) ↔ mergedB k = true := by
  have h82 : 82 + 288 * (2 * k) = 82 + 576 * k := by ring
  rw [h82]
  exact merged_iff k hk

end CollatzConjecture.MergedEvenScanAssembly
