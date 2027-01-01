-- MergedEvenScan.lean (assembly)
-- Finite equal-clock Merged scan for lean-239448cd8130: among even h < 20000
-- (h = 2t, t < 10000, B = 82 + 288h = 82 + 576t), exactly 5976 satisfy the
-- landed `Merged` (OriginalPaidRayResidual).
--
-- Certificate: 40 kernel-checked chunks of 250 values of t each (`by decide`),
-- split across MergedEvenScanChunks0..4 (each file compiles within the build
-- server limit); this file assembles the count. Independently verified in
-- exact arithmetic (own Python): count 5976, max settle 336 steps.
-- Scope: finite even slice only. Both row-314 callbacks and ChartAsk remain open.
import Mathlib
import Collatz.Community.Ledger.MergedEvenScanBase
import Collatz.Community.Ledger.MergedEvenScanChunks0
import Collatz.Community.Ledger.MergedEvenScanChunks1
import Collatz.Community.Ledger.MergedEvenScanChunks2
import Collatz.Community.Ledger.MergedEvenScanChunks3
import Collatz.Community.Ledger.MergedEvenScanChunks4

set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CollatzConjecture.MergedEvenScan

open Row314SeedContraction OriginalPaidRayResidual
open CollatzConjecture.MergedEvenScanChunks0 CollatzConjecture.MergedEvenScanChunks1
open CollatzConjecture.MergedEvenScanChunks2 CollatzConjecture.MergedEvenScanChunks3
open CollatzConjecture.MergedEvenScanChunks4

set_option maxHeartbeats 12800000 in
theorem chunkMerged_all : ∀ k < 40, (chunkList k).countP mergedB = mergedCounts[k]?.getD 0 := by
  intro k hk
  match k with
  | 0 => exact chunk_0.1
  | 1 => exact chunk_1.1
  | 2 => exact chunk_2.1
  | 3 => exact chunk_3.1
  | 4 => exact chunk_4.1
  | 5 => exact chunk_5.1
  | 6 => exact chunk_6.1
  | 7 => exact chunk_7.1
  | 8 => exact chunk_8.1
  | 9 => exact chunk_9.1
  | 10 => exact chunk_10.1
  | 11 => exact chunk_11.1
  | 12 => exact chunk_12.1
  | 13 => exact chunk_13.1
  | 14 => exact chunk_14.1
  | 15 => exact chunk_15.1
  | 16 => exact chunk_16.1
  | 17 => exact chunk_17.1
  | 18 => exact chunk_18.1
  | 19 => exact chunk_19.1
  | 20 => exact chunk_20.1
  | 21 => exact chunk_21.1
  | 22 => exact chunk_22.1
  | 23 => exact chunk_23.1
  | 24 => exact chunk_24.1
  | 25 => exact chunk_25.1
  | 26 => exact chunk_26.1
  | 27 => exact chunk_27.1
  | 28 => exact chunk_28.1
  | 29 => exact chunk_29.1
  | 30 => exact chunk_30.1
  | 31 => exact chunk_31.1
  | 32 => exact chunk_32.1
  | 33 => exact chunk_33.1
  | 34 => exact chunk_34.1
  | 35 => exact chunk_35.1
  | 36 => exact chunk_36.1
  | 37 => exact chunk_37.1
  | 38 => exact chunk_38.1
  | 39 => exact chunk_39.1
  | n + 40 => exfalso; omega

theorem chunkSettled_all : ∀ k < 40, ∀ j < 250,
    lockDiag 400 (82 + 576 * (250 * k + j)) (9 * (82 + 576 * (250 * k + j)) - 1) = true ∨
    lockAnti 400 (82 + 576 * (250 * k + j)) (9 * (82 + 576 * (250 * k + j)) - 1) = true := by
  intro k hk j hj
  interval_cases k <;> first
      | exact (chunk_0).2 j hj | exact (chunk_1).2 j hj | exact (chunk_2).2 j hj | exact (chunk_3).2 j hj | exact (chunk_4).2 j hj | exact (chunk_5).2 j hj | exact (chunk_6).2 j hj | exact (chunk_7).2 j hj | exact (chunk_8).2 j hj | exact (chunk_9).2 j hj
      | exact (chunk_10).2 j hj | exact (chunk_11).2 j hj | exact (chunk_12).2 j hj | exact (chunk_13).2 j hj | exact (chunk_14).2 j hj | exact (chunk_15).2 j hj | exact (chunk_16).2 j hj | exact (chunk_17).2 j hj | exact (chunk_18).2 j hj | exact (chunk_19).2 j hj
      | exact (chunk_20).2 j hj | exact (chunk_21).2 j hj | exact (chunk_22).2 j hj | exact (chunk_23).2 j hj | exact (chunk_24).2 j hj | exact (chunk_25).2 j hj | exact (chunk_26).2 j hj | exact (chunk_27).2 j hj | exact (chunk_28).2 j hj | exact (chunk_29).2 j hj
      | exact (chunk_30).2 j hj | exact (chunk_31).2 j hj | exact (chunk_32).2 j hj | exact (chunk_33).2 j hj | exact (chunk_34).2 j hj | exact (chunk_35).2 j hj | exact (chunk_36).2 j hj | exact (chunk_37).2 j hj | exact (chunk_38).2 j hj | exact (chunk_39).2 j hj

theorem settled_all : ∀ {t : ℕ}, t < 10000 →
    lockDiag 400 (82 + 576 * t) (9 * (82 + 576 * t) - 1) = true ∨
    lockAnti 400 (82 + 576 * t) (9 * (82 + 576 * t) - 1) = true := by
  intro t ht
  have hk : t / 250 < 40 := by omega
  have hj : t % 250 < 250 := by omega
  have hs := chunkSettled_all (t / 250) hk (t % 250) hj
  rwa [show 250 * (t / 250) + t % 250 = t by omega] at hs

theorem mergedB_iff {t : ℕ} (ht : t < 10000) :
    mergedB t = true ↔ Merged (82 + 576 * t) := by
  constructor
  · intro hd
    obtain ⟨s, _, hs⟩ := lockDiag_spec hd
    show ∃ s : ℕ, shortcutStep^[s] (82 + 576 * t) =
      shortcutStep^[s] (9 * (82 + 576 * t) - 1)
    exact ⟨s, hs⟩
  · intro hm
    have hm' : ∃ s : ℕ, shortcutStep^[s] (82 + 576 * t) =
        shortcutStep^[s] (9 * (82 + 576 * t) - 1) := hm
    rcases settled_all ht with hd | ha
    · exact hd
    · exfalso
      obtain ⟨s, _, hs⟩ := lockAnti_spec ha
      exact not_merged_of_anti hs hm'

theorem merged_parent_even_iff {h : ℕ} (hh : h < 20000) (he : Even h) :
    (∃ m : ℕ, h = 2 * m ∧ mergedB m = true) ↔ Merged (82 + 288 * h) := by
  obtain ⟨m, rfl⟩ := he
  have hm : m < 10000 := by omega
  have h82 : 82 + 288 * (m + m) = 82 + 576 * m := by ring
  constructor
  · rintro ⟨m', hm', hb⟩
    have hmm : m' = m := by omega
    subst hmm
    rw [h82]
    exact (mergedB_iff hm).mp hb
  · intro hmrg
    refine ⟨m, by ring, ?_⟩
    rw [h82] at hmrg
    exact (mergedB_iff hm).mpr hmrg

theorem merged_count : (List.range 10000).countP mergedB = 5976 := by
  have step1 : (List.range 10000).countP mergedB =
      ((List.range 40).map (fun k => (chunkList k).countP mergedB)).sum := by
    have e : (10000 : ℕ) = 250 * 40 := by norm_num
    rw [e]
    exact countP_range_chunks mergedB 40
  rw [step1]
  have step2 : (List.range 40).map (fun k => (chunkList k).countP mergedB) =
      (List.range 40).map (fun k => mergedCounts[k]?.getD 0) := by
    apply map_congr'
    intro k hk
    exact chunkMerged_all k (List.mem_range.mp hk)
  rw [step2]
  have step3 : (List.range 40).map (fun k => mergedCounts[k]?.getD 0) = mergedCounts := by
    decide
  rw [step3]
  decide

#print axioms merged_count
#print axioms mergedB_iff
#print axioms merged_parent_even_iff

end CollatzConjecture.MergedEvenScan
