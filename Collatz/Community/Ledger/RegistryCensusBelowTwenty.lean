import Collatz.Community.Ledger.RegistryCensusBelowTwentyCount
import Collatz.Community.Ledger.RegistryCensusBelowTwentyTable

/-! Exact small census of the original sparse set below band twenty
(part lean-703981cf2fcb, base of lean-bc5be8028725).

For every `L < 20`, on the dyadic band `[2^L, 2^(L+1))`,
`#S ≤ 2 · #{B | 154 ≤ B ∧ B % 144 = 10 ∧ Live (4B-1)}` (`census_below_twenty`),
and more sharply `#S ≤ #S0 + occTotal L` (`census_le_rowZero_add`).

Method (no deduplication, no liveness on nonzero rows): `S B` forces either
the row-zero request `⟨615,576,154,144⟩` with a live source `4B-1`, or some
occurrence `parent r t = B` on one of the other 18,821 rays
(`RegistryCensusBelowTwentyCount.split`). The occurrences are counted per ray in
closed form and summed chunk by chunk over the 295 canonical chunks of the
literal `paperRequests` (`RegistryCensusBelowTwentyData`, `table_eq`):
`occTotal L = 0` for `L < 15` and `1, 4, 86, 259, 661` for `L = 15, …, 19`
(`occTotal_values`). The explicit live row-zero cofactors give
`#S0_L ≥ 60, 125, 222, 379, 759` there (`lowerCount_values`, `lower_le`). -/
namespace CollatzConjecture.RegistryCensusBelowTwenty

open Finset TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem occ_flatMap (L : ℕ) (l : List (ℕ × ℕ × String)) :
    occ L (l.flatMap decodeChunk) = (l.map (fun c => occ L (decodeChunk c))).sum := by
  induction l with
  | nil => simp [occ]
  | cons c l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [occ, List.map_append, List.sum_append]

theorem chunk_step (L : ℕ) (hL : L < 20) (c : ℕ × ℕ × String) :
    occ L (decodeChunk c) = (chunkOccs c).getD L 0 := by
  unfold chunkOccs
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hL]
  rfl

/-- Total band occurrences on the 18,821 nonzero rows, read from the table. -/
def occTotal (L : ℕ) : ℕ := bandOcc L mersenneRay + (table.map (fun v => v.getD L 0)).sum

theorem occ_chunks (L : ℕ) (hL : L < 20) :
    occ L (chunks.flatMap decodeChunk) = (table.map (fun v => v.getD L 0)).sum := by
  rw [occ_flatMap, ← table_eq, List.map_map]
  have h2 : chunks.map (fun c => occ L (decodeChunk c)) =
      chunks.map ((fun v => v.getD L 0) ∘ chunkOccs) :=
    List.map_congr_left (fun c _ => chunk_step L hL c)
  rw [h2]

theorem occ_rest (L : ℕ) (hL : L < 20) : occ L rest = occTotal L := by
  unfold rest occTotal
  rw [← occ_chunks L hL]
  unfold occ
  rw [List.map_cons, List.sum_cons]

theorem occTotal_values : (List.range 20).map occTotal =
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,86,259,661] := by decide +kernel

theorem lowerCount_values : (List.range 20).map lowerCount =
    [0,0,0,0,0,0,0,1,2,1,2,7,7,25,38,60,125,222,379,759] := by
  rw [show List.range 20 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] by decide]
  simp only [List.map_cons, List.map_nil, low_00, low_01, low_02, low_03, low_04, low_05, low_06, low_07, low_08, low_09, low_10, low_11, low_12, low_13, low_14, low_15, low_16, low_17, low_18, low_19]

theorem occLow_00 : occTotal 0 ≤ lowerCount 0 := by rw [low_00]; decide +kernel
theorem occLow_01 : occTotal 1 ≤ lowerCount 1 := by rw [low_01]; decide +kernel
theorem occLow_02 : occTotal 2 ≤ lowerCount 2 := by rw [low_02]; decide +kernel
theorem occLow_03 : occTotal 3 ≤ lowerCount 3 := by rw [low_03]; decide +kernel
theorem occLow_04 : occTotal 4 ≤ lowerCount 4 := by rw [low_04]; decide +kernel
theorem occLow_05 : occTotal 5 ≤ lowerCount 5 := by rw [low_05]; decide +kernel
theorem occLow_06 : occTotal 6 ≤ lowerCount 6 := by rw [low_06]; decide +kernel
theorem occLow_07 : occTotal 7 ≤ lowerCount 7 := by rw [low_07]; decide +kernel
theorem occLow_08 : occTotal 8 ≤ lowerCount 8 := by rw [low_08]; decide +kernel
theorem occLow_09 : occTotal 9 ≤ lowerCount 9 := by rw [low_09]; decide +kernel
theorem occLow_10 : occTotal 10 ≤ lowerCount 10 := by rw [low_10]; decide +kernel
theorem occLow_11 : occTotal 11 ≤ lowerCount 11 := by rw [low_11]; decide +kernel
theorem occLow_12 : occTotal 12 ≤ lowerCount 12 := by rw [low_12]; decide +kernel
theorem occLow_13 : occTotal 13 ≤ lowerCount 13 := by rw [low_13]; decide +kernel
theorem occLow_14 : occTotal 14 ≤ lowerCount 14 := by rw [low_14]; decide +kernel
theorem occLow_15 : occTotal 15 ≤ lowerCount 15 := by rw [low_15]; decide +kernel
theorem occLow_16 : occTotal 16 ≤ lowerCount 16 := by rw [low_16]; decide +kernel
theorem occLow_17 : occTotal 17 ≤ lowerCount 17 := by rw [low_17]; decide +kernel
theorem occLow_18 : occTotal 18 ≤ lowerCount 18 := by rw [low_18]; decide +kernel
theorem occLow_19 : occTotal 19 ≤ lowerCount 19 := by rw [low_19]; decide +kernel

theorem occTotal_le : ∀ L < 20, occTotal L ≤ lowerCount L := by
  intro L hL
  interval_cases L
  · exact occLow_00
  · exact occLow_01
  · exact occLow_02
  · exact occLow_03
  · exact occLow_04
  · exact occLow_05
  · exact occLow_06
  · exact occLow_07
  · exact occLow_08
  · exact occLow_09
  · exact occLow_10
  · exact occLow_11
  · exact occLow_12
  · exact occLow_13
  · exact occLow_14
  · exact occLow_15
  · exact occLow_16
  · exact occLow_17
  · exact occLow_18
  · exact occLow_19

theorem occ_le_lower (L : ℕ) (hL : L < 20) : occ L rest ≤ lowerCount L := by
  rw [occ_rest L hL]
  exact occTotal_le L hL

open Classical in
/-- `#S_L ≤ #S0_L + occTotal L`, with `occTotal` the exact occurrence count on
the nonzero rows (`occTotal_values`). -/
theorem census_le_rowZero_add (L : ℕ) (hL : L < 20) :
    ((Ico (2^L) (2^(L+1))).filter S).card ≤
      ((Ico (2^L) (2^(L+1))).filter R0).card + occTotal L := by
  have h := census_le L
  rw [occ_rest L hL] at h
  exact h

open Classical in
/-- **Exact small census below band twenty.** For every `L < 20`, the original
sparse set `S` in the dyadic band `[2^L, 2^(L+1))` has at most twice as many
members as the live row-zero parents there. -/
theorem census_below_twenty (L : ℕ) (hL : L < 20) :
    ((Ico (2^L) (2^(L+1))).filter TriplingMersenneSupport.S).card ≤
      2 * ((Ico (2^L) (2^(L+1))).filter (fun B => 154 ≤ B ∧ B % 144 = 10 ∧
        FullHorizonOccupancy.Live (4*B-1))).card := by
  have h1 := census_le L
  have h2 := occ_le_lower L hL
  have h3 := lower_le L
  have e : ((Ico (2^L) (2^(L+1))).filter R0).card =
      ((Ico (2^L) (2^(L+1))).filter (fun B => 154 ≤ B ∧ B % 144 = 10 ∧
        FullHorizonOccupancy.Live (4*B-1))).card := by
    apply congrArg Finset.card
    ext B
    simp only [mem_filter, R0]
  rw [← e]
  omega

#print axioms census_below_twenty
#print axioms census_le_rowZero_add
#print axioms occTotal_values
#print axioms lowerCount_values

end CollatzConjecture.RegistryCensusBelowTwenty
