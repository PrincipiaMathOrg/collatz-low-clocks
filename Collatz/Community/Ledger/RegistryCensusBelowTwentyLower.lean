import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-! Explicit live row-zero counts per dyadic band below `2^20`
(part lean-703981cf2fcb). `lowerCount L` counts cofactors `t` with
`B = 154+144t` strictly inside `(2^L, 2^(L+1))` whose source `4B-1` survives the
full binary horizon (`L+3` = `Nat.log2 (4B-1) + 1` steps). One kernel
evaluation per band. -/
namespace CollatzConjecture.RegistryCensusBelowTwenty

open Finset TriplingOneFamilySparseRequests

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Explicit row-zero cofactors in the band whose source `4B-1` survives. -/
def lowerCount (L : ℕ) : ℕ :=
  ((Finset.range 7282).filter (fun t => 2^L < 154+144*t ∧ 154+144*t < 2^(L+1) ∧
    drops (4*(154+144*t)-1) (L+3) (4*(154+144*t)-1) = false)).card

theorem low_00 : lowerCount 0 = 0 := by decide +kernel
theorem low_01 : lowerCount 1 = 0 := by decide +kernel
theorem low_02 : lowerCount 2 = 0 := by decide +kernel
theorem low_03 : lowerCount 3 = 0 := by decide +kernel
theorem low_04 : lowerCount 4 = 0 := by decide +kernel
theorem low_05 : lowerCount 5 = 0 := by decide +kernel
theorem low_06 : lowerCount 6 = 0 := by decide +kernel
theorem low_07 : lowerCount 7 = 1 := by decide +kernel
theorem low_08 : lowerCount 8 = 2 := by decide +kernel
theorem low_09 : lowerCount 9 = 1 := by decide +kernel
theorem low_10 : lowerCount 10 = 2 := by decide +kernel
theorem low_11 : lowerCount 11 = 7 := by decide +kernel
theorem low_12 : lowerCount 12 = 7 := by decide +kernel
theorem low_13 : lowerCount 13 = 25 := by decide +kernel
theorem low_14 : lowerCount 14 = 38 := by decide +kernel
theorem low_15 : lowerCount 15 = 60 := by decide +kernel
theorem low_16 : lowerCount 16 = 125 := by decide +kernel
theorem low_17 : lowerCount 17 = 222 := by decide +kernel
theorem low_18 : lowerCount 18 = 379 := by decide +kernel
theorem low_19 : lowerCount 19 = 759 := by decide +kernel

end CollatzConjecture.RegistryCensusBelowTwenty
