import Collatz.Community.Ledger.OneFamilyFirstWalletSlice0
import Collatz.Community.Ledger.OneFamilyFirstWalletSlice1
import Collatz.Community.Ledger.OneFamilyFirstWalletSlice2
import Collatz.Community.Ledger.OneFamilyFirstWalletSlice3
import Collatz.Community.Ledger.OneFamilyFirstWalletSlice4
import Collatz.Community.Ledger.OneFamilyFirstWalletSlice5

/-! # No source-descent support parent in the first wallet (part lean-7af371bcb47d)

`small_omitted`: if `0 < B < 196609`, then `¬ OneFamilySourceDescentBypass.Support B`.

Proof. `certified` says every request ray of `TriplingMersenneSupport.paperRequests` is `rayOk`:
* the 2 initial rays are checked here;
* the 295 chunks are checked in `OneFamilyFirstWalletSlice0..5`.

For a ray with `parentBase < 196609` we need `parentStride ≥ 144`. Then every occurrence `t` with
parent `< 196609` has `t < 1366`. A bounded search then finds a positive iterate of its source
below the source with `Keep` (even, or not divisible by 3). That is `RawDescent`, which `Support`
excludes. -/

namespace CollatzConjecture.OneFamilyFirstWalletDescent
open TriplingOneFamilySparseRequests (RequestRay source parent)

set_option maxRecDepth 100000

theorem chunkOk_all {i : ℕ} (hi : i < TriplingMersenneSupport.chunks.length) : chunkOk i = true := by
  have len : TriplingMersenneSupport.chunks.length = 295 := rfl
  have get : ∀ {a n : ℕ}, (List.range' a n).all chunkOk = true → a ≤ i → i < a + n → chunkOk i = true :=
    fun h l r => List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨l, r⟩)
  rw [len] at hi
  by_cases h0 : i < 50
  · exact get slice0 (by omega) (by omega)
  by_cases h1 : i < 100
  · exact get slice1 (by omega) (by omega)
  by_cases h2 : i < 150
  · exact get slice2 (by omega) (by omega)
  by_cases h3 : i < 200
  · exact get slice3 (by omega) (by omega)
  by_cases h4 : i < 250
  · exact get slice4 (by omega) (by omega)
  exact get slice5 (by omega) (by omega)

theorem initial_ok : TriplingMersenneSupport.initialRequests.all rayOk = true := by decide +kernel

/-- Every request ray of the paper's list is harmless below `196609`. -/
theorem certified : TriplingMersenneSupport.paperRequests.all rayOk = true := by
  delta TriplingMersenneSupport.paperRequests
  rw [List.all_append, initial_ok, Bool.true_and]
  refine List.all_eq_true.mpr fun q hq => ?_
  obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact List.all_eq_true.mp (chunkOk_rows (List.getElem?_eq_getElem hi) (chunkOk_all hi)) q hq

theorem small_omitted {B : ℕ} (positive : 0 < B) (small : B < 196609) :
    ¬ OneFamilySourceDescentBypass.Support B := by
  rintro ⟨q, mem, t, -, eq, -, -, -, -, -, -, -, -, nodesc⟩
  exact nodesc (rayOk_sound (List.all_eq_true.mp certified q mem) (by omega))

#print axioms small_omitted
end CollatzConjecture.OneFamilyFirstWalletDescent
