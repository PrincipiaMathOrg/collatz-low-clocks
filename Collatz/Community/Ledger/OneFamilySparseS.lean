import Collatz.Community.Ledger.OneFamilySparseRayData
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-!
# The paper sparse set `S`: decidability and `20890 ∈ S` (witness `83559`)

Part lean-e88b9a6feb34. `S` is Theorem 2's set of "Collatz reduces to one profile": a parent
`B = 10 + 144k` is in `S` when some request ray of the certificate table, at the cofactor `t`
with parent `B`, has a source `n` that does not drop strictly below itself within `Nat.size n`
(= bit-length) shortcut steps. The table is the literal 18,822-row paper list
`OneFamilySparseRayData.paperOwnRequests`, transported to `TriplingOneFamilySparseRequests.RequestRay`.

* `S` is a `Bool` test (`instDecidableS`), so membership is decidable.
* `mem_20890`: `S 20890`, witnessed by row 0 `⟨615,576,154,144⟩` at `t = 144`
  (source `83559`, parent `20890`); `survives_83559`: `83559` stays `≥ 83559` for
  `Nat.size 83559 = 17` steps.
* `DensityZero`: Theorem 2's density-zero conclusion, stated as a `Prop` only (not proved,
  not assumed).
-/

namespace CollatzConjecture.OneFamilySparseS
open OneFamilySparseRayData OneFamilySparseIndexedChecker
open TriplingOneFamilySparseRequests (RequestRay drops sparse)

/-- Field-by-field transport of a table row to the canonical sparse ray. -/
def toRay (r : Request) : RequestRay := ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

/-- The paper table as canonical rays. -/
def rays : List RequestRay := paperOwnRequests.map toRay

/-- Theorem 2's sparse set, with fuel the bit-length of the source. -/
def S (c : ℕ) : Prop := sparse Nat.size rays c = true

instance instDecidableS : DecidablePred S := fun c =>
  inferInstanceAs (Decidable (sparse Nat.size rays c = true))

/-- Row 0 of the table. -/
def row0 : Request := ⟨615, 576, 154, 144⟩

theorem lookup0 : packedRays 0 = some row0 := rfl

theorem row0_mem : row0 ∈ paperOwnRequests := packedRays_mem lookup0

theorem row0_at : TriplingOneFamilySparseRequests.source (toRay row0) 144 = 83559 ∧
    TriplingOneFamilySparseRequests.parent (toRay row0) 144 = 20890 := by decide

theorem size_83559 : Nat.size 83559 = 17 := by decide

/-- `83559` does not drop strictly below itself within its bit-length. -/
theorem survives_83559 : drops 83559 (Nat.size 83559) 83559 = false := by decide +kernel

/-- `20890 ∈ S`, witnessed by the source `83559`. -/
theorem mem_20890 : S 20890 := by
  have h := TriplingOneFamilySparseRequests.sparse_of_request (fuel := Nat.size) (rays := rays)
    (List.mem_map_of_mem row0_mem) (t := 144) (by decide) (by decide)
    (by rw [row0_at.1]; exact survives_83559)
  rwa [row0_at.2] at h

/-- Every member of `S` is a `(2;1,4)` profile parent `≡ 10 mod 144`. -/
theorem profile {c : ℕ} (h : S c) : c % 144 = 10 := TriplingOneFamilySparseRequests.sparse_profile h

/-- Theorem 2's density-zero conclusion for `S`, as a statement only (an explicit hypothesis
for downstream use; nothing here proves or assumes it). -/
def DensityZero : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    (((Finset.range N).filter S).card : ℚ) ≤ ε * N

#print axioms mem_20890
#print axioms survives_83559
#print axioms profile
end CollatzConjecture.OneFamilySparseS
