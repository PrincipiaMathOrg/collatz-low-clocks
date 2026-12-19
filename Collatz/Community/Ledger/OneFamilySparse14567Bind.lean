import Collatz.Community.Ledger.OneFamilySparse14567
import Collatz.Community.Ledger.OneFamilySparse14567Pure

namespace CollatzConjecture.OneFamilySparse14567Incidence

open TriplingOneFamilySparseRequests (RequestRay)
open TriplingMersenneSupport
private def catalogueComponents
    {rows : ℕ → ℕ → ℕ → List RequestRay} {packed : String → ℕ}
    (_ : paperRequests = initialRequests ++ chunks.flatMap
      (fun block => rows block.1 block.2.1 (packed block.2.2))) := (rows, packed)

def requestRows : ℕ → ℕ → ℕ → List RequestRay :=
  (catalogueComponents (by rfl)).1

section
attribute [local irreducible] sourceDeltas sourceStrides parentResiduals indexStrides
set_option smartUnfolding false in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem requestRows_succ (count previous bits : ℕ) :
    requestRows (count + 1) previous bits = (
      let (delta, b₁) := OneFamilySparse14567Pure.symbol sourceDeltas 0 bits
      let (s, b₂) := OneFamilySparse14567Pure.symbol sourceStrides 0 b₁
      let (offset, b₃) := OneFamilySparse14567Pure.symbol parentResiduals 0 b₂
      let (d, b₄) := OneFamilySparse14567Pure.symbol indexStrides 0 b₃
      let n := ((previous : Int) + delta).toNat
      let k := (((d.toNat * n / s.toNat : ℕ) : Int) + offset).toNat
      ⟨n, s.toNat, 10 + 144*k, 144*d.toNat⟩ :: requestRows count n b₄) := by
  rfl
end

private theorem row_eq (n s b d : ℕ) :
    test ⟨n,s,b,d⟩=OneFamilySparse14567Pure.test ⟨n,s,b,d⟩ := by
  simp only [test,OneFamilySparse14567Pure.test,core,initial,
    OneFamilySparse14567Pure.core,OneFamilySparse14567Pure.initial,
    RequestRay.mk.injEq,OneFamilySparse14567Pure.Row.mk.injEq]

private theorem rows_agree (n prev bits : ℕ) :
    (requestRows n prev bits).all test =
      (OneFamilySparse14567Pure.readRows n prev bits).all OneFamilySparse14567Pure.test := by
  induction n generalizing prev bits with
  | zero => rfl
  | succ n ih =>
    rw [requestRows_succ,OneFamilySparse14567Pure.readRows]
    simp only [List.all_cons,row_eq,ih] <;> rfl

theorem map_requestRows (n prev bits : ℕ) :
    (requestRows n prev bits).map
      (fun r => (⟨r.sourceBase,r.sourceStride,r.parentBase,r.parentStride⟩ : OneFamilySparse14567Pure.Row))
      = OneFamilySparse14567Pure.readRows n prev bits := by
  induction n generalizing prev bits with
  | zero => rfl
  | succ n ih =>
    rw [requestRows_succ,OneFamilySparse14567Pure.readRows]
    simp only [List.map_cons,ih] <;> rfl

theorem canonical_block (i : ℕ) : atChunk i=OneFamilySparse14567Pure.atChunk i := by
  unfold atChunk checkChunk OneFamilySparse14567Pure.atChunk OneFamilySparse14567Pure.checkChunk
  rw [show chunks=OneFamilySparse14567Pure.chunks from rfl]
  exact rows_agree (OneFamilySparse14567Pure.chunks[i]!).1 (OneFamilySparse14567Pure.chunks[i]!).2.1
    (OneFamilySparse14567Pure.unpack (OneFamilySparse14567Pure.chunks[i]!).2.2) 

end CollatzConjecture.OneFamilySparse14567Incidence
