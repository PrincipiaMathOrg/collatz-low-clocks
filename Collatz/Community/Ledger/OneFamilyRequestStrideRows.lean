import Collatz.Community.Ledger.TriplingPaperPackedTable
import Mathlib.Data.Nat.Log

namespace CollatzConjecture.OneFamilyRequestStrideCensus
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

/-- The public exponents are computable on any input; their certified ranges are for actual requests. -/
def v2 (n : ℕ) : ℕ := (Nat.gcd n (2^45)).log2
def v3 (n : ℕ) : ℕ := Nat.log 3 (Nat.gcd n (3^16))

def Good (r : RequestRay) : Prop :=
  r.sourceStride = 2^(v2 r.sourceStride)*3^(v3 r.sourceStride) ∧
  r.parentStride = 2^(v2 r.parentStride)*3^(v3 r.parentStride) ∧
  6 ≤ v2 r.sourceStride ∧ v2 r.sourceStride ≤ 17 ∧
  2 ≤ v3 r.sourceStride ∧ v3 r.sourceStride ≤ 10 ∧
  4 ≤ v2 r.parentStride ∧ v2 r.parentStride ≤ 45 ∧
  2 ≤ v3 r.parentStride ∧ v3 r.parentStride ≤ 16 ∧
  27*r.sourceBase < 128*r.parentBase ∧ 27*r.sourceStride ≤ 128*r.parentStride

instance (r : RequestRay) : Decidable (Good r) := by unfold Good; infer_instance
def allowed (r : RequestRay) : Bool := decide (Good r)

def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all allowed
def passGroup (g : List PackedChunk) := g.all chunkPass

theorem prepend {p : PackedChunk} {ps : List PackedChunk}
    (ok : chunkPass p = true) (tail : passGroup ps = true) : passGroup (p::ps)=true :=
  Bool.and_eq_true_iff.mpr ⟨ok,tail⟩

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
theorem rows00 : passGroup numericGroup00 = true := by
  unfold numericGroup00
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows01 : passGroup numericGroup01 = true := by
  unfold numericGroup01
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows02 : passGroup numericGroup02 = true := by
  unfold numericGroup02
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows03 : passGroup numericGroup03 = true := by
  unfold numericGroup03
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows04 : passGroup numericGroup04 = true := by
  unfold numericGroup04
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows05 : passGroup numericGroup05 = true := by
  unfold numericGroup05
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows06 : passGroup numericGroup06 = true := by
  unfold numericGroup06
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows07 : passGroup numericGroup07 = true := by
  unfold numericGroup07
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows08 : passGroup numericGroup08 = true := by
  unfold numericGroup08
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
theorem rows09 : passGroup numericGroup09 = true := by
  unfold numericGroup09
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

end CollatzConjecture.OneFamilyRequestStrideCensus
