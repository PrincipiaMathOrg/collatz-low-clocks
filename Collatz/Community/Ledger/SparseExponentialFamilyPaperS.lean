import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.SparseExponentialFamily

/-!
# The sparse exponential family lies in the paper survivor set `S`

Lean part lean-d2896924efd5 (asked for by @kapoiosallos). `SparseExponentialFamily.sparse_member`
assumes the ray `⟨39, 576, 10, 144⟩` is in the request list, which is false for
`TriplingMersenneSupport.paperRequests` (exact decode, findings n-f3a7f82599). The family is
instead caught by ray 0 of the paper list, `⟨615, 576, 154, 144⟩` (stored literally in
`initialRequests`): at cofactor `famB t / 144 - 1` its parent is `famB t` and its source is
`4 * famB t - 1`, whose ordinary descent test fails within its bit length.

Main result: `famB_mem_S : ∀ t, TriplingMersenneSupport.S (SparseExponentialFamily.famB t)`.
-/

namespace CollatzConjecture.SparseExponentialFamilyPaperS

open TriplingOneFamilySparseRequests SparseExponentialFamily

/-- Ray 0 of the paper request list. -/
def ray0 : RequestRay := ⟨615, 576, 154, 144⟩

theorem request_at_zero : TriplingMersenneSupport.paperRequests[0]? = some ray0 := rfl

theorem famB_ge (t : ℕ) : 154 ≤ famB t := by
  have h := (family t).1
  have hp : 2 ^ 35 ≤ 2 ^ (35 + 162 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  omega

theorem source_ray0 (t : ℕ) : source ray0 (famB t / 144 - 1) = 4 * famB t - 1 := by
  have h1 := famB_eq t
  have h2 := famB_ge t
  simp only [source, ray0]
  omega

theorem parent_ray0 (t : ℕ) : parent ray0 (famB t / 144 - 1) = famB t := by
  have h1 := famB_eq t
  have h2 := famB_ge t
  simp only [parent, ray0]
  omega

/-- **Every member of the sparse exponential family is in the paper survivor set `S`.** -/
theorem famB_mem_S (t : ℕ) : TriplingMersenneSupport.S (famB t) := by
  unfold TriplingMersenneSupport.S
  have h := sparse_of_request (fuel := Nat.size) (List.mem_of_getElem? request_at_zero)
    (t := famB t / 144 - 1) (by decide) (by rw [parent_ray0]; exact (family t).2)
    (by rw [source_ray0]; exact source_drops_false t _ (by rw [source_size]; omega))
  rwa [parent_ray0] at h

end CollatzConjecture.SparseExponentialFamilyPaperS
