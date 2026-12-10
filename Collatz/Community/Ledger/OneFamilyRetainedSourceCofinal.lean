import Collatz.Community.Ledger.OneFamilyRetainedSourceRequestScan
import Collatz.Community.Ledger.OneFamilyRetainedSourceRowScan

/-! # The cofinal deletion of `k ≡ 91 (mod 13824)` from S (findings n-c8615e1591, part lean-29f4bd9180db)

On the progression `C = 13114 + 1990656 t` (`C = 10 + 144 k`, `k = 91 + 13824 t`) no parent lies in the
retained-source set `OneFamilyRetainedSource.SStar` (`not_sStar`), although the progression contains genuine
members of the paper's sparse set `S`, for instance `C = 199626978106` (`witness_S`, `witness_not_sStar`,
`sStar_ssubset_S`).

**All 18,822 original request occurrences** (`paper_all`, a kernel scan of the 295 decoded chunks of
`TriplingMersenneSupport.paperRequests`): for each request `q`, either its parent progression misses
`13114 (mod 1990656)` modulo `g = gcd(parentStride, 1990656)`, or for every residue `j < l = 1990656 / g` whose
parent lies on the progression the source progression `source q (j + l u)` drops below its start, uniformly in
`u`, within its bit length (`dropAny`: exact affine replay of the first `m ≤ 64` shortcut steps, `0 < A' < A`,
`S' ≤ S`, `2^(m-1) ≤ A`), or `q` is request 0 (`req0`, source `615 + 576 t`, parent `154 + 144 t`). A Python
replay of the same test finds 48 compatible occurrences: 3 drop at step 13, 42 at step 15, 2 at step 16, and
request 0 (residue 90 mod 13824) is the only one without a drop. Its source is `n = 4C - 1 = 52455 + 7962624 t`,
odd and divisible by 3.

**No actual row retains `n`** (`not_keep`, a kernel scan of the 12,188 rows with their replayed terminals):
each row either never certifies `Keep` (slope `3d ≤ 2s` and gap `3b + 1 < 2a`), or its terminal progression
misses `52455 (mod 7962624)` modulo `gcd(d, 7962624)`, or it is row 1, leaf `(4490, 2, 12)`: `x = 59 + 48 u`,
`y = 39 + 32 u`. On `y = n` it has `u = 1638 + 248832 t`, `x = (3n+1)/2 = 78683 + 11943936 t`, and
`8192 T^13(x) = 6561 x + 12485 < 8192 x`, so `x` is never live.

So every parent on the progression is called only from sources that are not live or not retained. This is a
statement about ALL original occurrences, not only the request-0 ray. It is NOT a proof of the comparison at any
deleted parent: no Below or meeting statement is made at a parent of the progression. -/

namespace CollatzConjecture.OneFamilyRetainedSourceCofinal

open OneFamilyRetainedSource TriplingOneFamilySparseRequests TriplingMersenneSupport

set_option maxRecDepth 100000

/-! ## The cofinal deletion -/

/-- **No parent `C = 13114 + 1990656 t` (`k ≡ 91 mod 13824`) lies in `SStar`.** -/
theorem not_sStar (t : ℕ) : ¬ SStar (C0 + CS * t) := by
  rintro ⟨q, hq, t', _, e, _, lv, kp⟩
  rcases reqCheck_sound (List.all_eq_true.mp paper_all q hq) e with nl | h0
  · exact nl lv
  · subst h0
    have src : source req0 t' = OneFamilyRetainedSourceRowScan.N0 + OneFamilyRetainedSourceRowScan.NS * t := by
      have e' : 154 + 144 * t' = 13114 + 1990656 * t := e
      show 615 + 576 * t' = 52455 + 7962624 * t
      omega
    rw [src] at kp
    exact OneFamilyRetainedSourceRowScan.not_keep t kp

/-- The genuine `S` parent `C = 199626978106` (`t = 100282`, source `n = 798507912423`, `M = 16`). -/
def Cw : ℕ := 199626978106

theorem Cw_eq : Cw = C0 + CS * 100282 := by decide

theorem size_798507912423 : Nat.size 798507912423 = 40 := by
  apply le_antisymm
  · exact Nat.size_le.mpr (by norm_num)
  · exact Nat.lt_size.mpr (show 2^39 ≤ 798507912423 by norm_num)

theorem witness_S : TriplingMersenneSupport.S Cw := by
  have mem : req0 ∈ paperRequests := List.mem_of_getElem? (show paperRequests[0]? = some req0 from rfl)
  have live_src : TriplingOneFamilySparseRequests.drops (source req0 1386298458)
      (Nat.size (source req0 1386298458)) (source req0 1386298458) = false := by
    have hs : source req0 1386298458 = 798507912423 := by decide
    rw [hs, size_798507912423]
    decide +kernel
  have h := sparse_of_request (fuel := Nat.size) mem (t := 1386298458) (by decide) (by decide) live_src
  have hp : parent req0 1386298458 = Cw := by decide
  rw [hp] at h
  exact h

/-- The first member of the progression, `C = 13114` (`t = 0`, source `n = 52455`), is also in `S \ SStar`. -/
theorem size_52455 : Nat.size 52455 = 16 := by
  apply le_antisymm
  · exact Nat.size_le.mpr (by norm_num)
  · exact Nat.lt_size.mpr (show 2^15 ≤ 52455 by norm_num)

theorem witness0_S : TriplingMersenneSupport.S C0 := by
  have mem : req0 ∈ paperRequests := List.mem_of_getElem? (show paperRequests[0]? = some req0 from rfl)
  have live_src : TriplingOneFamilySparseRequests.drops (source req0 90)
      (Nat.size (source req0 90)) (source req0 90) = false := by
    have hs : source req0 90 = 52455 := by decide
    rw [hs, size_52455]
    decide +kernel
  have h := sparse_of_request (fuel := Nat.size) mem (t := 90) (by decide) (by decide) live_src
  have hp : parent req0 90 = C0 := by decide
  rw [hp] at h
  exact h

theorem witness0_not_sStar : ¬ SStar C0 := by
  have h := not_sStar 0
  rwa [Nat.mul_zero, Nat.add_zero] at h

theorem witness_not_sStar : ¬ SStar Cw := by
  rw [Cw_eq]
  exact not_sStar 100282

/-- `SStar` is a proper subset of the paper's sparse set `S`. -/
theorem sStar_ssubset_S : (∀ c, SStar c → TriplingMersenneSupport.S c) ∧
    ∃ c, TriplingMersenneSupport.S c ∧ ¬ SStar c :=
  ⟨fun _ h => sStar_sub_S h, Cw, witness_S, witness_not_sStar⟩

#print axioms paper_all
#print axioms OneFamilyRetainedSourceRowScan.rows_ok
#print axioms OneFamilyRetainedSourceRowScan.not_keep
#print axioms not_sStar
#print axioms witness_S
#print axioms witness0_S
#print axioms sStar_ssubset_S

end CollatzConjecture.OneFamilyRetainedSourceCofinal
