import Collatz.Community.Ledger.TwoBranchCensus

/-!
# Two-branch census at `j = 28`: exact counts `U = 93`, `V = 39`

Extension of the landed `TwoBranchCensus` template (j = 24) to `j = 28`
(`N = 2^28`, `t = 135`, `p(q) = 10021 + 13122 q`), following the conventions
of `TwoBranchCensus` (`Tstep`, `go`, balanced `countK`).

* U-starts: `p(q) < 2^28`, i.e. `q < 20457`; accepted iff
  `go 13 135 (p q) 0` (first arrival at 5 in exactly 135 shortcut steps,
  all earlier values > 5, last odd state before arrival 13). Count: 93.
  The U count is assembled from eight `K = 12` chunks (4096 starts each),
  each by kernel `decide +kernel`, reassembled via generic `countK_succ`
  rewrites (avoiding elaborator unfolding).
* V-starts: `4 p(q) + 1 < 2^28`, i.e. `q < 5114`; accepted iff
  `go 53 135 (4 p(q) + 1) 0`. Count: 39.

Both counts are packaged in filter-over-range form via the template's
`countK_filter`. No `native_decide` anywhere.

Finite control only: this does not prove Collatz and discharges neither
`noDivergentOrbit` nor `noNontrivialCycle` (see part lean-60d8e39dea00).
-/

namespace TwoBranchCensus28

open TwoBranchCensus

private theorem countK_succ (M : Nat) (Q : Nat -> Bool) (k lo : Nat) :
    countK M Q (k + 1) lo = countK M Q k lo + countK M Q k (lo + 2 ^ k) :=
  rfl

private theorem countK_add3 (M : Nat) (Q : Nat -> Bool) (k lo : Nat) :
    countK M Q (k + 3) lo =
      ((countK M Q k lo + countK M Q k (lo + 2 ^ k)) +
       (countK M Q k (lo + 2 ^ (k + 1)) + countK M Q k (lo + 2 ^ (k + 1) + 2 ^ k))) +
      ((countK M Q k (lo + 2 ^ (k + 2)) + countK M Q k (lo + 2 ^ (k + 2) + 2 ^ k)) +
       (countK M Q k (lo + 2 ^ (k + 2) + 2 ^ (k + 1)) +
        countK M Q k (lo + 2 ^ (k + 2) + 2 ^ (k + 1) + 2 ^ k))) := by
  rw [countK_succ M Q (k + 2) lo,
      countK_succ M Q (k + 1) lo, countK_succ M Q (k + 1) (lo + 2 ^ (k + 2)),
      countK_succ M Q k lo, countK_succ M Q k (lo + 2 ^ (k + 1)),
      countK_succ M Q k (lo + 2 ^ (k + 2)),
      countK_succ M Q k (lo + 2 ^ (k + 2) + 2 ^ (k + 1))]

private theorem countU28_c0 :
    countK 20457 (fun q => go 13 135 (10021 + 13122 * q) 0) 12 0 = 7 := by
  decide +kernel

private theorem countU28_c1 :
    countK 20457 (fun q => go 13 135 (10021 + 13122 * q) 0) 12 4096 = 22 := by
  decide +kernel

private theorem countU28_c2 :
    countK 20457 (fun q => go 13 135 (10021 + 13122 * q) 0) 12 8192 = 0 := by
  decide +kernel

private theorem countU28_c3 :
    countK 20457 (fun q => go 13 135 (10021 + 13122 * q) 0) 12 12288 = 0 := by
  decide +kernel

private theorem countU28_c4 :
    countK 20457 (fun q => go 13 135 (10021 + 13122 * q) 0) 12 16384 = 64 := by
  decide +kernel

private theorem countU28_c5 :
    countK 20457 (fun q => go 13 135 (10021 + 13122 * q) 0) 12 20480 = 0 := by
  decide +kernel

private theorem countU28_c6 :
    countK 20457 (fun q => go 13 135 (10021 + 13122 * q) 0) 12 24576 = 0 := by
  decide +kernel

private theorem countU28_c7 :
    countK 20457 (fun q => go 13 135 (10021 + 13122 * q) 0) 12 28672 = 0 := by
  decide +kernel

/-- j = 28 analogue, U arm: window t = 135, 20457 starts, U = 93. -/
theorem countU28 :
    countK 20457 (fun q => go 13 135 (10021 + 13122 * q) 0) 15 0 = 93 := by
  have h := countK_add3 20457 (fun q => go 13 135 (10021 + 13122 * q) 0) 12 0
  have h7 : (0 + 2 ^ (12 + 2) + 2 ^ (12 + 1) + 2 ^ 12 : Nat) = 28672 := rfl
  have h6 : (0 + 2 ^ (12 + 2) + 2 ^ (12 + 1) : Nat) = 24576 := rfl
  have h5 : (0 + 2 ^ (12 + 2) + 2 ^ 12 : Nat) = 20480 := rfl
  have h4 : (0 + 2 ^ (12 + 2) : Nat) = 16384 := rfl
  have h3 : (0 + 2 ^ (12 + 1) + 2 ^ 12 : Nat) = 12288 := rfl
  have h2 : (0 + 2 ^ (12 + 1) : Nat) = 8192 := rfl
  have h1 : (0 + 2 ^ 12 : Nat) = 4096 := rfl
  have h15 : (12 + 3 : Nat) = 15 := rfl
  rw [h7, h6, h5, h4, h3, h2, h1, h15,
    countU28_c0, countU28_c1, countU28_c2, countU28_c3,
    countU28_c4, countU28_c5, countU28_c6, countU28_c7] at h
  exact h

/-- j = 28 analogue, V arm: window t = 135, 5114 starts, V = 39. -/
theorem countV28 :
    countK 5114 (fun q => go 53 135 (4 * (10021 + 13122 * q) + 1) 0) 13 0 = 39 := by
  decide +kernel

/-- Filter-over-range form of `countU28`. -/
theorem countU28_filter :
    ((List.range 20457).filter
      (fun q => go 13 135 (10021 + 13122 * q) 0)).length = 93 := by
  rw [← countK_filter 20457 15 _ (by decide)]
  exact countU28

/-- Filter-over-range form of `countV28`. -/
theorem countV28_filter :
    ((List.range 5114).filter
      (fun q => go 53 135 (4 * (10021 + 13122 * q) + 1) 0)).length = 39 := by
  rw [← countK_filter 5114 13 _ (by decide)]
  exact countV28

#print axioms countU28_filter
#print axioms countV28_filter

end TwoBranchCensus28
