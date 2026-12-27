import Collatz.Community.Ledger.WalletPortAtlasTable
import Collatz.Community.Ledger.WalletCriticalBookTransfer
import Collatz.Community.Ledger.WalletCurrentGateBlocks
import Collatz.Community.Ledger.Row314PaidCrossed
import Collatz.Community.Ledger.Row314ResidualBuyerRank

/-!
# Depth-18 ray-40 mixed-anchor coordinate

Lands the coordinate `[40, 277733303, 18, 826504297371796701, 2^60, 80, crossed]`
from findings n-866d5e664b (exact-prune search; mixed positive anchors `x0 = 320`, `a = 1`,
`b = 2`, building on kelvinleung's rational signed port n-c52cbffd64) in
kelvinleung's WalletPortAtlas/price-transfer framework.

For every `u`, with
`B = 27023769890578 + 21134460321792 * (277733303 + 3^18 * u)` and
`C = 170422476850 + 61917364224 * (826504297371796701 + 2^60 * u)`:
`T^30 B = T^80 (9*C - 1)`, `T^30 (9*B - 1) = T^80 C`, `0 < C < 2^30 * B`,
`C % 9 = 1`.  Via the original price transfer this gives
`PaidCrossed old` at the corresponding index, hence `¬ Source` there:
`Source.crossed` is discharged on this one ternary progression only.
Freshness checked 2026-12-14 against the full current books: the
progression is separate from all 83 WalletPortAtlasTable r40 cells, all
19 WalletNestedAtlasTable r40 cells and all 132 WalletTernaryTables r40
book cells (gcd-separation), with r % 729 = 341 ≠ 150 and r % 81 = 17 ≠ 65.
Neither callback is discharged globally; Collatz is not proved.
-/

namespace CollatzConjecture.WalletMixedAnchorDepth18

open WalletTernaryPorts (Cell donor arm)
open WalletNestedAtlasCore (check owner)
open WalletCriticalSampleCheck (Row axis)
open WalletCriticalBookPrices (idx)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

/-- The depth-18 crossed cell: `r = 277733303`, `m = 3^18`,
`n0 = 826504297371796701`, `s = 2^60`, donor clock `j = 80`. -/
def cell : Cell := ⟨277733303, 387420489, 826504297371796701, 1152921504606846976, 80, true⟩

theorem cell_ok : check .r40 cell = true := by decide +kernel

/-- Atlas entry for this cell, for all `u`: price and crossed contacts. -/
theorem entry (u : ℕ) :
    cell.r < cell.m ∧ cell.m % 2 = 1 ∧
    donor cell u < 2 ^ 30 * owner .r40 cell u ∧
    shortcutStep^[30] (owner .r40 cell u) =
      shortcutStep^[80] (arm true (donor cell u)) ∧
    shortcutStep^[30] (WalletLadderWords.up (owner .r40 cell u)) =
      shortcutStep^[80] (arm false (donor cell u)) :=
  WalletNestedAtlasCore.verified cell_ok u

theorem donor_pos (u : ℕ) : 0 < donor cell u := by
  unfold donor WalletLadderWords.C cell; omega

theorem donor_mod9 (u : ℕ) : donor cell u % 9 = 1 := by
  unfold donor WalletLadderWords.C cell; omega

/-- Explicit `B`/`C` form of the certificate, as in n-866d5e664b. -/
theorem certificate (u : ℕ) :
    let B := 27023769890578 + 21134460321792 * (277733303 + 387420489 * u)
    let C := 170422476850 + 61917364224 * (826504297371796701 + 1152921504606846976 * u)
    0 < C ∧ C < 2 ^ 30 * B ∧ C % 9 = 1 ∧
    shortcutStep^[30] B = shortcutStep^[80] (9 * C - 1) ∧
    shortcutStep^[30] (9 * B - 1) = shortcutStep^[80] C := by
  obtain ⟨_, _, price, lo, hi⟩ := entry u
  -- Rewrite the explicit B/C back to owner/donor syntactically, so the
  -- elaborator never has to unify `shortcutStep^[30]`/`^[80]` goals
  -- against `entry` by unfolding (that was the whnf timeout).
  have hB : owner .r40 cell u = 27023769890578 + 21134460321792 * (277733303 + 387420489 * u) := rfl
  have hC : donor cell u = 170422476850 + 61917364224 * (826504297371796701 + 1152921504606846976 * u) := rfl
  show 0 < 170422476850 + 61917364224 * (826504297371796701 + 1152921504606846976 * u) ∧ 170422476850 + 61917364224 * (826504297371796701 + 1152921504606846976 * u) < 2 ^ 30 * (27023769890578 + 21134460321792 * (277733303 + 387420489 * u)) ∧ (170422476850 + 61917364224 * (826504297371796701 + 1152921504606846976 * u)) % 9 = 1 ∧
    shortcutStep^[30] (27023769890578 + 21134460321792 * (277733303 + 387420489 * u)) = shortcutStep^[80] (9 * (170422476850 + 61917364224 * (826504297371796701 + 1152921504606846976 * u)) - 1) ∧
    shortcutStep^[30] (9 * (27023769890578 + 21134460321792 * (277733303 + 387420489 * u)) - 1) = shortcutStep^[80] (170422476850 + 61917364224 * (826504297371796701 + 1152921504606846976 * u))
  rw [← hB, ← hC]
  exact ⟨donor_pos u, price, donor_mod9 u, lo, hi⟩

/-- Original-rank crossed payment on the whole progression. -/
theorem paidCrossed (u : ℕ) :
    Row314PaidCrossed.PaidCrossed old (idx .r40 (277733303 + 387420489 * u)) := by
  obtain ⟨_, _, price, lo, hi⟩ := entry u
  -- Pre-type every component and rewrite `parent (idx ..)` to `axis ..`
  -- via `index_eq` syntactically.  Feeding `lo`/`hi` straight into the
  -- anonymous constructor makes the elaborator unify
  -- `parent (idx .r40 v)` with `owner .r40 cell u` by defeq, which is
  -- not definitional (it needs `index_eq`) and times out in `whnf`.
  have hpar : Row314CommonRank.parent (idx .r40 (277733303 + 387420489 * u)) =
      axis .r40 (277733303 + 387420489 * u) :=
    (WalletCriticalBookPrices.index_eq .r40 (277733303 + 387420489 * u)).symm
  have meets1 : Row314SmallerTransfers.Meets
      (Row314CommonRank.parent (idx .r40 (277733303 + 387420489 * u)))
      (9 * donor cell u - 1) := by
    rw [hpar]
    exact ⟨30, 80, lo⟩
  have meets2 : Row314SmallerTransfers.Meets
      (9 * Row314CommonRank.parent (idx .r40 (277733303 + 387420489 * u)) - 1)
      (donor cell u) := by
    rw [hpar]
    exact ⟨30, 80, hi⟩
  -- old (donor) ≤ K * donor < K * (2^30 * axis) = old axis = old (parent idx)
  have ceil : old (donor cell u) ≤ K * donor cell u :=
    WalletCurrentGateBlocks.ceiling (cell.n + cell.s * u)
  have rate : old (axis .r40 (277733303 + 387420489 * u)) =
      K * (2 ^ 30 * axis .r40 (277733303 + 387420489 * u)) :=
    WalletCriticalBookTransfer.price (z := .r40) (v := 277733303 + 387420489 * u)
      (fun h => by cases h)
  have price' : donor cell u < 2 ^ 30 * axis .r40 (277733303 + 387420489 * u) :=
    price
  have lt : K * donor cell u <
      old (Row314CommonRank.parent (idx .r40 (277733303 + 387420489 * u))) := by
    rw [hpar, rate]
    exact Nat.mul_lt_mul_of_pos_left price' (Nat.succ_pos _)
  exact Or.inr ⟨donor cell u, donor_pos u, donor_mod9 u, ceil.trans_lt lt,
    meets1, meets2⟩

/-- `Source.crossed` discharged on this progression: no `Source` index here. -/
theorem not_source (u : ℕ) :
    ¬ Row314ResidualBuyerRank.Source (idx .r40 (277733303 + 387420489 * u)) :=
  fun s => s.crossed (paidCrossed u)

#print axioms cell_ok
#print axioms certificate
#print axioms paidCrossed
#print axioms not_source

end CollatzConjecture.WalletMixedAnchorDepth18
