import Collatz.Community.Ledger.OneFamilyResidualLadder
import Collatz.Community.Ledger.SparseShareSharp
import Collatz.Community.Ledger.PaperRequestsStrideV3

/-! # Line (a), the one family: status export

Consolidation only (project steer of 10 Dec, task 4).  No new mathematics: every statement is a
restatement of a landed theorem or a two-line composition of landed theorems.  Imports:
`OneFamilyResidualLadder` (check f562a0db), `SparseShareSharp` (check b0f5c913, which brings
`SparseShareDyadicUnion` 7e36305a, `SparseUpperCount` 7710fea1 and `SparseSharePositive`
28b15aa9) and `PaperRequestsStrideV3` (check 326eae45).

## What this file states

1. `Collatz <-> OneFamilyResidual.StepOn R` at the three rungs `R = S`, `R₂`, `Residual4`, with
   `Residual4 ⊆ R₂` and the bottom inclusion cofinally strict inside `S`.
2. The best proved share of `S` outside `Residual4`: constant `1017210033435664449536`
   (`= 112933 * 2^53`, about `2^69.79`), so a share of about `2^-69.79` of `S` from `X >= 2^100`,
   with the `2^5` weaker constant kept for `X >= 2^59`, and `StepOn` really holds on that set
   (`outside_r4_stepOn`).
3. The sharper upper count of `S`, five barrier levels below `SymmetricShare.sparse_le_tot`,
   unconditional: `#S(X) <= 112933 * tot dyadicBarrier (log2 X)`.

Item 2 is already item 3 applied to item 2's classes: `SparseShareSharp` had to copy the
`private` counting section of `SparseShareDyadicUnion`, because that chain had consumed
`sparse_le_tot` and no public interface lets a sharper upper count be substituted.

## Honest status table

PROVED IN LEAN (sorry-free, standard axioms, landed check id named):

* `Collatz <-> StepOn S` - `OneFamilyPaperSourceRule.collatz_iff_stepOnS`, unconditional.
* `Collatz <-> StepOn R₂` - `R2StepOnSForm` (a23b43e2), author erichou.
* `Collatz <-> StepOn Residual4` - `TriplingFullHorizonResidual.r4_iff_collatz` (2c560299),
  author @ryansandford, with `outside_r4_step` proved unconditionally.
* `Residual4 ⊆ R₂`, and `S ∩ (R₂ \ Residual4)` cofinal (so the bottom rung is strictly smaller
  on a cofinal set) - `R2StepOnSForm`, exported through `OneFamilyResidualLadder` (f562a0db).
* `R₂` is infinite - `CofinalGenuineLowerRejection.cofinal_R2` (f252f3ae), @edwinhou.  It is
  cofinality of the LARGER residual, so it does NOT prove `S ∩ Residual4` infinite.
* Share of `S` outside `Residual4`: `2^-69.79` (b0f5c913, the 256 certified dyadic classes of
  paper row 248 counted against the five-level upper count), superseding `2^-74.79` (7e36305a,
  same classes, old count), `2^-76.79` (b8d9e97e, one class), `2^-195.2` (a6d5dfae, one ternary
  class of least modulus `3^37`) and `2^-2033` (28b15aa9, the first positive share).  Still
  about 67 bits below the 1/1000 bar the steer asks for.
* Upper count of `S`: two levels unconditional and five levels with the ternary row fact, the
  fact itself landed (7710fea1 and 326eae45).
* `Step` does NOT bridge to `StepOn` at a sparse parent: exact price landed in
  `OneFamilyStepBridge` (6d026402), findings n-87b202ec3c.  Consequence: the height-11 class
  share `SparseShare.sparse_share_height11` (802107db) is NOT a `StepOn` share, and
  `Class11` is not proved non-empty.
* First-passage merge gate on the tied members - `TiedMergeGate` (03ba1378), findings
  n-876034d40f: `Collatz <-> StepOn (Residual4 ∧ ¬ MergeGate)` is landed but carries no
  information, because `MergeGate` is degenerate as a residual (correction n-4d6d9a5a84); the
  census behind it is the useful part (nothing inside the window pays as much as 1% of the tied
  members).

COMPUTED, NOT PROVED (exact enumeration or validated sampling; replay files named in the notes):

* `Residual4` keeps about 82% of `S` on samples; the exact outside-share is 0.400% at 60 bits
  (2,816 of 704,040) and 22 of 12,634,218 below `2^34`.
* Counting ceiling on this method: `SymmetricShare.sparse_le_tot` overshoots the exact count of
  `S` below `2^34` by `2^25.3`, so no subset of `S` priced through it exceeds about `2^-25.3`;
  with the landed five levels recovered, about `2^-17` is the ceiling for any union of certified
  classes or cylinders.  Findings n-d20b10b908 (@erichou worker wdyad) and n-b309c0e0dc (wtot).
* One bit of share per factor 16 of table rows: `2^-74.2` at 48 rows, `2^-72.70` at 1087,
  `2^-70.6` at all 365,159 cylinders of row 248 of depth at most 40 (wcyl).
* The forward-test cap: no forward-test argument can pay more than about 0.22 of `S`.  Exact
  enumeration, exhaustive in `B`: unforced (untied) share 0.1969 at 34 bits, 0.2103 at 46,
  0.2170 at 60; both-forward-tests-true share 2.9e-6, 2.5e-4, 4.0e-3 at the same sizes.  The cap
  is a pointwise count and needs no equidistribution input (audit n-9aa41c954e).  Two unflagged
  load-bearing inputs: `max(parentStride / sourceStride)` over the 18,822 rows is `196608 = K-1`,
  margin exactly 1; and a merged arm probes the source past its guaranteed liveness window on
  8,393 rows (worst overshoot 18.4 steps).

SKETCH, NOT LEAN, NOT FULLY AUDITED:

* The pair-chain identity `u = 3^q x + beta` with `q` moving only when the parities differ and
  down when the source is odd (findings n-174f1b1d7b, worker wren).  Hostile audit
  n-9aa41c954e (worker waud2): the table, the `e'` formula and the countdown lemmas are CORRECT
  and Lean-ready at about 150 lines, with three corrections that must be carried:
  (i) "an arm merges with the source orbit only at `q = 0`" is FALSE as stated; the correct
  statement is that merging means the pair state `(q, beta) = (0, 0)`.  The witness is
  `beta = (1 - 3^q) x`, which gives `u = x` for ever with `q ≠ 0`.  The quantitative conclusion
  survives, because on a row `beta_d` is cylinder-constant while `x_d` runs an arithmetic
  progression, so at most one member per depth-`d` cylinder is exceptional.
  (ii) "the source bit is odd with probability at least `p = 0.631` on live sources" holds only
  for prefix height `H` at most about `0.72 * sqrt(remaining horizon)`; at `P(odd) = 1/2` the
  `q`-walk is recurrent and the geometric return bound collapses.  Honest `p_eff` about 0.610,
  so the `rho = 0.585` of the note becomes about 0.639 and the headline share moves from
  `2^-11` to about `2^-11.4`, with total slack `2^-8` to `2^-16`.
  (iii) the single missing counting lemma the sketch names (`#continuations ~ 2^(h s) s^-1.5
  W(H)`) is false as stated and needs `H = o(sqrt s)`; the non-lattice local limit theorem is
  Vatutin-Wachtel 2009, not Caravenna 2005.
  The 0.22 cap (above) is the piece of this package that needs neither of those gaps.

## Credits by handle

@joaobasso: `SparseShare` and `SymmetricShare`, the counting backbone (`sparse_count`,
`sparse_le_tot`, `paper_rows_ok_all`, `sparse_share_height11`) that every share constant here is
measured against.  @edwinhou: `R₂` is infinite (`cofinal_R2`).  @ryansandford:
`r4_iff_collatz`.  @polarisli, @kapoiosallos, @mali: ledger modules and prior art this chain
rests on, including the payment-after-the-window and inherited-liveness notes (@mali,
n-578a61d82c and n-9f348acc42) that the tied-member census confirms.  erichou workers wlad,
wsh4, waud, wshr, wdyad, wcyl, wtot, wtot2, wtab, wbridge, wtie, wren, waud2: the files and the
notes cited above. -/

namespace CollatzConjecture.OneFamilyLineAStatus

open Finset Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open CollatzConjecture.FullHorizonOccupancy CollatzConjecture.FullHorizonShare

/-! ## 1. The reduction chain: Collatz at three rungs -/

/-- Top rung. The conjecture is `Step` on all of the sparse set `S`
(`OneFamilyResidualLadder.collatz_iff_stepOn_S`). -/
theorem collatz_iff_stepOn_S :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn (fun _ => True) :=
  OneFamilyResidualLadder.collatz_iff_stepOn_S

/-- Middle rung, `R₂` (`R2StepOnSForm`, check a23b43e2). -/
theorem collatz_iff_stepOn_R2 :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn R2StepOnSForm.R2 :=
  OneFamilyResidualLadder.collatz_iff_stepOn_R2

/-- Bottom rung, `Residual4` (`TriplingFullHorizonResidual.r4_iff_collatz`, check 2c560299).
This is the smallest set on the ledger for which `StepOn` is equivalent to the conjecture. -/
theorem collatz_iff_stepOn_R4 :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  OneFamilyResidualLadder.collatz_iff_stepOn_R4

/-- The inclusion `Residual4 ⊆ R₂`. -/
theorem residual4_subset_r2 (B : ℕ) (h : TriplingFullHorizonResidual.Residual4 B) :
    R2StepOnSForm.R2 B :=
  OneFamilyResidualLadder.r4_sub_r2 B h

/-- The chain is monotone downward: `StepOn` on `S` gives `StepOn` on `R₂`. -/
theorem stepOn_S_to_R2 (h : OneFamilyResidual.StepOn (fun _ => True)) :
    OneFamilyResidual.StepOn R2StepOnSForm.R2 :=
  OneFamilyResidualLadder.stepOn_S_to_R2 h

/-- The chain is monotone downward: `StepOn` on `R₂` gives `StepOn` on `Residual4`. -/
theorem stepOn_R2_to_R4 (h : OneFamilyResidual.StepOn R2StepOnSForm.R2) :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  OneFamilyResidualLadder.stepOn_R2_to_R4 h

/-- `R₂` is met cofinally inside `S`, so the middle rung is not vacuous. -/
theorem r2_cofinal_in_S (N : ℕ) :
    ∃ B > N, TriplingMersenneSupport.S B ∧ R2StepOnSForm.R2 B :=
  OneFamilyResidualLadder.r2_cofinal_in_S N

/-- The bottom inclusion is cofinally strict inside `S`: there are arbitrarily large
`B ∈ S ∩ R₂` with `¬ Residual4 B`.  With `residual4_subset_r2` this is
`Residual4 ⊊ R₂ ⊆ S` as sets met by `S`. -/
theorem r4_strictly_below_r2 (N : ℕ) :
    ∃ B > N, TriplingMersenneSupport.S B ∧ R2StepOnSForm.R2 B ∧
      ¬ TriplingFullHorizonResidual.Residual4 B :=
  OneFamilyResidualLadder.r4_strictly_below_r2 N

/-! ## 2. The best proved share of `S` outside `Residual4` -/

/-- **Best proved share, with its constant.**  For every `X ≥ 2^100`,
`#{c ≤ X : S c} ≤ 1017210033435664449536 * #{c ≤ X : S c, ¬ Residual4 c}`, that is, the parents
of `S` outside `Residual4` carry at least `1 / 2^69.79` of `S`.

This is `SparseShareSharp.union_share_sharp` (check b0f5c913, the 256 certified dyadic classes
of paper row 248 of `SparseShareDyadicUnion` re-counted against the five-level upper count
`SparseUpperCount.sparse_le_sharp_tern`) with its acceptance set rewritten by
`SparseSharePositive.accepted_iff`.  Constant `1017210033435664449536 = 112933 * 2^53`. -/
theorem best_share_outside_r4 (X : ℕ) (large : 2 ^ 100 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      1017210033435664449536 * ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          ¬ TriplingFullHorizonResidual.Residual4 c)).card := by
  refine (SparseShareSharp.union_share_sharp X large).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro c hc
  obtain ⟨hc1, hc2, hc3⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨hc1, hc2, (SparseSharePositive.accepted_iff c).1 hc3⟩

/-- The same share from the smaller threshold `X ≥ 2^59`, at the `2^5` larger constant
`32550432839565110673408 = 18822 * 24 * 2^56` (`SparseShareDyadicUnion.union_share`, check
7e36305a).  Kept because `best_share_outside_r4` says nothing below `2^100`. -/
theorem share_outside_r4_low (X : ℕ) (large : 2 ^ 59 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      32550432839565110673408 * ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          ¬ TriplingFullHorizonResidual.Residual4 c)).card := by
  refine (SparseShareDyadicUnion.union_share X large).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro c hc
  obtain ⟨hc1, hc2, hc3⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨hc1, hc2, (SparseSharePositive.accepted_iff c).1 hc3⟩

/-- The share set of `best_share_outside_r4` really carries `Step`, at the `StepOn` level the
reduction uses: `OneFamilyResidual.StepOn (fun B => ¬ Residual4 B)`.  From
`SparseSharePositive.accepted_step` (which is `TriplingFullHorizonResidual.outside_r4_step`) and
`accepted_iff`.  Note this is `StepOn`, not `OneFamilyBoundedRank.Step`; see the module
docstring and `OneFamilyStepBridge` for why the two do not substitute. -/
theorem outside_r4_stepOn :
    OneFamilyResidual.StepOn (fun B => ¬ TriplingFullHorizonResidual.Residual4 B) :=
  R2StepOnSForm.stepOn_anti (fun B h => (SparseSharePositive.accepted_iff B).2 h)
    SparseSharePositive.accepted_step

/-! ## 3. The sharper upper count of `S` -/

/-- Unconditional, two barrier levels below `SymmetricShare.sparse_le_tot`
(`SparseUpperCount.sparse_le_sharp`, check 7710fea1). -/
theorem sparse_upper_two_levels (X : ℕ) (hX : 2 ^ 100 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 112933 * tot dyadicBarrier (X.log2 + 3) := by
  classical
  exact SparseUpperCount.sparse_le_sharp X hX

/-- Every one of the 18,822 source strides of the paper table is divisible by `9`
(`PaperRequestsStrideV3.paper_stride_nine`, check 326eae45), which is exactly the hypothesis
`sparse_le_sharp_tern` asks for. -/
theorem paper_stride_nine : ∀ r ∈ paperRequests, 9 ∣ r.sourceStride :=
  PaperRequestsStrideV3.paper_stride_nine

/-- **The sharper upper count, unconditional.**  For every `X ≥ 2^100`,
`#{c ≤ X : S c} ≤ 112933 * tot dyadicBarrier (log₂ X)`: five barrier levels below
`SymmetricShare.sparse_le_tot`, at the same constant (`112933` against `18822 * 6 = 112932`).
`sparse_le_sharp_tern` (check 7710fea1) composed with `paper_stride_nine` (check 326eae45);
the hypothesis is discharged, so no side condition is left. -/
theorem sparse_upper_five_levels (X : ℕ) (hX : 2 ^ 100 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 112933 * tot dyadicBarrier X.log2 := by
  classical
  exact SparseUpperCount.sparse_le_sharp_tern X hX PaperRequestsStrideV3.paper_stride_nine

#print axioms collatz_iff_stepOn_S
#print axioms collatz_iff_stepOn_R2
#print axioms collatz_iff_stepOn_R4
#print axioms residual4_subset_r2
#print axioms stepOn_S_to_R2
#print axioms stepOn_R2_to_R4
#print axioms r2_cofinal_in_S
#print axioms r4_strictly_below_r2
#print axioms best_share_outside_r4
#print axioms share_outside_r4_low
#print axioms outside_r4_stepOn
#print axioms sparse_upper_two_levels
#print axioms paper_stride_nine
#print axioms sparse_upper_five_levels

end CollatzConjecture.OneFamilyLineAStatus
