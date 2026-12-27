import Collatz.Community.Ledger.CrestMeet
import Collatz.Community.Ledger.CrestLadderFamily
import Collatz.Community.Ledger.CrestLadderFamilyDeep
import Collatz.Community.Ledger.CrestLadderShare
import Collatz.Community.Ledger.CrestLadderFirstMeeting
import Collatz.Community.Ledger.CrestResidual
import Collatz.Community.Ledger.CrestResidual4Member
import Collatz.Community.Ledger.CrestResidual4Mechanism
import Collatz.Community.Ledger.CrestRay7Residual4

/-! # The crest variable-clock meeting line: one export

This file adds no mathematics. It bundles, in the single theorem `crest_line`, the landed
statements of the crest-ladder line, each with its exact landed statement and proved by the
landed lemma.

## What is proved

1. **Meeting** (`CrestLadderFamilyDeep.famAll_meet`): every parent `B` of the union family
   `InFamAll` (742 rows of `CrestLadderFamily` and 2526 deeper rows of `CrestLadderFamilyDeep`)
   meets `9B-1`, with the input-dependent clock `t + j + 2` and no rank or `Below` hypothesis.
   **First meeting** (`CrestLadderFirstMeeting.fam_first`): on `CrestLadderFamily.InFam` the
   certified clock `c` is the first meeting clock (`Optimal c B`) as soon as `2 * 3^(c-1) < B`.
2. **Positive shares of `S`** (lower bounds, constants not optimised):
   `CrestLadderShare.crest_share` (`InFam`, `X ≥ 2^60`, constant `18822 * 24 * 2^46`),
   `CrestLadderShare.tail_share` (ladder height at least `J`, every `J`), and
   `CrestLadderFirstMeeting.exact_clock_share_crest` (exact first meeting clock `J`, every
   `J ≥ 15`).
3. **Residual equivalence** (`CrestResidual.collatz_iff_meet_off_crest`): the conjecture holds
   iff every `B > 0` in `S` outside `InFamAll` meets `9B-1`.
4. **An `S ∩ Residual4` member** (`CrestResidual4Member.member`, `par_large`):
   `B = 801985368826` lies in `S ∩ Residual4 ∩ InFamAll`, so the `Residual4` removal is
   nonvacuous.
5. **Merged-drop exit** (`CrestResidual4Mechanism.crest_not_r4_of_late_drop`): a paid value of
   the lower arm at or after a meeting clock, inside the horizon `log2 B + 1`, puts `B` outside
   `Residual4`.
6. **Conditional `Residual4` share** (`CrestRay7Residual4.crest_r4_share_of_routeFree`): under
   `RouteFreeShare`, a positive lower share of `S` lies in `S ∩ Residual4 ∩ InFam` (ray 7 class).

## What is left

* `CrestRay7Residual4.RouteFreeShare`: a positive proportion of the live ray-7 class parents has
  no paid backward route into the lower arm. Not proved (sampled: none of 560 live parents has
  one).
* The `S ∩ Residual4` share on request ray 4: measured, not proved, to decay (crest parents of
  ray 4 leave `Residual4` through the merged drop of item 5); no unconditional positive share of
  `S ∩ Residual4 ∩ InFamAll` is proved.
* The residual `S \ InFamAll` itself: nothing here bounds or closes it.

## Steer status

Measured, not proved: the `S`-share of `InFamAll` is about `2e-3` (samples at `k` of 60, 120,
200 bits). The proved lower bound is `1 / (18822 * 24 * 2^46)`; a share of `1/1000` is not
proved for the union.

Connection to Collatz: by `OneFamilyPaperSourceRule.collatz_iff_stepOnS` and
`SparseMeetLocalization.stepOnS_iff_meets`, the conjecture (the content of noDivergentOrbit and
noNontrivialCycle along the one-family route) is the meeting of every sparse parent `B` with
`9B-1`. This line proves that meeting on the explicit crest family, with positive lower share of
`S` and exact first meeting clocks, and restates the open statement on the residual outside it
(item 3). It is a partial result and a restatement, not a proof of noDivergentOrbit or
noNontrivialCycle. -/

namespace CollatzConjecture.CrestLineExport

/-- **The crest line.** The exported facts, each with its exact landed statement. -/
theorem crest_line :
    -- 1. meeting on the union family
    (∀ B, CrestLadderFamilyDeep.InFamAll B → OriginalWalletGraph.Meet B (9*B-1)) ∧
    -- 1'. first-meeting optimality on `CrestLadderFamily.InFam`
    (∀ B, CrestLadderFamily.InFam B →
      ∃ c, shortcutStep^[c] B = shortcutStep^[c] (9 * B - 1) ∧
        (2 * 3 ^ (c - 1) < B → OriginalMeetingClockShares.Optimal c B)) ∧
    -- 2. positive lower shares of `S`
    (∀ X, 2 ^ 60 ≤ X →
      (SymmetricShare.sparseUpTo X).card ≤
        18822 * 24 * 2 ^ 46 * (CrestLadderShare.famUpTo X).card) ∧
    (∀ J X, 2 ^ (J + 60) ≤ X →
      (SymmetricShare.sparseUpTo X).card ≤
        18822 * 24 * 2 ^ (J + 46) * (CrestLadderShare.tailUpTo J X).card) ∧
    (∀ J, 15 ≤ J → ∀ X, 2 ^ (2 * J + 30) ≤ X →
      (OriginalSourceShareTransfer.sites X).card ≤
        18822 * 24 * 2 ^ (J + 31) *
          (OriginalSourceShareTransfer.funded (OriginalMeetingClockShares.Optimal J) X).card) ∧
    -- 3. residual equivalence
    ((∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → ¬ CrestLadderFamilyDeep.InFamAll B →
        OriginalWalletGraph.Meet B (9*B-1)) ∧
    -- 4. the `S ∩ Residual4 ∩ InFamAll` member
    (TriplingMersenneSupport.S CrestResidual4Member.par ∧
      TriplingFullHorizonResidual.Residual4 CrestResidual4Member.par ∧
      CrestLadderFamilyDeep.InFamAll CrestResidual4Member.par) ∧
    (196609 ≤ CrestResidual4Member.par ∧ CrestResidual4Member.par = 801985368826) ∧
    -- 5. merged-drop exit from `Residual4`
    (∀ B s i, B % 144 = 10 → shortcutStep^[s] B = shortcutStep^[s] (9*B-1) → s ≤ i →
      i ≤ B.log2+1 → 0 < shortcutStep^[i] B → 196609*shortcutStep^[i] B ≤ B →
      ¬ TriplingFullHorizonResidual.Residual4 B) ∧
    -- 6. conditional `Residual4` share
    (CrestRay7Residual4.RouteFreeShare →
      ∃ K X0 : ℕ, ∀ X, X0 ≤ X →
        (SymmetricShare.sparseUpTo X).card ≤ K * (CrestRay7Residual4.crestR4UpTo X).card) :=
  ⟨@CrestLadderFamilyDeep.famAll_meet,
   @CrestLadderFirstMeeting.fam_first,
   CrestLadderShare.crest_share,
   CrestLadderShare.tail_share,
   @CrestLadderFirstMeeting.exact_clock_share_crest,
   CrestResidual.collatz_iff_meet_off_crest,
   CrestResidual4Member.member,
   CrestResidual4Member.par_large,
   @CrestResidual4Mechanism.crest_not_r4_of_late_drop,
   CrestRay7Residual4.crest_r4_share_of_routeFree⟩

#print axioms crest_line

end CollatzConjecture.CrestLineExport
