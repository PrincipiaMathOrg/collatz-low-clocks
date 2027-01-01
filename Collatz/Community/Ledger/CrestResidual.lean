import Collatz.Community.Ledger.SparseMeetLocalization
import Collatz.Community.Ledger.Residual4PureDrop
import Collatz.Community.Ledger.CrestLadderFamilyDeep
import Collatz.Community.Ledger.CrestLadderShare

/-! # The open statement off the crest-ladder meeting family

Let `S = TriplingMersenneSupport.S`, `Residual4 = TriplingFullHorizonResidual.Residual4`,
`Meet = OriginalWalletGraph.Meet` (two shortcut orbits meet, independent clocks) and
`InFamAll = CrestLadderFamilyDeep.InFamAll` (the 742 rows of `CrestLadderFamily` together with the
2526 deeper rows of `CrestLadderFamilyDeep`). On `InFamAll` the meeting `Meet B (9B-1)` is proved
(`CrestLadderFamilyDeep.famAll_meet`), so those parents leave every landed form of the open
statement:

* `collatz_iff_meet_off_crest`: the conjecture holds iff every `B > 0` in `S` outside `InFamAll`
  meets `9B-1` (from `SparseMeetLocalization.stepOnS_iff_meets`);
* `collatz_iff_meet_on_r4_off_crest`: the same on `S ∩ Residual4` outside `InFamAll`
  (from `Residual4MergeForm.collatz_iff_meet_on_r4`);
* `collatz_iff_meet_or_funded_on_r4_off_crest`, `collatz_iff_pure_drop_on_r4_off_crest`: the drop
  form of `Residual4MergeForm` and the pure-drop form of `Residual4PureDrop`, off `InFamAll`;
* `collatz_iff_stepOn_off_crest`: the conjecture is `StepOn (fun B => ¬ InFamAll B)`, and
  `collatz_iff_stepOn_r4_off_crest`: it is `StepOn (fun B => Residual4 B ∧ ¬ InFamAll B)`
  (`OneFamilyResidual.StepOn`, one-family rank `V`), since Step on `S ∩ InFamAll` holds
  (`stepOn_crest`, by `meet_label`; compare `CrestMeet.q_of_meet`).

Each hypothesis set is the landed one with the parents of `InFamAll` deleted, and every statement
is still an equivalence with the conjecture. On `S` the deletion is strict (`removed_share` below:
`S ∩ InFamAll` has positive lower share). On `S ∩ Residual4` the new forms are at least as weak as
the landed ones; whether `S ∩ Residual4 ∩ InFamAll` is non-empty is neither proved nor measured
here.

Size of the deleted set. Proved (`CrestLadderShare`, for the subfamily `CrestLadderFamily.InFam`):
for `X ≥ 2^60`, `#{c ≤ X | S c} ≤ 18822 * 24 * 2^46 * #{c ≤ X | S c ∧ InFam c}`
(`crest_share`, restated here for `InFamAll` as `removed_share`), so the deleted parents have
positive lower share of `S` (positive liminf of the counting share); and for every ladder height
`J`, with `X ≥ 2^(J+60)`, the parents of height at least `J` (certified meeting clock at least
`J + 2`, `tail_meet`) still have share at least `1 / (18822 * 24 * 2^(J+46))` (`tail_share`), so
the deletion is positive above every certified-clock threshold (the certified clock `t + j + 2` is
not shown to be the first meeting clock). The constants are lower bounds only.
Measured, not proved: on independent samples of `S` (`k` of 60, 120 and 200 bits) the `S`-share of
`InFamAll` is about `2e-3` (`CrestLadderFamilyDeep`), so the residual `S \ InFamAll` keeps about
`1 - 2e-3` of `S`; nothing here bounds or closes it.

Connection to Collatz: by `OneFamilyPaperSourceRule.collatz_iff_stepOnS`, the conjecture (the
content of noDivergentOrbit and noNontrivialCycle along the one-family route) is Step on `S`.
This file restates that open statement with a strictly smaller residual: the meeting of `B` and
`9B-1` (or Step at the one-family rank) only for sparse parents outside the proved crest-ladder
meeting family. It is a restatement, not a closure. -/

namespace CollatzConjecture.CrestResidual

open OriginalWalletGraph (Meet Funded)
open TriplingFullHorizonResidual (Residual4)
open CrestLadderFamilyDeep (InFamAll famAll_meet)

/-- **Meet form off the crest family.** -/
theorem collatz_iff_meet_off_crest :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → ¬ InFamAll B → Meet B (9*B-1) := by
  rw [OneFamilyPaperSourceRule.collatz_iff_stepOnS, SparseMeetLocalization.stepOnS_iff_meets]
  constructor
  · intro h B pB hS _
    exact h B pB hS
  · intro h B pB hS
    by_cases hc : InFamAll B
    · exact famAll_meet hc
    · exact h B pB hS hc

/-- **Meet form on `S ∩ Residual4` off the crest family.** -/
theorem collatz_iff_meet_on_r4_off_crest :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → Residual4 B → ¬ InFamAll B →
        Meet B (9*B-1) := by
  rw [Residual4MergeForm.collatz_iff_meet_on_r4]
  constructor
  · intro h B pB hS hR _
    exact h B pB hS hR
  · intro h B pB hS hR
    by_cases hc : InFamAll B
    · exact famAll_meet hc
    · exact h B pB hS hR hc

/-- **Drop form on `S ∩ Residual4` off the crest family.** -/
theorem collatz_iff_meet_or_funded_on_r4_off_crest :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → Residual4 B → ¬ InFamAll B →
        (Meet B (9*B-1) ∨ (Funded B B ∧ Funded B (9*B-1))) := by
  rw [Residual4MergeForm.collatz_iff_meet_or_funded_on_r4]
  constructor
  · intro h B pB hS hR _
    exact h B pB hS hR
  · intro h B pB hS hR
    by_cases hc : InFamAll B
    · exact Or.inl (famAll_meet hc)
    · exact h B pB hS hR hc

/-- **Pure-drop form on `S ∩ Residual4` off the crest family.** -/
theorem collatz_iff_pure_drop_on_r4_off_crest :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → Residual4 B → ¬ InFamAll B →
        ((B < 196609 ∧ Meet B (9*B-1)) ∨
          ((∃ i, 0 < shortcutStep^[i] B ∧ 196609 * shortcutStep^[i] B ≤ B) ∧
            (∃ i, 0 < shortcutStep^[i] (9*B-1) ∧ 196609 * shortcutStep^[i] (9*B-1) ≤ B))) := by
  constructor
  · intro h B pB hS hR _
    exact Residual4PureDrop.collatz_iff_pure_drop_on_r4.mp h B pB hS hR
  · intro h
    apply collatz_iff_meet_or_funded_on_r4_off_crest.mpr
    intro B pB hS hR hc
    rcases h B pB hS hR hc with ⟨_, m⟩ | ⟨⟨i, pi, si⟩, ⟨j, pj, sj⟩⟩
    · exact Or.inl m
    · exact Or.inr ⟨⟨_, pi, si, i, 0, rfl⟩, ⟨_, pj, sj, j, 0, rfl⟩⟩

/-- Step at the one-family rank holds on `S ∩ InFamAll`. -/
theorem stepOn_crest : OneFamilyResidual.StepOn InFamAll :=
  Residual4MergeForm.stepOn_of_meet (fun _ _ _ hc => famAll_meet hc)

/-- **Step form off the crest family.** -/
theorem collatz_iff_stepOn_off_crest :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn (fun B => ¬ InFamAll B) :=
  OneFamilyResidual.collatz_iff_stepOn_residual
    (fun P hp B pB hS hc below => stepOn_crest P hp B pB hS (not_not.mp hc) below)

/-- **Step form on `Residual4` off the crest family.** -/
theorem collatz_iff_stepOn_r4_off_crest :
    (∀ n, 0 < n → ReachesOne n) ↔
      OneFamilyResidual.StepOn (fun B => Residual4 B ∧ ¬ InFamAll B) := by
  apply OneFamilyResidual.collatz_iff_stepOn_residual
  intro P hp B pB hS hc below
  by_cases hR : Residual4 B
  · have hf : InFamAll B := by
      by_contra hn
      exact hc ⟨hR, hn⟩
    exact stepOn_crest P hp B pB hS hf below
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B pB hS hR below

/-- Sparse parents up to `X` in the crest family `InFamAll` (deleted from the residual). -/
noncomputable def removedUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun c => TriplingMersenneSupport.S c ∧ InFamAll c)

/-- **Positive share deleted.** For `X ≥ 2^60`, at least one sparse parent up to `X` in
`18822 * 24 * 2^46` lies in `InFamAll`, hence outside every residual of this file. -/
theorem removed_share (X : ℕ) (large : 2 ^ 60 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822 * 24 * 2 ^ 46 * (removedUpTo X).card := by
  classical
  refine (CrestLadderShare.crest_share X large).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro c hc
  obtain ⟨a, b, f⟩ := CrestLadderShare.mem_famUpTo.mp hc
  unfold removedUpTo
  exact Finset.mem_filter.mpr ⟨a, b, Or.inl f⟩

#print axioms collatz_iff_meet_off_crest
#print axioms collatz_iff_meet_on_r4_off_crest
#print axioms collatz_iff_meet_or_funded_on_r4_off_crest
#print axioms collatz_iff_pure_drop_on_r4_off_crest
#print axioms collatz_iff_stepOn_off_crest
#print axioms collatz_iff_stepOn_r4_off_crest
#print axioms removed_share

end CollatzConjecture.CrestResidual
