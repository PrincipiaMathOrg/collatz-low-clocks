import Collatz.Community.Ledger.RowZeroResidualShare
import Collatz.Community.Ledger.RowZeroOvershootTail
import Collatz.Community.Ledger.Residual4MergeForm

/-! # Drop route: the 1/1000 share of StepOn Residual4, reduced to the row-zero drop input

**Role.** This file reduces the steer's target, StepOn `Residual4` on at least `1/1000` of the
original sparse parents `S` in every large band, to one counting input on row zero, `hrow`.
It proves no counting estimate itself. It only converts drops into callbacks and moves the
count from `rowZeroBand ∩ Residual4` to `actual = S`-in-band, with the landed budget
`RowZeroResidualShare.analytic` (`#actual b ≤ 431·survivors b` for `b > 3000`).

**Hypothesis (`hrow`), an explicit parameter, never an axiom.**
`∃ b₀, ∀ b ≥ b₀, 431 · survivors b ≤ 1000 · #{B ∈ rowZeroBand b : Residual4 B ∧ Drops B}`,
where `survivors b = #((rowZeroBand b).filter Residual4)` (`RowZeroResidualShare.survivors`) and
`Drops B := (∃ j, 196609·T^[j](4B-1) ≤ B) ∧ (∃ j, 196609·T^[j] B ≤ B)` with `T = shortcutStep`
(both arms of `B` reach a value `y` with `196609·y ≤ B`; no horizon on `j`). Equivalently,
`#{B ∈ rowZeroBand b ∩ Residual4 : ¬ Drops B} ≤ 0.569·survivors b` for all large `b`.

**Conclusion (`final_share`).** There is `b₀` such that for every band `b ≥ b₀`,
`#(actual b) ≤ 1000 · #{B ∈ actual b : Residual4 B ∧ Callback B}`,
where `actual b = RegistryParentCover.actual b = (Ico 2^b 2^(b+1)).filter TriplingMersenneSupport.S`
is the set of original sparse parents `S` in band `b`, and `Callback B = OriginalWalletGraph.Callback B`
is `∀ P, (∀ n, P n ↔ P (shortcutStep n)) → TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B → Q P B`,
which is exactly what `OneFamilyResidual.StepOn Residual4` demands at a `B > 0` in `S ∩ Residual4`
(this is how `Residual4MergeForm.collatz_iff_meet_or_funded_on_r4` discharges `StepOn` with
`callback_of_funded`). So StepOn `Residual4` holds on at least `1/1000` of `S` in every band `b ≥ b₀`
(and a fortiori on at least `1/1000` of `S ∩ Residual4`).

**How `hrow` is supplied (on paper, not in this file).** The drop route supplies `hrow` on paper
from: the fixed-window 2-adic equidistribution (U_N) of `T^(b+3)(4B-1) mod 2^N` on row zero
(findings n-da854fcc76 for N = 1,2; the same proof for fixed N, which is not separately refereed),
the overshoot tail `RowZeroOvershootTail.overshoot_tail_residual4`, `RowZeroResidualShare.analytic`
(`#rowZeroBand ≤ 4·survivors`), a barrier/Chernoff bound for the upper arm, and for the lower arm
kelvinleung's exceptional bound n-f9b199b369 (`#{¬Low₀ ∧ ¬Merged} = o(#rowZeroBand)`) together
with our landed `LowerArmOfMerged` (`lower_of_merged`), `PairedMergerBridge` and `PairedAffineLift`.
That paper derivation is not machine-checked; only the implication `hrow → target` below is.

**Connection to the conjecture.** `OneFamilyResidualLadder.collatz_iff_stepOn_R4` states
`(∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn Residual4`. The left side is the
conjecture; by `Collatz.Reduction` (`collatz_of_open_steps`, `open_steps_of_collatz`) the conjecture
is exactly `NoNontrivialCycle ∧ NoDivergentOrbit`, the two open steps `noNontrivialCycle` and
`noDivergentOrbit` of `Collatz/OpenSteps.lean`. The right side is the callback at every `B > 0` in
`S ∩ Residual4`. `final_share` gives that callback on a `1/1000` share of `S` in each large band,
not at every `B`; it does not prove either open step.

Conversion lemmas used: `RowZeroResidualShare.analytic` (`.1`), `RowZeroResidualShare.genuine`
(private, via `open private`; `rowZeroBand ∩ Residual4 ⊆ actual ∩ Residual4`),
`RegistryParentCover.actual`/`bandOf` (membership gives `S B`),
`Residual4MergeForm.callback_of_funded`, `OriginalWalletGraph.meet_trans`, and
`T^[2](4B-1) = 9B-1`. -/

namespace CollatzConjecture.DropRouteFinalShare
open Finset OriginalWalletGraph RegistryRowZeroWordCount RegistryParentCover TriplingFullHorizonResidual
open RowZeroResidualShare
open private genuine from Collatz.Community.Ledger.RowZeroResidualShare

/-- Both arms of `B` reach a paid value `y` (`196609·y ≤ B`); no horizon is imposed. -/
def Drops (B : ℕ) : Prop :=
  (∃ j, 196609 * shortcutStep^[j] (4*B-1) ≤ B) ∧ (∃ j, 196609 * shortcutStep^[j] B ≤ B)

theorem step_pos {y : ℕ} (hy : 0 < y) : 0 < shortcutStep y := by
  unfold shortcutStep
  split_ifs with h
  · rw [Nat.even_iff] at h; omega
  · omega

theorem iterate_pos {x : ℕ} (hx : 0 < x) : ∀ j, 0 < shortcutStep^[j] x
  | 0 => hx
  | j+1 => by rw [Function.iterate_succ_apply']; exact step_pos (iterate_pos hx j)

theorem two_steps {B : ℕ} (hB : 0 < B) : shortcutStep^[2] (4*B-1) = 9*B-1 := by
  have h1 : shortcutStep (4*B-1) = 6*B-1 := by
    unfold shortcutStep
    rw [if_neg (by rw [Nat.even_iff]; omega)]
    omega
  have h2 : shortcutStep (6*B-1) = 9*B-1 := by
    unfold shortcutStep
    rw [if_neg (by rw [Nat.even_iff]; omega)]
    omega
  show shortcutStep (shortcutStep (4*B-1)) = 9*B-1
  rw [h1, h2]

/-- Per-`B` conversion: both drops give the literal callback
(via `Residual4MergeForm.callback_of_funded`). -/
theorem callback_of_drops {B : ℕ} (hB : 0 < B) (hS : TriplingMersenneSupport.S B) (h : Drops B) :
    Callback B := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  apply Residual4MergeForm.callback_of_funded hS
  · exact ⟨shortcutStep^[j] B, iterate_pos hB j, hj, ⟨j, 0, rfl⟩⟩
  · refine ⟨shortcutStep^[i] (4*B-1), iterate_pos (by omega) i, hi, ?_⟩
    exact meet_trans (⟨0, 2, (two_steps hB).symm⟩ : Meet (9*B-1) (4*B-1)) ⟨i, 0, rfl⟩

open Classical in
/-- **Final share theorem (drop route, ledger form).** Hypothesis `hrow` (row-zero drop input):
for all large bands `b`, `431·survivors b ≤ 1000·#{B ∈ rowZeroBand b : Residual4 B ∧ Drops B}`.
Conclusion: for all large bands `b`, `#(actual b) ≤ 1000·#{B ∈ actual b : Residual4 B ∧ Callback B}`,
i.e. StepOn `Residual4` holds on at least `1/1000` of the original sparse parents `S` in band `b`. -/
theorem final_share
    (hrow : ∃ b0, ∀ b ≥ b0, 431 * survivors b ≤
      1000 * ((rowZeroBand b).filter (fun B => Residual4 B ∧ Drops B)).card) :
    ∃ b0, ∀ b ≥ b0, (actual b).card ≤
      1000 * ((actual b).filter (fun B => Residual4 B ∧ Callback B)).card := by
  obtain ⟨b0, h⟩ := hrow
  refine ⟨max b0 3001, fun b hb => ?_⟩
  have h1 := (analytic (L := b) (by omega)).1
  have h2 := h b (le_of_max_le_left hb)
  have hsub : (rowZeroBand b).filter (fun B => Residual4 B ∧ Drops B) ⊆
      (actual b).filter (fun B => Residual4 B ∧ Callback B) := by
    intro B hB
    obtain ⟨hmem, hR, hD⟩ := mem_filter.mp hB
    have hg := genuine b (mem_filter.mpr ⟨hmem, hR⟩)
    have hact := (mem_filter.mp hg).1
    have hS : TriplingMersenneSupport.S B := by
      unfold actual bandOf at hact
      exact (mem_filter.mp hact).2
    have hpos : 0 < B := by
      unfold rowZeroBand at hmem
      have := (mem_filter.mp hmem).2.1
      omega
    exact mem_filter.mpr ⟨hact, hR, callback_of_drops hpos hS hD⟩
  have h3 := card_le_card hsub
  omega

end CollatzConjecture.DropRouteFinalShare

#print axioms CollatzConjecture.DropRouteFinalShare.callback_of_drops
#print axioms CollatzConjecture.DropRouteFinalShare.final_share
