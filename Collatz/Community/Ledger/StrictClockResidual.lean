import Collatz.Community.Ledger.BandCeiling
import Collatz.Community.Ledger.ResidualBandExcursionMember

/-! # Strict original-rank clock residual after a genuine quadratic excursion (part lean-924a14046f3f)

The clock-only residual of this part landed first in `BandCeiling` (part m-f3191c395625, check
2feba8a1): `ClockPays H B x := ∃ j ≤ H, 0 < T^j x ∧ 196609·T^j x ≤ B`, `ClockPair`, `ClockResidualH`,
`ClockResidual` (horizon `B^2`), `outside_clock_step`, `collatz_iff_clock_residual_H`,
`noDivergentOrbit_iff_clock` and `clock_strict`. This module reuses those definitions (it makes no
copies) and adds:

* `clockSearch` / `clockTest`: the clock test as a recursion along the orbit, with
  `clockTest_iff : clockTest B x = true ↔ ClockPays (B^2) B x` and the decidable residual form
  `clockResidual_iff_test`.
* `target_*`: the part's statements in their exact form. Step off `ClockResidual` at the unchanged
  rank `V` with the literal `Below` at `B`, and the global equivalence.
* `constant_iff_band_except`: the earliest-separator argument of `OriginalSparseComponentSeparation`
  for ANY shortcut-invariant label, with any Step-closed family removed from `ResidualBand`. This
  generalizes `OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except` (boundedness only).
* Both open steps on the clock residual, for every horizon `H`, with no hypothesis on `H`:
  `noDivergentOrbit_iff_clockResidualH` (boundedness label) and `noNontrivialCycle_iff_clockResidualH`
  (bounded-outside-one label). `BandCeiling` has only the divergence half.
* Strictness from `ResidualBandExcursionMember.big_member` at `B₀ = 929127497050`: B₀ lies in
  `ResidualBand`, its upper arm makes the landed quadratic excursion (above `B₀^2` at clock 155
  before any wallet value), and both arms pay at clocks 173 and 433 (kernel receipts
  `T^173 B₀ = 4443950`, `T^433 (9B₀-1) = 4244788`; fees 873720565550 and 834563523892, both
  `≤ B₀`). Hence `B₀ ∉ ClockResidualH H` for every `H` with `433 ≤ H B₀`, in particular for every
  horizon `H B ≥ B^2`.

The test caps the elapsed clock (`j ≤ H B`), not the height of the orbit. That is why it accepts B₀,
whose upper arm the height-capped `forwardBand` test rejects (`excursion_then_pays`). The clocks 173
and 433 are accepted receipts, not claimed minimal. No change of `V`, no assumed boundedness, no
census. -/

namespace CollatzConjecture.StrictClockResidual

open Function
open TriplingOneFamilySparseRequests (Q)
open OriginalSparseFirstFailure (Sparse upper)
open OriginalSparseComponentSeparation (below_of_earlier_labels first_separation BoundedOutsideOne)
open TriplingForwardBandResidual (ResidualBand)
open OneFamilyResidual (StepOn)
open BandCeiling (ClockPays ClockPair ClockResidualH ClockResidual)

/-! ## The clock test as a recursion -/

/-- Walk at most `t` further shortcut steps from `x`; succeed at the first wallet value
`0 < y ∧ 196609·y ≤ B`. No height cap. -/
def clockSearch (B : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0 < x ∧ 196609 * x ≤ B)
  | t+1, x => decide (0 < x ∧ 196609 * x ≤ B) || clockSearch B t (shortcutStep x)

theorem clockSearch_iff (B t x : ℕ) : clockSearch B t x = true ↔ ClockPays t B x := by
  induction t generalizing x with
  | zero =>
    simp only [clockSearch, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨0, le_rfl, h⟩
    · rintro ⟨j, hj, h⟩
      obtain rfl : j = 0 := by omega
      exact h
  | succ t ih =>
    rw [clockSearch, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨0, Nat.zero_le _, h⟩
      · refine ⟨j+1, by omega, ?_⟩
        rw [iterate_succ_apply]
        exact h
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inl h
      | succ j =>
        rw [iterate_succ_apply] at h
        exact Or.inr ⟨j, by omega, h⟩

/-- The part's two-argument test: pay within the quadratic clock horizon `B^2`. -/
def clockTest (B x : ℕ) : Bool := clockSearch B (B^2) x

theorem clockTest_iff (B x : ℕ) : clockTest B x = true ↔ ClockPays (B^2) B x :=
  clockSearch_iff B (B^2) x

/-- `ClockResidual B` is literally `ResidualBand B ∧ ¬(ClockPays B B ∧ ClockPays B (9B-1))` at the
horizon `B^2`. -/
theorem clockResidual_def (B : ℕ) :
    ClockResidual B ↔
      ResidualBand B ∧ ¬(ClockPays (B^2) B B ∧ ClockPays (B^2) B (9*B-1)) :=
  Iff.rfl

/-- The same residual through the recursion. -/
theorem clockResidual_iff_test (B : ℕ) :
    ClockResidual B ↔
      ResidualBand B ∧ ¬(clockTest B B = true ∧ clockTest B (9*B-1) = true) := by
  constructor
  · rintro ⟨band, miss⟩
    exact ⟨band, fun ⟨a, b⟩ => miss ⟨(clockTest_iff _ _).mp a, (clockTest_iff _ _).mp b⟩⟩
  · rintro ⟨band, miss⟩
    exact ⟨band, fun ⟨a, b⟩ => miss ⟨(clockTest_iff _ _).mpr a, (clockTest_iff _ _).mpr b⟩⟩

/-! ## The part's statements in exact form (from `BandCeiling`) -/

/-- Step off the clock residual, at the unchanged rank `V` and with the literal original `Below`
at `B`. -/
theorem target_step_off (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (B : ℕ)
    (pB : 0 < B) (sB : TriplingMersenneSupport.S B) (off : ¬ ClockResidual B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) : Q P B :=
  BandCeiling.outside_clock_step (fun B => B^2) P hp B pB sB off below

theorem target_stepOn_off : StepOn (fun B => ¬ ClockResidual B) :=
  BandCeiling.outside_clock_step (fun B => B^2)

theorem target_collatz_iff :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn ClockResidual :=
  BandCeiling.collatz_iff_clock_residual

/-! ## The earliest-separator argument for any label, with a closed family removed -/

/-- For any shortcut-invariant label and any family `F` with Step, the label is constant on
positive integers exactly when it agrees on both sparse arms over `ResidualBand \ F`. The least
separating sparse parent lies in `ResidualBand`, carries the literal `Below` built from the earlier
comparisons of this one label, and cannot lie in `F`. -/
theorem constant_iff_band_except {F : ℕ → Prop} (closed : StepOn F) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0 < n → (P n ↔ P 1)) ↔
      ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ F B → Q P B := by
  constructor
  · intro all B pB _ _ _
    exact (all B pB).trans (all (upper B) (by dsimp only [upper]; omega)).symm
  · intro remaining n pn
    by_contra wrong
    obtain ⟨B, pB, sB, band, _, fail, prior⟩ := first_separation hp pn wrong
    apply fail
    by_cases mem : F B
    · exact closed P hp B pB sB mem (below_of_earlier_labels hp sB prior)
    · exact remaining B pB sB band mem

/-- The same on the clock residual, for every horizon. -/
theorem constant_iff_clock_labels (H : ℕ → ℕ) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0 < n → (P n ↔ P 1)) ↔
      ∀ B, 0 < B → Sparse B → ClockResidualH H B → Q P B :=
  (constant_iff_band_except (BandCeiling.clockPair_step H) hp).trans
    ⟨fun h B pB sB mem => h B pB sB mem.1 mem.2,
     fun h B pB sB band miss => h B pB sB ⟨band, miss⟩⟩

private theorem bounded_step (a : ℕ) : HasBoundedOrbit a ↔ HasBoundedOrbit (shortcutStep a) :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 1) (u := 0)
    (n := a) (r := shortcutStep a) (by simp)

private theorem outside_step (n : ℕ) :
    BoundedOutsideOne n ↔ BoundedOutsideOne (shortcutStep n) :=
  and_congr (bounded_step n) (not_congr (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant n))

/-! ## Both open steps on the clock residual -/

/-- Divergence half on the clock residual, any horizon. -/
theorem noDivergentOrbit_iff_clockResidualH (H : ℕ → ℕ) :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → Sparse B → ClockResidualH H B → Q HasBoundedOrbit B :=
  (OriginalSparseComponentSeparation.noDivergentOrbit_iff_band_labels.trans
    (OriginalSparseComponentSeparation.constant_iff_band_labels bounded_step).symm).trans
    (constant_iff_clock_labels H bounded_step)

/-- Cycle half on the clock residual, any horizon. No global boundedness hypothesis. -/
theorem noNontrivialCycle_iff_clockResidualH (H : ℕ → ℕ) :
    NoNontrivialCycle ↔
      ∀ B, 0 < B → Sparse B → ClockResidualH H B → Q BoundedOutsideOne B :=
  (OriginalSparseComponentSeparation.noNontrivialCycle_iff_band_labels.trans
    (OriginalSparseComponentSeparation.constant_iff_band_labels outside_step).symm).trans
    (constant_iff_clock_labels H outside_step)

/-- Divergence half on the requested residual (horizon `B^2`). -/
theorem noDivergentOrbit_iff_clockResidual :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → Sparse B → ClockResidual B → Q HasBoundedOrbit B :=
  noDivergentOrbit_iff_clockResidualH (fun B => B^2)

/-- Cycle half on the requested residual (horizon `B^2`). -/
theorem noNontrivialCycle_iff_clockResidual :
    NoNontrivialCycle ↔
      ∀ B, 0 < B → Sparse B → ClockResidual B → Q BoundedOutsideOne B :=
  noNontrivialCycle_iff_clockResidualH (fun B => B^2)

/-- Any horizon at least `B^2` gives a residual inside `ClockResidual`. -/
theorem clockResidualH_sub (H : ℕ → ℕ) (hH : ∀ B, B^2 ≤ H B) {B : ℕ}
    (h : ClockResidualH H B) : ClockResidual B :=
  BandCeiling.clockResidualH_anti hH h

/-! ## Removing further Step-closed families on top of the clock residual -/

/-- Step-closed families combine. -/
theorem stepOn_or {F G : ℕ → Prop} (hF : StepOn F) (hG : StepOn G) :
    StepOn (fun B => F B ∨ G B) := by
  intro P hp B pB sB mem below
  rcases mem with h | h
  · exact hF P hp B pB sB h below
  · exact hG P hp B pB sB h below

/-- Any further family `G` with Step can be removed from the clock residual, for any label. -/
theorem constant_iff_clock_except (H : ℕ → ℕ) {G : ℕ → Prop} (closed : StepOn G)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0 < n → (P n ↔ P 1)) ↔
      ∀ B, 0 < B → Sparse B → ClockResidualH H B → ¬ G B → Q P B :=
  (constant_iff_band_except (stepOn_or (BandCeiling.clockPair_step H) closed) hp).trans
    ⟨fun h B pB sB mem g => h B pB sB mem.1 (fun o => o.elim mem.2 g),
     fun h B pB sB band miss =>
       h B pB sB ⟨band, fun c => miss (Or.inl c)⟩ (fun g => miss (Or.inr g))⟩

theorem noDivergentOrbit_iff_clock_except (H : ℕ → ℕ) {G : ℕ → Prop} (closed : StepOn G) :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → Sparse B → ClockResidualH H B → ¬ G B → Q HasBoundedOrbit B :=
  (OriginalSparseComponentSeparation.noDivergentOrbit_iff_band_labels.trans
    (OriginalSparseComponentSeparation.constant_iff_band_labels bounded_step).symm).trans
    (constant_iff_clock_except H closed bounded_step)

theorem noNontrivialCycle_iff_clock_except (H : ℕ → ℕ) {G : ℕ → Prop} (closed : StepOn G) :
    NoNontrivialCycle ↔
      ∀ B, 0 < B → Sparse B → ClockResidualH H B → ¬ G B → Q BoundedOutsideOne B :=
  (OriginalSparseComponentSeparation.noNontrivialCycle_iff_band_labels.trans
    (OriginalSparseComponentSeparation.constant_iff_band_labels outside_step).symm).trans
    (constant_iff_clock_except H closed outside_step)

/-- The conjecture itself, with the clock residual and any further Step-closed family removed. -/
theorem collatz_iff_clock_except (H : ℕ → ℕ) {G : ℕ → Prop} (closed : StepOn G) :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn (fun B => ClockResidualH H B ∧ ¬ G B) := by
  rw [OriginalSparsePaidUpper.collatz_iff_band_except (stepOn_or (BandCeiling.clockPair_step H) closed)]
  constructor
  · intro h P hp B pB sB mem below
    exact h P hp B pB sB ⟨mem.1.1, fun o => o.elim mem.1.2 mem.2⟩ below
  · intro h P hp B pB sB mem below
    exact h P hp B pB sB
      ⟨⟨mem.1, fun c => mem.2 (Or.inl c)⟩, fun g => mem.2 (Or.inr g)⟩ below

/-! ## Strictness at the landed excursion member -/

open ResidualBandExcursionMember (bigParent big_member)

theorem bigParent_eq : bigParent = 929127497050 := by decide +kernel

/-- Lower receipt: `T^173 B₀ = 4443950` (kernel, landed in `BandCeiling`). -/
theorem lower_receipt : shortcutStep^[173] bigParent = 4443950 :=
  BandCeiling.big_lower_receipt

/-- Upper receipt: `T^433 (9B₀-1) = 4244788` (kernel, landed in `BandCeiling`). -/
theorem upper_receipt : shortcutStep^[433] (9*bigParent-1) = 4244788 :=
  BandCeiling.big_upper_receipt

/-- Both receipts fit the unchanged wallet: fees 873720565550 and 834563523892, both `≤ B₀`. -/
theorem receipts_paid :
    196609 * 4443950 = 873720565550 ∧ 873720565550 ≤ bigParent ∧
      196609 * 4244788 = 834563523892 ∧ 834563523892 ≤ bigParent := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The recursion is a working decision procedure: the kernel runs it on the lower arm of B₀
(173 steps) ... -/
theorem clockSearch_big_lower : clockSearch bigParent 173 bigParent = true := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- ... and on the upper arm (433 steps). -/
theorem clockSearch_big_upper : clockSearch bigParent 433 (9*bigParent-1) = true := by
  decide +kernel

/-- Both arms of B₀ pay within any horizon of at least 433 steps. -/
theorem big_clockPair (H : ℕ → ℕ) (h : 433 ≤ H bigParent) : ClockPair H bigParent :=
  ⟨⟨173, by omega, by rw [lower_receipt]; decide, by rw [lower_receipt]; decide⟩,
   ⟨433, h, by rw [upper_receipt]; decide, by rw [upper_receipt]; decide⟩⟩

/-- B₀ is a nondegenerate sparse member of `ResidualBand` whose upper arm makes the quadratic
excursion, and it is outside the clock residual for every horizon of at least 433 steps at B₀. -/
theorem strict_member (H : ℕ → ℕ) (h : 433 ≤ H bigParent) :
    196609 ≤ bigParent ∧ TriplingMersenneSupport.S bigParent ∧ ResidualBand bigParent ∧
      BandCycleDichotomy.Excursion bigParent (9*bigParent-1) ∧
      ¬ ClockResidualH H bigParent := by
  obtain ⟨big, sparse, band, exc⟩ := big_member
  exact ⟨big, sparse, band, exc, fun mem => mem.2 (big_clockPair H h)⟩

/-- Strictness for the requested residual: `ClockResidual ⊊ ResidualBand` on nondegenerate `S`. -/
theorem target_strict :
    ∃ B, 196609 ≤ B ∧ TriplingMersenneSupport.S B ∧ ResidualBand B ∧ ¬ ClockResidual B := by
  obtain ⟨big, sparse, band, _, out⟩ := strict_member (fun B => B^2) (by decide +kernel)
  exact ⟨bigParent, big, sparse, band, out⟩

/-- Strictness for every prescribed horizon `H B ≥ B^2`. -/
theorem strict_every_quadratic_horizon (H : ℕ → ℕ) (hH : ∀ B, B^2 ≤ H B) :
    ∃ B, 196609 ≤ B ∧ TriplingMersenneSupport.S B ∧ ResidualBand B ∧ ¬ ClockResidualH H B := by
  have h0 : 433 ≤ bigParent^2 := by decide +kernel
  have h : 433 ≤ H bigParent := le_trans h0 (hH bigParent)
  obtain ⟨big, sparse, band, _, out⟩ := strict_member H h
  exact ⟨bigParent, big, sparse, band, out⟩

/-- The test caps elapsed clocks, not heights. On B₀'s upper arm the height-capped test
`forwardBand B₀ (B₀^2)` fails because of the landed excursion, while the clock test accepts it. -/
theorem excursion_then_pays :
    BandCycleDichotomy.Excursion bigParent (9*bigParent-1) ∧
      TriplingForwardBandResidual.forwardBand bigParent (bigParent^2) (9*bigParent-1) = false ∧
      clockTest bigParent (9*bigParent-1) = true := by
  have exc := big_member.2.2.2
  refine ⟨exc, ResidualBandExcursionMember.forwardBand_false_of_excursion exc, ?_⟩
  exact (clockTest_iff _ _).mpr (big_clockPair (fun B => B^2) (by decide +kernel)).2

#print axioms clockSearch_iff
#print axioms clockResidual_iff_test
#print axioms target_step_off
#print axioms target_collatz_iff
#print axioms constant_iff_band_except
#print axioms noDivergentOrbit_iff_clockResidualH
#print axioms noNontrivialCycle_iff_clockResidualH
#print axioms noDivergentOrbit_iff_clockResidual
#print axioms noNontrivialCycle_iff_clockResidual
#print axioms constant_iff_clock_except
#print axioms noDivergentOrbit_iff_clock_except
#print axioms noNontrivialCycle_iff_clock_except
#print axioms collatz_iff_clock_except
#print axioms clockSearch_big_lower
#print axioms clockSearch_big_upper
#print axioms target_strict
#print axioms strict_every_quadratic_horizon
#print axioms excursion_then_pays

end CollatzConjecture.StrictClockResidual
