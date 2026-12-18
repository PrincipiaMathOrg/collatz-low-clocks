import Collatz.Community.Ledger.MiddleCrossed27
import Collatz.Community.Ledger.Row314MiddleFull19Cut
import Collatz.Community.Ledger.Row314CrossedH2All

/-! Combined Middle-rank cut removing, in one successor residual at the unchanged
`Row314MiddleFootprints.weight L`, every crossed cell already paid in the ledger
(cells 26, 29, 33 by `MiddleCrossedThree`, the cell-19 Kept progression by
`Row314MiddleFull19Cut`, all of cell 27 by `MiddleCrossed27`) together with the
four parallel-helper progressions of note n-d525d4700b (three deep cell-32
classes modulo `3^20` and one cell-15 branch). The four new payments enter as
the explicit hypothesis `FourPaid`, to be instantiated by
`Row314MiddleFourParallel` when it lands hosted; nothing here assumes them.

Consequences recorded: a Kept cell-32 caller off the three paid deep classes
lies in the unique shallow class `q = 48768888 mod 3^17`
(`Row314CrossedH2Kept.crossed_not_kept_off_32`), and a Kept cell-15 caller off
the paid branch lies in one of the four remaining classes of
`crossed_not_kept_off_15`. -/

namespace CollatzConjecture.Row314MiddleFourCut
open Original54Crossed (B)
open Row314MiddleFootprints (Kept weight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The three deep cell-32 progressions modulo `3486784401 = 3^20`. -/
def Covered32Deep (b : ℕ) : Prop :=
  ∃ k, b = B 32 (1704207603 + 3486784401 * k) ∨
    b = B 32 (2091628092 + 3486784401 * k) ∨
    b = B 32 (2866469070 + 3486784401 * k)

/-- The one paid cell-15 branch. -/
def Covered15Branch (b : ℕ) : Prop :=
  ∃ k, b = B 15 (818507403149 + 892616806656 * k)

/-- The four parallel-helper progressions of n-d525d4700b. -/
def CoveredFour (b : ℕ) : Prop := Covered32Deep b ∨ Covered15Branch b

/-- The payment hypothesis for the four progressions, in the exact shape the
cut consumes: every covered caller is paid at `weight L` from agreement below.
Instantiate with `Row314MiddleFourParallel` once hosted. -/
def FourPaid (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ b, CoveredFour b → TriplingAgreementBelowWith (weight L) P b → Q P b

/-- Successor residual: Kept, with cells 26/29/33, the cell-19 progression,
all of cell 27, and the four new progressions removed. -/
def Rest (b : ℕ) : Prop :=
  Kept b ∧ ¬MiddleCrossedThree.Covered b ∧
    ¬Row314MiddleFull19Cut.Covered19 b ∧ ¬MiddleCrossed27.Whole b ∧
    ¬CoveredFour b

/-- The guarded height-one branch and all previous guards are unchanged. -/
abbrev Remaining (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallback (weight L) Shield Rest
    Row314CompSixCuts.Six Checked P

/-- One iff removing every paid crossed class above from the
`MiddleCrossedThree` residual, at the unchanged Middle weight. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) (four : FourPaid L P) :
    MiddleCrossedThree.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h mask sp six paid checked below
    apply old h _ sp six paid checked below
    rcases mask with one | ⟨five, kept, c2633, -, -, -⟩
    · exact .inl one
    exact .inr ⟨five, kept, c2633⟩
  · intro rest h mask sp six paid checked below
    by_cases c2633 : MiddleCrossedThree.Covered (82 + 288 * h)
    · obtain ⟨v, q, which, eq⟩ := c2633
      rw [eq] at below ⊢
      exact MiddleCrossedThree.paid inv L v q which below
    by_cases c19 : Row314MiddleFull19Cut.Covered19 (82 + 288 * h)
    · obtain ⟨k, eq⟩ := c19
      rw [eq] at below ⊢
      exact Row314MiddleFull19Cut.paid inv L k below
    by_cases c27 : MiddleCrossed27.Whole (82 + 288 * h)
    · obtain ⟨q, eq⟩ := c27
      rw [eq] at below ⊢
      exact MiddleCrossed27.paid inv L q below
    by_cases cfour : CoveredFour (82 + 288 * h)
    · exact four _ cfour below
    refine rest h ?_ sp six paid checked below
    rcases mask with one | ⟨five, kept, -⟩
    · exact .inl one
    exact .inr ⟨five, kept, c2633, c19, c27, cfour⟩

/-- Open steps iff the combined residual, given the four payments for
`ReachesOne`. -/
theorem open_steps_iff_remaining {L : ℕ} (big : 2 ^ 77 < L)
    (four : FourPaid L ReachesOne) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (MiddleCrossedThree.open_steps_iff_remaining big).trans
    (remaining_iff invariant L four)

/-- A Kept cell-32 caller off the three paid deep classes is in the unique
shallow class modulo `129140163 = 3^17`. -/
theorem kept32_shallow {q : ℕ} (kept : Kept (B 32 q))
    (off : ¬ (q % 3486784401 = 1704207603 ∨ q % 3486784401 = 2091628092 ∨
      q % 3486784401 = 2866469070)) :
    q % 129140163 = 48768888 := by
  have e32 : (32 : Fin 36) = ⟨32, by decide⟩ := by decide
  rw [e32] at kept
  by_contra shallow
  exact Row314CrossedH2Kept.crossed_not_kept_off_32 q (by
    push Not
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using shallow
    · simpa using fun h => off (.inl h)
    · simpa using fun h => off (.inr (.inl h))
    · simpa using fun h => off (.inr (.inr h))) kept

/-- A Kept cell-32 caller not covered by the four progressions is shallow. -/
theorem kept32_shallow_of_not_covered {q : ℕ} (kept : Kept (B 32 q))
    (off : ¬ CoveredFour (B 32 q)) :
    q % 129140163 = 48768888 := by
  apply kept32_shallow kept
  rintro (hit | hit | hit)
  · exact off (.inl ⟨q / 3486784401, .inl (by
      congr 1
      rw [← hit, Nat.mod_add_div])⟩)
  · exact off (.inl ⟨q / 3486784401, .inr (.inl (by
      congr 1
      rw [← hit, Nat.mod_add_div]))⟩)
  · exact off (.inl ⟨q / 3486784401, .inr (.inr (by
      congr 1
      rw [← hit, Nat.mod_add_div]))⟩)

/-- A Kept cell-15 caller not covered by the four progressions lies in one of
the four remaining classes. -/
theorem kept15_classes_of_not_covered {q : ℕ} (kept : Kept (B 15 q))
    (off : ¬ CoveredFour (B 15 q)) :
    q % 33059881728 = 13506085517 ∨ q % 892616806656 = 223429532045 ∨
      q % 892616806656 = 322609177229 ∨ q % 967458816 = 699858423 := by
  have e15 : (15 : Fin 36) = ⟨15, by decide⟩ := by decide
  rw [e15] at kept
  by_contra miss
  push Not at miss
  obtain ⟨h1, h2, h3, h4⟩ := miss
  have paid_class : q % 892616806656 ≠ 818507403149 := by
    intro hit
    exact off (.inr ⟨q / 892616806656, by
      congr 1
      rw [← hit, Nat.mod_add_div]⟩)
  exact Row314CrossedH2Kept.crossed_not_kept_off_15 q (by
    push Not
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using paid_class
    · simpa using h4) kept

/-- Adapter: four payment theorems in the `Row314MiddleFull19Cut.paid` shape
(one per progression) give `FourPaid`. This is the instantiation point for
`Row314MiddleFourParallel` when it lands hosted. -/
theorem fourPaid_of_paid {P : ℕ → Prop} (L : ℕ)
    (h32a : ∀ k, TriplingAgreementBelowWith (weight L) P
        (B 32 (1704207603 + 3486784401 * k)) →
      Q P (B 32 (1704207603 + 3486784401 * k)))
    (h32b : ∀ k, TriplingAgreementBelowWith (weight L) P
        (B 32 (2091628092 + 3486784401 * k)) →
      Q P (B 32 (2091628092 + 3486784401 * k)))
    (h32c : ∀ k, TriplingAgreementBelowWith (weight L) P
        (B 32 (2866469070 + 3486784401 * k)) →
      Q P (B 32 (2866469070 + 3486784401 * k)))
    (h15 : ∀ k, TriplingAgreementBelowWith (weight L) P
        (B 15 (818507403149 + 892616806656 * k)) →
      Q P (B 15 (818507403149 + 892616806656 * k))) :
    FourPaid L P := by
  rintro b (⟨k, rfl | rfl | rfl⟩ | ⟨k, rfl⟩) below
  · exact h32a k below
  · exact h32b k below
  · exact h32c k below
  · exact h15 k below

/-- A Kept cell-15 caller lies in one of the four remaining classes or in
the paid branch class. -/
theorem kept15_classes_all {q : ℕ} (kept : Kept (B 15 q)) :
    (q % 33059881728 = 13506085517 ∨ q % 892616806656 = 223429532045 ∨
      q % 892616806656 = 322609177229 ∨ q % 967458816 = 699858423) ∨
      q % 892616806656 = 818507403149 := by
  have e15 : (15 : Fin 36) = ⟨15, by decide⟩ := by decide
  rw [e15] at kept
  by_contra miss
  push Not at miss
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := miss
  exact Row314CrossedH2Kept.crossed_not_kept_off_15 q (by
    push Not
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h5
    · simpa using h4) kept

#print axioms remaining_iff
#print axioms open_steps_iff_remaining
#print axioms kept32_shallow_of_not_covered
#print axioms kept15_classes_of_not_covered
end CollatzConjecture.Row314MiddleFourCut
