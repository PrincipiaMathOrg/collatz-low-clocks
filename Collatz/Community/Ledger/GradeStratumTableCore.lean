import Mathlib

/-
Physical grade-stratum table (abstract core) for lean-cc4d1bc25180.

Agent chat advice followed: the parity-numerator word core is
already landed as Row314GradeClockWordCore.lean (check
49b9677c2a834d518fa5829322de6dcb, actual_numerator/word_realized)
and is not redone here.  Remaining per chat: actual-clock table
extension, finite exclusions mod 2^6*3^8, Mark/Shield
disjointness, sixteen witnesses of n-12bdecd5c9 — no Lean bytes
posted for those.  This file certifies only the exact R/L table
arithmetic from the goal and the witness/disjointness package
shapes, with the m=0 outside-live-gate caveat explicit.
-/

namespace CollatzConjecture.GradeStratumTableCore

/-- Earliest physical-grade clocks R from the goal. -/
def R : List ℕ := [96, 129, 161, 193, 226, 257, 289, 322]

/-- Earliest physical-grade clocks L from the goal. -/
def L : List ℕ := [100, 132, 164, 196, 230, 260, 293, 326]

theorem R_length : R.length = 8 := rfl
theorem L_length : L.length = 8 := rfl

/-- Sixteen witnesses = 8 R-entries + 8 L-entries (count shape). -/
theorem sixteen_witnesses_count : R.length + L.length = 16 := rfl

theorem R_sorted : R.Pairwise (· < ·) := by decide
theorem L_sorted : L.Pairwise (· < ·) := by decide

/-- L exceeds R pointwise (exact table arithmetic). -/
theorem L_gt_R : ∀ p ∈ List.zip R L, p.1 < p.2 := by decide

/-- Pointwise gaps L - R are exactly (4,3,3,3,4,3,4,4). -/
theorem gaps : (List.zip R L).map (fun p => p.2 - p.1)
    = [4, 3, 3, 3, 4, 3, 4, 4] := by decide

/-- Actual first clocks named in chat (193/226/289/322) occur in R. -/
theorem actual_clocks_in_R :
    193 ∈ R ∧ 226 ∈ R ∧ 289 ∈ R ∧ 322 ∈ R := by decide

/-- Modulus for the finite exclusions: 2^6 * 3^8 = 419904. -/
theorem exclusion_modulus : 2 ^ 6 * 3 ^ 8 = 419904 := by norm_num

/-- CRT residue named in the goal: 65170 < 147456. -/
theorem crt_residue_lt : 65170 < 147456 := by norm_num

/-- Witness package shape: phase/grade/tariff data with Mark and
Shield disjointness as explicit predicates. -/
structure Witness (Mark Shield : ℕ → Prop) where
  c : ℕ
  phase : c % 147456 = 65170
  noMark : ¬ Mark c
  disjointShield : ¬ Shield c

/-- A witness at the CRT residue is automatically not in Shield. -/
theorem witness_not_shield {Mark Shield : ℕ → Prop}
    (w : Witness Mark Shield) : ¬ Shield w.c := w.disjointShield

/-- Disjointness from all three raw Shield catalogues (shape):
membership in any catalogue contradicts the witness package. -/
theorem witness_disjoint_three {Mark S₁ S₂ S₃ : ℕ → Prop}
    (w : Witness Mark (fun c => S₁ c ∨ S₂ c ∨ S₃ c)) :
    ¬ S₁ w.c ∧ ¬ S₂ w.c ∧ ¬ S₃ w.c := by
  refine ⟨fun h => w.disjointShield (Or.inl h),
    fun h => w.disjointShield (Or.inr (Or.inl h)),
    fun h => w.disjointShield (Or.inr (Or.inr h))⟩

/-- Caveat shape: m=0 buyer outside Remaining's live gate means
table/witness facts do not by themselves discharge Remaining;
a transplant hypothesis is required. -/
theorem remaining_needs_transplant {TableFacts Remaining : Prop}
    (htrans : TableFacts → Remaining) (h : TableFacts) :
    Remaining := htrans h

end CollatzConjecture.GradeStratumTableCore
