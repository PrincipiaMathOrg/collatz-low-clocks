import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingGap113to125
import Collatz.Community.Ledger.LagariasIntegerTail

/- Sibling gap final assembly (lean-f prep, submit only after SiblingGap113to125 lands).
   Finite Hpos/Hneg a<=125 discharged by chunk chain; a>=126 conditional ONLY on
   explicit integer measure hypotheses (LagariasIntegerTail, C=19660800):
   pos: 3^a < C*a^14*E with E=2^t-3^a; neg: 3^a < 2*C*a^14*D with D=3^a-2^t.
   Measure/Lagarias itself NOT proved in Lean; absorption NOT asserted;
   SplitMu Gamma NOT Lean-established; clock-to-Step bridge unproved. -/

namespace Collatz.Community.Ledger.SiblingGapFinal

open SiblingClockParametric

theorem hpos_tail_of_measure {a t : ℕ} (ha : 126 ≤ a)
    (hlt : (3 : ℤ) ^ a < (2 : ℤ) ^ t)
    (hmeas : ∀ E : ℕ, (E : ℤ) = (2 : ℤ) ^ t - (3 : ℤ) ^ a →
      3 ^ a < 19660800 * a ^ 14 * E) :
    5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, (E : ℤ) = (2 : ℤ) ^ t - (3 : ℤ) ^ a :=
    ⟨((2 : ℤ) ^ t - (3 : ℤ) ^ a).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hEpos : 0 < E := by
    by_contra hcon
    push_neg at hcon
    interval_cases E
    simp at hE
    linarith
  have hgap := LagariasIntegerTail.gap_pos ha hEpos (hmeas E hE)
  have hgapZ : (13 : ℤ) * (3 : ℤ) ^ a < (2 : ℤ) ^ a * E := by
    exact_mod_cast hgap
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ a := by positivity
  rw [← hE]
  nlinarith [hgapZ, h3pos]

theorem hneg_tail_of_measure {a t : ℕ} (ha : 126 ≤ a)
    (hlt : (2 : ℤ) ^ t < (3 : ℤ) ^ a)
    (hmeas : ∀ D : ℕ, (D : ℤ) = (3 : ℤ) ^ a - (2 : ℤ) ^ t →
      3 ^ a < 2 * 19660800 * a ^ 14 * D) :
    13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = (3 : ℤ) ^ a - (2 : ℤ) ^ t :=
    ⟨((3 : ℤ) ^ a - (2 : ℤ) ^ t).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hDpos : 0 < D := by
    by_contra hcon
    push_neg at hcon
    interval_cases D
    simp at hD
    linarith
  have hgap := LagariasIntegerTail.gap_neg ha hDpos (hmeas D hD)
  have hgapZ : (13 : ℤ) * (3 : ℤ) ^ a < 2 * (2 : ℤ) ^ a * D := by
    exact_mod_cast hgap
  rw [← hD]
  linarith [hgapZ]

theorem full_range_of_measure {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hmeas_pos : ∀ a t E : ℕ, 126 ≤ a → (E : ℤ) = (2 : ℤ) ^ t - (3 : ℤ) ^ a →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t → 3 ^ a < 19660800 * a ^ 14 * E)
    (hmeas_neg : ∀ a t D : ℕ, 126 ≤ a → (D : ℤ) = (3 : ℤ) ^ a - (2 : ℤ) ^ t →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a → 3 ^ a < 2 * 19660800 * a ^ 14 * D) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  apply SiblingGap113to125.full_range_a126 hP htup
  · intro a t ha _ hlt
    exact hpos_tail_of_measure ha hlt (fun E hE => hmeas_pos a t E ha hE hlt)
  · intro a t ha _ hlt
    exact hneg_tail_of_measure ha hlt (fun D hD => hmeas_neg a t D ha hD hlt)

end Collatz.Community.Ledger.SiblingGapFinal
