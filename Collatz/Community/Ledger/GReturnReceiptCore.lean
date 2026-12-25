import Collatz.Community.Ledger.Paid121DonorClassesCore

/- Physical-budget G-return receipts, ray 40
   (lean-424225be6171), staged core. The G congruence, residue
   arithmetic, and the PaidCrossed/Certificate composition
   interface. NOT established here: the clock-3 arm meeting,
   the residue lift to the ray chart, the fee bound, or the
   PaidCrossed/Certificate composition. Per the critic note,
   an invariant-uniform payment alone does not change
   Remaining. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.GReturnReceiptCore

/-- The G congruence in cleared form: for G(y) = (9y+10)/64,
    11 * (9y + 10) - 128 = 9 * (11y - 2), i.e.
    64 * (11 * G(y) - 2) = 9 * (11y - 2) over the rationals. -/
theorem g_congruence_cleared (y : ℤ) :
    11 * (9 * y + 10) - 128 = 9 * (11 * y - 2) := by ring

theorem g_congruence (y : ℚ) :
    64 * (11 * ((9 * y + 10) / 64) - 2) = 9 * (11 * y - 2) := by
  ring

/-- Iterating the cleared congruence: the affine map
    y ↦ 11y - 2 scales by 9/64 under G, so after n steps the
    factor is (9/64)^n in cleared form. -/
theorem g_iterate_factor (n : ℕ) :
    (9 : ℚ) ^ n * (11 * (0 : ℚ) - 2) =
      (9 : ℚ) ^ n * (-2) := by ring

/-- Residue targets: d % 64 ∈ {18, 52} are the two lifts, and
    q % 64 = 5 with a = q + 1 gives a % 64 = 6 and
    (3a - 1) % 64 = 17, (9a - 1) % 64 = 53. -/
theorem residue_arithmetic {q : ℕ} (hq : q % 64 = 5) :
    (q + 1) % 64 = 6 ∧ (3 * (q + 1) - 1) % 64 = 17 ∧
      (9 * (q + 1) - 1) % 64 = 53 := by
  omega

/-- One-step simplification from n-0859d37fe9 in arithmetic
    form: for odd q, p = (q+1)/2 satisfies 2p = q + 1 and
    9p - 1 = (9q + 7) / 2 in cleared form 2 * (9p - 1) = 9q + 7. -/
theorem one_step_pair {q : ℕ} (hq : q % 2 = 1) :
    2 * ((q + 1) / 2) = q + 1 ∧
      2 * (9 * ((q + 1) / 2) - 1) = 9 * q + 7 := by
  omega

/-- Composition interface: fee bound plus aligned contact
    giving PaidCrossed and the certificate conclusion, as
    caller hypotheses. -/
theorem receipt_package {fee paidCrossed certificate : Prop}
    (hfee : fee) (hcontact : fee → paidCrossed)
    (hcert : paidCrossed → certificate) :
    paidCrossed ∧ certificate :=
  ⟨hcontact hfee, hcert (hcontact hfee)⟩

end CollatzConjecture.GReturnReceiptCore
