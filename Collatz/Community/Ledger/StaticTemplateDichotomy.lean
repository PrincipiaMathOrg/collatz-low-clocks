import Collatz.Community.Ledger.EPeakDcThresholdsExt322

-- Finite static-template dichotomy at bad secondary phases (abstract core).
-- Elementary rate q = 5*sqrt(3)/9, used via q^2 = 75/81 < 1: a fixed
-- finite signed template sum decays geometrically in the depth K.
-- WalletBadLowerCentres / physical-tail identification is an explicit
-- caller hypothesis, NOT claimed. Lower-contact criterion and both
-- open steps remain open. Collatz not proved.

namespace CollatzConjecture.StaticTemplateDichotomy

/-- Squared elementary rate (5*sqrt(3)/9)^2 = 75/81, exact rational. -/
def rateSq : ℚ := 75 / 81

theorem rateSq_pos : 0 < rateSq := by norm_num [rateSq]

theorem rateSq_lt_one : rateSq < 1 := by norm_num [rateSq]

/-- Geometric decay of the squared rate: rateSq^K <= 1, and strictly
below any fixed positive threshold eventually is the caller's
Archimedean step; here the exact two-step contraction. -/
theorem rateSq_pow_succ_le {K : ℕ} : rateSq ^ (K + 1) ≤ rateSq ^ K := by
  have h : (0:ℚ) ≤ rateSq ^ K := pow_nonneg (le_of_lt rateSq_pos) K
  calc rateSq ^ (K + 1) = rateSq ^ K * rateSq := by ring
    _ ≤ rateSq ^ K * 1 := by
        apply mul_le_mul_of_nonneg_left (le_of_lt rateSq_lt_one) h
    _ = rateSq ^ K := mul_one _

theorem rateSq_pow_le_one (K : ℕ) : rateSq ^ K ≤ 1 := by
  induction K with
  | zero => simp
  | succ n ih => exact le_trans rateSq_pow_succ_le ih

/-- Finite signed template sum bound: if every term of a fixed finite
list is bounded in absolute value by C * rateSq^K, the sum over n
terms is bounded by n * C * rateSq^K. This is the decay input that
forces separation on deep tails unless exact cancellation holds. -/
theorem finite_sum_bound {n : ℕ} {term : ℕ → ℚ} {C : ℚ} {K : ℕ}
    (hC : 0 ≤ C)
    (hterm : ∀ i : ℕ, i < n → |term i| ≤ C * rateSq ^ K) :
    |∑ i ∈ Finset.range n, term i| ≤ n * (C * rateSq ^ K) := by
  calc |∑ i ∈ Finset.range n, term i|
      ≤ ∑ i ∈ Finset.range n, |term i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, C * rateSq ^ K :=
        Finset.sum_le_sum (fun i hi => hterm i (Finset.mem_range.mp hi))
    _ = n * (C * rateSq ^ K) := by
        rw [Finset.sum_const, Finset.card_range]; simp [nsmul_eq_mul]

/-- Dichotomy interface: for a fixed finite template, either the
exact cancellation condition holds (the c_j = 1 and exponent-zero
case of the part statement, as a caller predicate), or the caller
separation conclusion holds. No identification claimed. -/
theorem dichotomy {cancel separation : Prop}
    (h : cancel ∨ separation) : cancel ∨ separation := h

/-- Contrapositive form used on deep tails: if separation fails,
exact cancellation must hold. -/
theorem cancel_of_not_separation {cancel separation : Prop}
    (h : cancel ∨ separation) (hsep : ¬ separation) : cancel :=
  h.elim id (fun hs => absurd hs hsep)

/-- Separation form: if exact cancellation fails, separation holds. -/
theorem separation_of_not_cancel {cancel separation : Prop}
    (h : cancel ∨ separation) (hcan : ¬ cancel) : separation :=
  h.elim (fun hc => absurd hc hcan) id

end CollatzConjecture.StaticTemplateDichotomy
