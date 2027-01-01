import Collatz.Community.Ledger.CoarseDonorCellsCore

/- Gate-free cell k = 1239 mod 2048 (lean-1ca520c0408b),
   staged core, stated for every t with k = 1239 + 2048 * t
   (unbounded family, per the critic note). Cell
   parametrization, endpoint divisibility and closed form, and
   a Q-transfer interface. NOT established here: word pair
   legality on the cell, the T-invariant predicate
   identification, Q(P, B(k)) itself, or the residual S
   intersection. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.GateFreeCellCore

/-- The cell parameter. -/
def k (t : ℕ) : ℕ := 1239 + 2048 * t

theorem k_mod (t : ℕ) : k t % 2048 = 1239 := by
  unfold k; omega

theorem k_succ (t : ℕ) : k (t + 1) = k t + 2048 := by
  unfold k; ring

theorem k_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : k t₁ ≤ k t₂ := by
  unfold k; omega

/-- Endpoint numerator is divisible by 512 on the whole cell. -/
theorem endpoint_dvd (t : ℕ) : 512 ∣ 19683 * k t + 2395 := by
  use 47636 + 78732 * t
  unfold k; ring

/-- Endpoint closed form: (19683 * k + 2395) / 512
    = 47636 + 78732 * t. -/
theorem endpoint_form (t : ℕ) :
    (19683 * k t + 2395) / 512 = 47636 + 78732 * t := by
  unfold k; omega

/-- Endpoint step: consecutive cell members have endpoints
    78732 apart. -/
theorem endpoint_succ (t : ℕ) :
    (19683 * k (t + 1) + 2395) / 512 =
      (19683 * k t + 2395) / 512 + 78732 := by
  rw [endpoint_form, endpoint_form]; ring

/-- Q-transfer interface: if the two word arms from B(k) reach
    the common endpoint (caller hypotheses) and Q holds at the
    endpoint, then Q holds for B(k). Word legality and the
    T-invariant identification are not proved here. -/
theorem q_transfer {B Q : ℕ → Prop} {t : ℕ}
    (harm : ∀ x, B x → Q ((19683 * k t + 2395) / 512) → Q x)
    (hB : B (k t))
    (hend : Q (47636 + 78732 * t)) : Q (k t) := by
  apply harm (k t) hB
  rw [endpoint_form]
  exact hend

end CollatzConjecture.GateFreeCellCore
