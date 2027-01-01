import Mathlib

/-!
# Exact first original payment clock: abstract core

Part `lean-a19d5087c335`.  Abstract first-clock core: if no branch
pays at any clock `≤ K + 225 + 7681` and some branch pays at
`K + 225 + 7682`, then `K + 225 + 7682` is the exact first payment
clock (least such, via `Nat.find`); the two clocks differ by one;
`7682 = 2 * 3841`, tariff index `688` and `128`-bit fee satisfy
`688 = 5 * 128 + 48`.

Explicit remaining, not proved here: zero-sleeve nonpayment,
WalletGrade3816 positive receipt, tariff cap at index 688,
128-bit fee, both original contacts, and 7682-bit phase
instantiation, toward `noDivergentOrbit` / `noNontrivialCycle`.
Collatz is not proved.
-/

namespace FirstPaymentClockCore

/-- Clock arithmetic: first payment clock is one past the
nonpayment horizon. -/
theorem clock_succ (K : ℕ) :
    K + 225 + 7682 = (K + 225 + 7681) + 1 := by ring

/-- Phase factorization and tariff index arithmetic. -/
theorem phase_tariff_arith :
    7682 = 2 * 3841 ∧ 688 = 5 * 128 + 48 ∧ 225 + 7682 = 7907 := by
  norm_num

/-- Exact first payment: nonpayment through the horizon plus a
payment at the next clock makes that clock the least payment
clock. -/
theorem exact_first_payment {K : ℕ} {paid : ℕ → Prop}
    (hnon : ∀ t ≤ K + 225 + 7681, ¬ paid t)
    (hpay : paid (K + 225 + 7682)) :
    IsLeast {t | paid t} (K + 225 + 7682) := by
  constructor
  · exact hpay
  · intro t ht
    by_contra hlt
    push_neg at hlt
    exact hnon t (by omega) ht

/-- Uniqueness of the exact first payment clock. -/
theorem first_payment_unique {paid : ℕ → Prop} {a b : ℕ}
    (ha : IsLeast {t | paid t} a) (hb : IsLeast {t | paid t} b) :
    a = b :=
  le_antisymm (ha.2 hb.1) (hb.2 ha.1)

/-- All-branch nonpayment one clock earlier, packaged: if every
branch fails through the horizon, no branch pays at the horizon
clock itself. -/
theorem nonpayment_at_horizon {K : ℕ} {paid : ℕ → ℕ → Prop}
    (hnon : ∀ branch t, t ≤ K + 225 + 7681 → ¬ paid branch t)
    (branch : ℕ) :
    ¬ paid branch (K + 225 + 7681) :=
  hnon branch _ le_rfl

/-- Cofinality arithmetic: first payment clocks `K + 7907` are
unbounded as `K` grows. -/
theorem first_clock_unbounded (bound : ℕ) :
    ∃ K, bound < K + 225 + 7682 := by
  exact ⟨bound, by omega⟩

end FirstPaymentClockCore
