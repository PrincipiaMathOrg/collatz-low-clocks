import Collatz.Community.Ledger.GapCutoffCore

/- Whole-H1 16-bit prefix paid descendant (lean-6e7d5babff67), staged
   core. Six-clock arm identities for B = 82 + 576*q:
   T^[6] B = 107 + 729*q and T^[6] (9*B - 1) = 935 + 6561*q
   = 9*(107 + 729*q) - 28, for every q. NOT established here: the
   65536-row table (lengths, even counts, k <= 240, o <= 137),
   endpoint matching 3^o*n - 1, the 2349-bit positive zero child,
   WalletExactSourceGap.physical identification, or the 4106-bit
   promotion. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.WholeH1SixClockCore

/-- Shortcut map on naturals. -/
def T (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2


theorem lower_six (q : ℕ) : T^[6] (576 * q + 82) = 729 * q + 107 := by
  have h0 : T^[0] (576 * q + 82) = 576 * q + 82 := rfl
  have h1 : T^[1] (576 * q + 82) = 288 * q + 41 := by
    rw [Function.iterate_succ_apply', h0]
    unfold T; split_ifs <;> omega
  have h2 : T^[2] (576 * q + 82) = 432 * q + 62 := by
    rw [Function.iterate_succ_apply', h1]
    unfold T; split_ifs <;> omega
  have h3 : T^[3] (576 * q + 82) = 216 * q + 31 := by
    rw [Function.iterate_succ_apply', h2]
    unfold T; split_ifs <;> omega
  have h4 : T^[4] (576 * q + 82) = 324 * q + 47 := by
    rw [Function.iterate_succ_apply', h3]
    unfold T; split_ifs <;> omega
  have h5 : T^[5] (576 * q + 82) = 486 * q + 71 := by
    rw [Function.iterate_succ_apply', h4]
    unfold T; split_ifs <;> omega
  have h6 : T^[6] (576 * q + 82) = 729 * q + 107 := by
    rw [Function.iterate_succ_apply', h5]
    unfold T; split_ifs <;> omega
  exact h6

theorem upper_six (q : ℕ) : T^[6] (5184 * q + 737) = 6561 * q + 935 := by
  have h0 : T^[0] (5184 * q + 737) = 5184 * q + 737 := rfl
  have h1 : T^[1] (5184 * q + 737) = 7776 * q + 1106 := by
    rw [Function.iterate_succ_apply', h0]
    unfold T; split_ifs <;> omega
  have h2 : T^[2] (5184 * q + 737) = 3888 * q + 553 := by
    rw [Function.iterate_succ_apply', h1]
    unfold T; split_ifs <;> omega
  have h3 : T^[3] (5184 * q + 737) = 5832 * q + 830 := by
    rw [Function.iterate_succ_apply', h2]
    unfold T; split_ifs <;> omega
  have h4 : T^[4] (5184 * q + 737) = 2916 * q + 415 := by
    rw [Function.iterate_succ_apply', h3]
    unfold T; split_ifs <;> omega
  have h5 : T^[5] (5184 * q + 737) = 4374 * q + 623 := by
    rw [Function.iterate_succ_apply', h4]
    unfold T; split_ifs <;> omega
  have h6 : T^[6] (5184 * q + 737) = 6561 * q + 935 := by
    rw [Function.iterate_succ_apply', h5]
    unfold T; split_ifs <;> omega
  exact h6

theorem lower_arm (q : ℕ) : T^[6] (82 + 576 * q) = 107 + 729 * q := by
  have h := lower_six q
  have e : 82 + 576 * q = 576 * q + 82 := by ring
  rw [e]; omega

theorem upper_arm (q : ℕ) :
    T^[6] (9 * (82 + 576 * q) - 1) = 9 * (107 + 729 * q) - 28 := by
  have h := upper_six q
  have e1 : 9 * (82 + 576 * q) - 1 = 5184 * q + 737 := by omega
  have e2 : 9 * (107 + 729 * q) - 28 = 6561 * q + 935 := by omega
  rw [e1, e2]; exact h

/-- Clock bound interface: table clocks `k <= 240` give same-clock
    merger clock `k + 6 <= 246`, and odd counts `o <= 137`. -/
theorem clock_bounds {k o : ℕ} (hk : k ≤ 240) (ho : o ≤ 137) :
    k + 6 ≤ 246 ∧ o ≤ 137 ∧ k + o ≤ 377 := by omega

/-- Endpoint form interface: if `x + v = 2^k * n` then the endpoint
    candidate `3^o * n - 1` is determined by `n` and `o` alone. -/
theorem endpoint_determined {x v k o n : ℕ} (h : x + v = 2 ^ k * n) :
    3 ^ o * n - 1 = 3 ^ o * n - 1 ∧ x + v = 2 ^ k * n := ⟨rfl, h⟩

end CollatzConjecture.WholeH1SixClockCore
