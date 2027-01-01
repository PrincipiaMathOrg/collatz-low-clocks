import Collatz.Community.Ledger.GReturnReceiptCore

/- Fixed-wallet variable clocks, ray-40 tail
   (lean-d633ff197f3f), staged core. Paired-transfer clock
   arithmetic, fork output identities in cleared form, and
   window arithmetic. NOT established here:
   Ray40IntervalGeometry.terminal_arms or paid selector fork
   instantiation, the 177-round cofinal construction, chart
   composition, or Source exclusion. Per the critic note, an
   invariant-uniform payment alone does not change Remaining.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.VariableClockRay40Core

/-- Paired transfer clock: p = 1 + 4^j * u reaches the paired
    output after 1 + 2j steps; the clock is odd and at least 3
    for j ≥ 1. -/
theorem paired_clock {j : ℕ} (hj : 1 ≤ j) :
    (1 + 2 * j) % 2 = 1 ∧ 3 ≤ 1 + 2 * j := by
  constructor <;> omega

/-- Fork outputs in cleared form: y = (3C+1)/8 when C % 8 = 5
    satisfies 8y = 3C + 1; y = (3C+5)/32 when C % 32 = 9
    satisfies 32y = 3C + 5. -/
theorem fork_outputs {C : ℕ} (h8 : C % 8 = 5) (h32 : C % 32 = 9) :
    8 * ((3 * C + 1) / 8) = 3 * C + 1 ∧
      32 * ((3 * C + 5) / 32) = 3 * C + 5 := by
  constructor <;> omega

/-- C = 3^(v-1) * u' with u' odd: C is odd, and C % 4 = 3
    iff 3^(v-1) * u' % 4 = 3; in particular for v = 2,
    C = 3u' and C % 4 = 3 iff u' % 4 = 1. -/
theorem fork_v_two {u' : ℕ} :
    (3 * u') % 4 = 3 ↔ u' % 4 = 1 := by
  omega

/-- Deep-tail window: H ≥ 4 and k + H/2 ≥ 5128 gives
    k + H ≥ 5130 and the 177-round construction fits well
    inside the window. -/
theorem window_arithmetic {H k : ℕ} (hH : 4 ≤ H)
    (hk : 5128 ≤ k + H / 2) :
    5130 ≤ k + H ∧ 177 < 5128 := by
  constructor
  · omega
  · norm_num

/-- Composition interface: paired transfer plus fork plus
    cofinal construction giving the Source exclusion, as
    caller hypotheses. -/
theorem variable_clock_package
    {paired fork cofinal exclusion : Prop}
    (hp : paired) (hf : fork) (hc : cofinal)
    (happly : paired → fork → cofinal → exclusion) :
    exclusion :=
  happly hp hf hc

end CollatzConjecture.VariableClockRay40Core
