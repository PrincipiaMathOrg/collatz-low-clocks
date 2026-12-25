import Collatz.Community.Ledger.PairedClockOddCore

/- Optimal paired clocks, quantitative horizon
   arithmetic slice (lean-123fedb21fbc).
   Distinct from PairedClockValuation (v2(x)=5,
   K=3 classes) and PairedClockOddCore (odd-M
   e/P classes): the stated horizon floors
   `M ≥ 2048 + 48 K`, the paying clock
   `M + 7 K + 46`, the refinement clock
   `M + 13 K + 61`, and the `W = 0` / `W = -16`
   congruence classes.  Sharp horizon, merger
   exclusion, cofinality, and the signed-offset
   lemma remain explicit unproved inputs;
   remainder released. -/

namespace PairedClockHorizonCore

/-- Horizon floor: `K ≥ 2` and `M ≥ 2048 + 48 K`
    give `M ≥ 2144`; the `K ≥ 12` no-return
    regime gives `M ≥ 2624`. -/
theorem horizon_floor {M K : Nat}
    (hK : 2 ≤ K) (hM : 2048 + 48 * K ≤ M) :
    2144 ≤ M := by omega

theorem horizon_floor_k12 {M K : Nat}
    (hK : 12 ≤ K) (hM : 2048 + 48 * K ≤ M) :
    2624 ≤ M := by omega

/-- Paying vs refinement clocks: for every
    `K ≥ 1`, `M + 7 K + 46 < M + 13 K + 61`,
    with gap `6 K + 15`; at `K = 12` the clocks
    are `M + 130` and `M + 217`. -/
theorem paying_lt_refinement {M K : Nat}
    (hK : 1 ≤ K) :
    M + 7 * K + 46 < M + 13 * K + 61 ∧
    (M + 13 * K + 61) - (M + 7 * K + 46) =
      6 * K + 15 := by
  omega

theorem clocks_k12 (M : Nat) :
    M + 7 * 12 + 46 = M + 130 ∧
    M + 13 * 12 + 61 = M + 217 := by
  omega

/-- The two `W` classes at depth 4: `16 ∣ H`
    (`W = 0` class) and `16 ∣ H + 16`
    (`W = -16` class) both give `H % 16 = 0`;
    the classes differ by exactly 16, so they
    first separate modulo `32`. -/
theorem w_classes {H : Int}
    (h : 16 ∣ H ∨ 16 ∣ H + 16) :
    H % 16 = 0 ∧ (H + 16) % 32 = (H % 32 + 16) % 32 := by
  rcases h with ⟨q, hq⟩ | ⟨q, hq⟩ <;> omega

/-- Assembly with horizon/merger/cofinality/
    signed-offset inputs explicit. -/
theorem package
    (horizon merger cofinal offset : Prop)
    (hh : horizon) (hm : merger) (hc : cofinal)
    (ho : offset) {M K : Nat} (hK : 1 ≤ K) :
    horizon ∧ merger ∧ cofinal ∧ offset ∧
      M + 7 * K + 46 < M + 13 * K + 61 :=
  ⟨hh, hm, hc, ho,
    (paying_lt_refinement hK).1⟩

end PairedClockHorizonCore
