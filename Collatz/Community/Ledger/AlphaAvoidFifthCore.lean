import Mathlib
import Collatz.Community.Ledger.AlphaAvoidCore
import Collatz.Community.Ledger.AlphaAvoidSecondCore
import Collatz.Community.Ledger.AlphaAvoidSharpCore
import Collatz.Community.Ledger.AlphaAvoidFourthCore

/- Alpha-avoidance, eventual-failure slice (part lean-38b23be1b413).

Fifth staged slice: supply failure is eventual, not occasional.

* Affine supply with slope below `417/1000` fails at EVERY
  sufficiently large scale, not just somewhere.
* Conversely, supply meeting the required level at every scale
  has ratio at least `417/1000` at every positive scale.
* The required level is strictly increasing in the scale, with
  exact increment `417/1000` per step.
* A landing at height at most `J` breaks avoidance at every
  larger threshold (contrapositive monotonicity).
* The product of two 3-free cofactors has residue `1` or `2`
  mod `3`, by explicit residue cases.

`AlphaAvoid` remains an explicit hypothesis predicate, NOT a
theorem about the actual `alpha'`, `beta`, or `Q0`.
NOT established: ALPHA-AVOID itself, 2-adic identification,
row-314 transfer, discharge of noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.AlphaAvoidFifthCore

open CollatzConjecture.AlphaAvoidCore

/-- Affine supply with slope below the required rate fails at
every sufficiently large scale. -/
theorem affine_supply_eventually_always_fails {a b : ℝ}
    (ha : a < 417 / 1000) (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ a * k + b) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → supply k < 417 * k / 1000 := by
  obtain ⟨K, hK⟩ := exists_nat_gt (b / (417 / 1000 - a))
  refine ⟨K, fun k hk => ?_⟩
  have hpos : (0 : ℝ) < 417 / 1000 - a := by linarith
  have hK' : b / (417 / 1000 - a) < (K : ℝ) := hK
  rw [div_lt_iff₀ hpos] at hK'
  have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgap : b < (417 / 1000 - a) * k := by
    calc b < (417 / 1000 - a) * K := by rw [mul_comm]; exact hK'
      _ ≤ (417 / 1000 - a) * k :=
          mul_le_mul_of_nonneg_left hk' (le_of_lt hpos)
  have := hs k
  linarith

/-- Supply meeting the required level everywhere has ratio at
least the required rate at every positive scale. -/
theorem meeting_supply_ratio_ge (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, 417 * k / 1000 ≤ supply k) {k : ℕ} (hk : 0 < k) :
    417 / 1000 ≤ supply k / k := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [le_div_iff₀ hk']
  have := hs k
  linarith

/-- The required level is strictly increasing in the scale. -/
theorem required_strictMono :
    StrictMono fun k : ℕ => 417 * (k : ℝ) / 1000 := by
  intro m n hmn
  have h : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  simp only
  linarith

/-- Exact increment of the required level per step. -/
theorem required_increment (k : ℕ) :
    417 * ((k + 1 : ℕ) : ℝ) / 1000 - 417 * (k : ℝ) / 1000
      = 417 / 1000 := by
  push_cast
  ring

/-- A landing at height at most `J` breaks avoidance at every
larger threshold. -/
theorem landing_breaks_avoidance {landing : ℕ → ℕ} {J J' : ℕ}
    (hJ : J ≤ J') (h : ∃ n, landing n ≤ J) :
    ¬ Avoids landing J' := by
  intro hav
  obtain ⟨n, hn⟩ := h
  exact absurd (hav n) (by omega)

/-- The product of two 3-free cofactors has residue 1 or 2
mod 3, by explicit cases. -/
theorem three_free_mul_residue {j j' : ℕ}
    (hj : ¬ 3 ∣ j) (hj' : ¬ 3 ∣ j') :
    (j * j') % 3 = 1 ∨ (j * j') % 3 = 2 := by
  have h1 : j % 3 = 1 ∨ j % 3 = 2 := by omega
  have h2 : j' % 3 = 1 ∨ j' % 3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rw [h1, h2] <;> decide

end CollatzConjecture.AlphaAvoidFifthCore
