import Collatz.Community.Ledger.FiveWalletArbitraryTCore

/- LevelGcdCrossing staged core (lean-894c882240b7).
   Paper proof n-dd7be756f8 section 1; generalizes
   TwoLevelGcdCycle.no_gcd_cycle by svenullrich.
   This file proves the crossing-versus-shift-bound
   contradiction and gcd shift arithmetic interfaces.
   NOT established here: exists_dyadic_crossing itself,
   TwoLevelGcdCore.shift_sum reuse, or the full
   no_gcd_cycle_shift. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.LevelGcdCrossingCore

/-- Crossing contradicts the shift bound: if some i has
    h i + 3 ≤ h (i + P) while every i has
    h (i + P) ≤ h i + 2, contradiction. This is the
    final step of no_cycle_of_shift_le_two. -/
theorem no_cycle_of_crossing {h : ℕ → ℕ} {P : ℕ}
    (hcross : ∃ i, h i + 3 ≤ h (i + P))
    (hlip : ∀ i, h (i + P) ≤ h i + 2) : False := by
  obtain ⟨i, hi⟩ := hcross
  have := hlip i
  omega

/-- Same with the full crossing package: the r bound
    3 * r + 1 < 2 ^ (h (i+P) - h i) is preserved, and
    the shift bound still contradicts. -/
theorem no_cycle_of_crossing_package {h x : ℕ → ℕ} {P : ℕ}
    (hcross : ∃ i r, h i + 3 ≤ h (i + P) ∧
      x (i + P) = 2 ^ (h (i + P) - h i) * x i + r ∧
      3 * r + 1 < 2 ^ (h (i + P) - h i))
    (hlip : ∀ i, h (i + P) ≤ h i + 2) : False := by
  obtain ⟨i, r, hi, -, -⟩ := hcross
  have := hlip i
  omega

/-- Gcd shift arithmetic: for g = gcd S K with g ∣ K,
    the shift P = K / g satisfies g * P = K. -/
theorem gcd_shift_mul {S K : ℕ} (hK : 0 < K) :
    Nat.gcd S K * (K / Nat.gcd S K) = K :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right S K)

/-- If 1 < gcd S K then the shift K / gcd S K is a
    proper divisor shift: K / gcd S K < K. -/
theorem gcd_shift_lt {S K : ℕ} (hK : 0 < K)
    (hg : 1 < Nat.gcd S K) :
    K / Nat.gcd S K < K := by
  apply Nat.div_lt_self hK
  omega

/-- K ∤ P while K ∣ P * S forces a nontrivial common
    factor contribution from S: gcd S K > 1 whenever
    P = K / gcd S K and K ∤ P (caller form). -/
theorem shift_not_dvd {S K : ℕ} (hK : 0 < K)
    (hg : 1 < Nat.gcd S K) :
    ¬ K ∣ K / Nat.gcd S K := by
  intro hdvd
  have hlt := gcd_shift_lt hK hg
  have hpos : 0 < K / Nat.gcd S K :=
    Nat.div_pos (Nat.le_of_dvd hK (Nat.gcd_dvd_right S K))
      (by omega)
  have := Nat.le_of_dvd hpos hdvd
  omega

end CollatzConjecture.LevelGcdCrossingCore
