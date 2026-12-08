import Collatz.Community.Ledger.ProperArcThreshold
import Collatz.Community.Ledger.ArcPrimePower

namespace CollatzConjecture.PrimePowerArcWitness

/-- A divisor of the reduced quotient lifts every common numerator power
one further level into the original denominator. The divisor need not be prime. -/
theorem quotient_divisor_power_lift {D N q r : ℕ} (hD : 0 < D)
    (hq : q ∣ D / Nat.gcd D N) (hr : q ^ r ∣ N) :
    q ^ (r + 1) ∣ D := by
  let g := Nat.gcd D N
  have hg : 0 < g := Nat.gcd_pos_of_pos_left N hD
  have hcop : Nat.Coprime (D / g) (N / g) := by
    exact Nat.coprime_div_gcd_div_gcd hg
  have hqcop : Nat.Coprime q (N / g) :=
    Nat.Coprime.of_dvd_left hq hcop
  have hprod : q ^ r ∣ (N / g) * g := by
    simpa only [g, Nat.div_mul_cancel (Nat.gcd_dvd_right D N)] using hr
  have hgp : q ^ r ∣ g :=
    (hqcop.pow_left r).dvd_of_dvd_mul_left hprod
  have hmul := Nat.mul_dvd_mul hq hgp
  change q * q ^ r ∣ (D / g) * g at hmul
  rw [← pow_succ', Nat.div_mul_cancel (Nat.gcd_dvd_left D N)] at hmul
  exact hmul

/-- The prime-power modulus is derived from the actual reduced cycle denominator. -/
theorem cycle_denominator_power_lift {w : List ℕ} {q r : ℕ}
    (hd : 0 < cycleDenominator w) (hq : q ∣ (cycleRoot w).den)
    (hr : q ^ r ∣ wordNumerator w) :
    q ^ (r + 1) ∣ cycleDenominatorNat w := by
  have hD : 0 < cycleDenominatorNat w := by
    have hcast := cycleDenominatorNat_cast w hd
    omega
  have hq' : q ∣ cycleDenominatorNat w /
      Nat.gcd (cycleDenominatorNat w) (wordNumerator w) := by
    simpa only [cycleRoot_den w hd] using hq
  exact quotient_divisor_power_lift hD hq' hr

theorem exists_prime_power_arc_witness (w : List ℕ) (p r : ℕ)
    (hd : 0 < cycleDenominator w) (hp : Nat.Prime p)
    (hpd : p ∣ (cycleRoot w).den)
    (hr : p ^ r ∣ wordNumerator w)
    (hnext : ¬ p ^ (r + 1) ∣ wordNumerator w)
    (hlarge : p ^ r * (p - 1) < w.length) :
    ∃ a u v : List ℕ, w = a ++ u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
      ¬ (p ^ (r + 1) ∣ wordNumerator u ↔
        p ^ (r + 1) ∣ wordNumerator (v ++ a)) := by
  have hm := cycle_denominator_power_lift hd hpd hr
  have hthreshold :
      p ^ (r + 1) - Nat.gcd (p ^ (r + 1)) (wordNumerator w) =
        p ^ r * (p - 1) := by
    rw [ArcPrimePower.gcd_prime_power_of_exact_dvd hp hr hnext, pow_succ,
      Nat.mul_sub_left_distrib, mul_one]
  apply ProperArcThreshold.exists_proper_arc_mismatch w (p ^ (r + 1))
    (pow_pos hp.pos _) hd hm hnext
  rwa [hthreshold]

theorem prime_five_example :
    ∃ a u v : List ℕ, [1, 2, 1, 2, 2, 2] = a ++ u ++ v ∧
      u ≠ [] ∧ v ≠ [] ∧
      ¬ (5 ∣ wordNumerator u ↔ 5 ∣ wordNumerator (v ++ a)) := by
  exact exists_prime_power_arc_witness [1, 2, 1, 2, 2, 2] 5 0
    (by decide) (by decide)
    (by rw [cycleRoot_den _ (by decide)]; decide)
    (by decide) (by decide) (by decide)

def valuationOneExample : List ℕ := [1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2]

/-- The valuation-one case produces proper witnesses modulo 25. -/
theorem prime_twenty_five_example :
    ∃ a u v : List ℕ, valuationOneExample = a ++ u ++ v ∧
      u ≠ [] ∧ v ≠ [] ∧
      ¬ (25 ∣ wordNumerator u ↔ 25 ∣ wordNumerator (v ++ a)) := by
  exact exists_prime_power_arc_witness valuationOneExample 5 1
    (by decide) (by decide)
    (by rw [cycleRoot_den _ (by decide)]; decide)
    (by decide) (by decide) (by decide)

#print axioms quotient_divisor_power_lift
#print axioms cycle_denominator_power_lift
#print axioms exists_prime_power_arc_witness
#print axioms prime_five_example
#print axioms prime_twenty_five_example

end CollatzConjecture.PrimePowerArcWitness
