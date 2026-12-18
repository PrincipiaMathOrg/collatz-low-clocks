import Collatz.Ledger.CycleFormula
import Mathlib.FieldTheory.Finite.Basic

/-! A finite family of moduli coprime to six can simultaneously divide the
denominator of arbitrarily long repetitions of the trivial step. -/

namespace CollatzConjecture.CycleRepetition

theorem denominator_dvd_of_totient_dvd {m k : ℕ} (h2 : Nat.Coprime 2 m)
    (h3 : Nat.Coprime 3 m) (hk : m.totient ∣ k) :
    (m : ℤ) ∣ cycleDenominator (List.replicate k 2) := by
  have ha : 2 ^ (k * 2) ≡ 1 [MOD m] := by
    obtain ⟨r, hr⟩ := dvd_mul_of_dvd_left hk 2
    rw [hr, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient h2).pow r
  have hb : 3 ^ k ≡ 1 [MOD m] := by
    obtain ⟨r, hr⟩ := hk
    rw [hr, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient h3).pow r
  have h := Nat.modEq_iff_dvd.mp (hb.trans ha.symm)
  simpa [cycleDenominator, List.sum_replicate, nsmul_eq_mul] using h

theorem simultaneous_denominators (S : Finset ℕ) (B : ℕ)
    (hS : ∀ m ∈ S, 0 < m ∧ Nat.Coprime 2 m ∧ Nat.Coprime 3 m) :
    ∃ k > B, ∀ m ∈ S, (m : ℤ) ∣ cycleDenominator (List.replicate k 2) := by
  let P := ∏ m ∈ S, m.totient
  have hp : 0 < P := Finset.prod_pos fun m hm => Nat.totient_pos.mpr (hS m hm).1
  refine ⟨P * (B + 1), ?_, ?_⟩
  · nlinarith
  · intro m hm
    have hd : m.totient ∣ P := Finset.dvd_prod_of_mem Nat.totient hm
    exact denominator_dvd_of_totient_dvd (hS m hm).2.1 (hS m hm).2.2
      (dvd_mul_of_dvd_left hd _)

#print axioms denominator_dvd_of_totient_dvd
#print axioms simultaneous_denominators

end CollatzConjecture.CycleRepetition
