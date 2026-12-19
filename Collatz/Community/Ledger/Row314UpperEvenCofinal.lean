import Mathlib
import Collatz.Community.Ledger.Row314UpperEvenBasin

namespace CollatzConjecture.Row314UpperEvenCofinal
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024

/-- Cofinally many parameters `t` satisfy the upper-even basin divisibility
hypothesis: the coefficient `81 * 3^17` is odd, hence a unit modulo
`2^20576`, and solutions repeat with period `2^20576`. -/
theorem cofinal_upper_even (N : ℕ) :
    ∃ t : ℕ, N ≤ t ∧ (2 : ℕ) ^ 20576 ∣ 182 + 81 * 3 ^ 17 * t := by
  set E : ℕ := 2 ^ 20576 with hE
  have hEpos : 0 < E := by positivity
  have hcop : Nat.Coprime (81 * 3 ^ 17) E := by
    rw [hE]
    apply Nat.Coprime.pow_right
    decide
  -- solution modulo E via the unit inverse
  obtain ⟨u, hu⟩ : ∃ u : ℕ, (81 * 3 ^ 17) * u ≡ 1 [MOD E] := by
    have h := Nat.ModEq.pow_totient hcop
    refine ⟨(81 * 3 ^ 17) ^ (Nat.totient E - 1), ?_⟩
    have htot : 0 < Nat.totient E := Nat.totient_pos.mpr hEpos
    calc (81 * 3 ^ 17) * (81 * 3 ^ 17) ^ (Nat.totient E - 1)
        = (81 * 3 ^ 17) ^ Nat.totient E := by
          rw [← pow_succ', Nat.sub_add_cancel htot]
      _ ≡ 1 [MOD E] := h
  refine ⟨(E - 182 % E) * u + N * E, by
    have : N ≤ N * E := Nat.le_mul_of_pos_right N hEpos
    omega, ?_⟩
  have hmod : 182 + 81 * 3 ^ 17 * ((E - 182 % E) * u + N * E) ≡ 0 [MOD E] := by
    have h1 : 81 * 3 ^ 17 * ((E - 182 % E) * u)
        ≡ (E - 182 % E) * ((81 * 3 ^ 17) * u) [MOD E] := by
      rw [show 81 * 3 ^ 17 * ((E - 182 % E) * u)
          = (E - 182 % E) * (81 * 3 ^ 17 * u) by ring]
    have h2 : (E - 182 % E) * ((81 * 3 ^ 17) * u)
        ≡ (E - 182 % E) * 1 [MOD E] :=
      Nat.ModEq.mul_left _ hu
    have h3 : 81 * 3 ^ 17 * (N * E) ≡ 0 [MOD E] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact ⟨81 * 3 ^ 17 * N, by ring⟩
    have hsum := (h1.trans h2).add h3
    have hrw : 81 * 3 ^ 17 * ((E - 182 % E) * u + N * E)
        = 81 * 3 ^ 17 * ((E - 182 % E) * u) + 81 * 3 ^ 17 * (N * E) := by ring
    rw [hrw]
    have hle : 182 % E ≤ E := Nat.le_of_lt (Nat.mod_lt _ hEpos)
    have hfin : 182 + ((E - 182 % E) * 1 + 0) ≡ 0 [MOD E] := by
      rw [Nat.modEq_zero_iff_dvd]
      refine ⟨182 / E + 1, ?_⟩
      have hdiv := Nat.div_add_mod 182 E
      simp only [mul_one, add_zero]
      rw [Nat.mul_succ]
      omega
    exact ((Nat.ModEq.refl 182).add hsum).trans hfin
  exact Nat.modEq_zero_iff_dvd.mp hmod

/-- Hence cofinally many `t` are not Row314 sources via the upper-even basin,
in the form `¬ Source (2^24 * t)` is *not* asserted here; this records the
divisibility input to `Row314UpperEvenBasin.no_source_upper_even` in its
native parameter. -/
theorem cofinal_basin_input (N : ℕ) :
    ∃ t : ℕ, N ≤ t ∧ (2 : ℕ) ^ Row314UpperEvenBasin.basinExponent ∣
      182 + 81 * 3 ^ 17 * t :=
  cofinal_upper_even N

end CollatzConjecture.Row314UpperEvenCofinal
