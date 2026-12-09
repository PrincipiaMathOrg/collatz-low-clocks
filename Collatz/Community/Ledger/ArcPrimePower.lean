import Collatz.Community.Ledger.ComplementaryArcGraph

/-!
# Exact prime-power thresholds for complementary arc graphs

All valuation information is supplied as natural divisibility hypotheses.
The actual cycle-to-arc congruence is not assumed without being stated.
-/

namespace CollatzConjecture.ArcPrimePower

theorem dvd_iff_of_modEq {m x y d : ℕ} (h : x ≡ y [MOD m]) (hd : d ∣ m) :
    d ∣ x ↔ d ∣ y := by
  have hxy : x % d = y % d := by
    calc
      x % d = (x % m) % d := (Nat.mod_mod_of_dvd x hd).symm
      _ = (y % m) % d := congrArg (fun z => z % d) h
      _ = y % d := Nat.mod_mod_of_dvd y hd
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hxy]

theorem gcd_eq_of_modEq {m x y : ℕ} (h : x ≡ y [MOD m]) :
    Nat.gcd m x = Nat.gcd m y := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left m x)
      ((dvd_iff_of_modEq h (Nat.gcd_dvd_left m x)).mp (Nat.gcd_dvd_right m x))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left m y)
      ((dvd_iff_of_modEq h (Nat.gcd_dvd_left m y)).mpr (Nat.gcd_dvd_right m y))

theorem gcd_unit_mul {m a N : ℕ} (ha : Nat.Coprime a m) :
    Nat.gcd m (a * N) = Nat.gcd m N := by
  apply Nat.dvd_antisymm
  · have hc : Nat.Coprime (Nat.gcd m (a * N)) a :=
      (ha.coprime_dvd_right (Nat.gcd_dvd_left m (a * N))).symm
    exact Nat.dvd_gcd (Nat.gcd_dvd_left m (a * N))
      (hc.dvd_of_dvd_mul_left (Nat.gcd_dvd_right m (a * N)))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left m N)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right m N) a)

theorem gcd_transport {m a N τ : ℕ} (ha : Nat.Coprime a m)
    (hτ : τ ≡ a * N [MOD m]) :
    Nat.gcd m τ = Nat.gcd m N :=
  (gcd_eq_of_modEq hτ).trans (gcd_unit_mul ha)

theorem gcd_prime_power_of_exact_dvd {p r N : ℕ} (hp : Nat.Prime p)
    (hr : p ^ r ∣ N) (hnext : ¬ p ^ (r + 1) ∣ N) :
    Nat.gcd (p ^ (r + 1)) N = p ^ r := by
  obtain ⟨u, rfl⟩ := hr
  have hpu : ¬p ∣ u := by
    intro hu
    apply hnext
    obtain ⟨v, rfl⟩ := hu
    refine ⟨v, ?_⟩
    rw [pow_succ]
    ring
  have hc : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hpu
  rw [pow_succ, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

theorem gcd_prime_power_transport {p r N a τ : ℕ} (hp : Nat.Prime p)
    (hr : p ^ r ∣ N) (hnext : ¬ p ^ (r + 1) ∣ N)
    (ha : Nat.Coprime a (p ^ (r + 1)))
    (hτ : τ ≡ a * N [MOD p ^ (r + 1)]) :
    Nat.gcd (p ^ (r + 1)) τ = p ^ r := by
  rw [gcd_transport ha hτ]
  exact gcd_prime_power_of_exact_dvd hp hr hnext

theorem threshold_eq {p r N a τ : ℕ} (hp : Nat.Prime p)
    (hr : p ^ r ∣ N) (hnext : ¬ p ^ (r + 1) ∣ N)
    (ha : Nat.Coprime a (p ^ (r + 1)))
    (hτ : τ ≡ a * N [MOD p ^ (r + 1)]) :
    p ^ (r + 1) - Nat.gcd (p ^ (r + 1)) τ = p ^ r * (p - 1) := by
  rw [gcd_prime_power_transport hp hr hnext ha hτ, pow_succ,
    Nat.mul_sub_left_distrib, mul_one]

theorem transported_residue_ne_zero {p r N a τ : ℕ} (hp : Nat.Prime p)
    (hr : p ^ r ∣ N) (hnext : ¬ p ^ (r + 1) ∣ N)
    (ha : Nat.Coprime a (p ^ (r + 1)))
    (hτ : τ ≡ a * N [MOD p ^ (r + 1)]) :
    (τ : ZMod (p ^ (r + 1))) ≠ 0 := by
  letI : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro hz
  have hmodzero : τ % (p ^ (r + 1)) = 0 := by
    simpa using congrArg ZMod.val hz
  have hd : p ^ (r + 1) ∣ Nat.gcd (p ^ (r + 1)) τ :=
    Nat.dvd_gcd (dvd_refl _) (Nat.dvd_of_mod_eq_zero hmodzero)
  rw [gcd_prime_power_transport hp hr hnext ha hτ] at hd
  have hle := Nat.le_of_dvd (pow_pos hp.pos r) hd
  have hlt : p ^ r < p ^ (r + 1) := by
    calc
      p ^ r = p ^ r * 1 := by simp
      _ < p ^ r * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos r)
      _ = p ^ (r + 1) := (pow_succ p r).symm
  omega

/-- The arithmetic specialization of the separately proved graph theorem. -/
theorem exists_forward_difference_prime_power {p r N a τ k : ℕ} (hp : Nat.Prime p)
    (hr : p ^ r ∣ N) (hnext : ¬ p ^ (r + 1) ∣ N)
    (ha : Nat.Coprime a (p ^ (r + 1)))
    (hτ : τ ≡ a * N [MOD p ^ (r + 1)])
    (B : Fin k → ZMod (p ^ (r + 1))) (hlarge : p ^ r * (p - 1) < k) :
    ∃ i j : Fin k, i < j ∧
      (B j - B i = 0 ∨ B j - B i = (τ : ZMod (p ^ (r + 1)))) := by
  apply ComplementaryArcGraph.exists_forward_difference (pow_pos hp.pos _)
    (transported_residue_ne_zero hp hr hnext ha hτ) B
  rwa [threshold_eq hp hr hnext ha hτ]

#print axioms gcd_transport
#print axioms gcd_prime_power_of_exact_dvd
#print axioms gcd_prime_power_transport
#print axioms threshold_eq
#print axioms transported_residue_ne_zero
#print axioms exists_forward_difference_prime_power

end CollatzConjecture.ArcPrimePower
