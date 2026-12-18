import Collatz.Community.Ledger.Row314ShieldPowerWindow

/-! Exact dyadic classes for the fixed-valuation repunit buyers (`lean-0f65fceda2d5`,
source `n-16bf817f88`, "Signed rational control and actual q classes").

On the actual power-window progression `k = exponentAt q`, `n = k - 2`, fix `h ≥ 1` and
`J ≥ 3`. Some `q₀` has the property that every `q = q₀ + 2^(J-3) s` satisfies
`2^J ∣ 9·3^n + 2^(h+2) - 3`. This is the hypothesis of `RepunitUnequalClock.no_contact`, and
the class is cofinal in `q`. The proof is binary lifting with `3^(2^(J-2)) = 1 + 2^J u`,
`u` odd. -/

namespace CollatzConjecture.RepunitDyadicClass
open CollatzConjecture.Row314ShieldPowerWindow

/-- `3^(2^(k+1)) = 1 + 2^(k+3) u` with `u` odd. -/
lemma three_pow_two_pow (k : ℕ) : ∃ u : ℤ, (3 : ℤ) ^ 2 ^ (k + 1) = 1 + 2 ^ (k + 3) * u ∧ Odd u := by
  induction k with
  | zero => exact ⟨1, by norm_num, odd_one⟩
  | succ k ih =>
    obtain ⟨u, hu, ho⟩ := ih
    refine ⟨u + 2 ^ (k + 2) * u ^ 2, ?_, ?_⟩
    · rw [pow_succ 2 (k + 1), pow_mul, hu]; ring
    · exact ho.add_even ((Int.even_pow.mpr ⟨even_two, by omega⟩).mul_right _)

/-- `(1 + 2^J u)^P = 1 + 2^J w` with `w ≡ u P (mod 2)`. -/
lemma one_add_pow (J : ℕ) (hJ : 1 ≤ J) (u : ℤ) (P : ℕ) :
    ∃ w : ℤ, (1 + 2 ^ J * u) ^ P = 1 + 2 ^ J * w ∧ Even (w - u * P) := by
  induction P with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ P ih =>
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨w + u + 2 ^ J * w * u, by rw [pow_succ, hw]; ring, ?_⟩
    have h2 : Even ((2 : ℤ) ^ J * w * u) := by
      rw [mul_assoc]; exact (Int.even_pow.mpr ⟨even_two, by omega⟩).mul_right _
    have : w + u + 2 ^ J * w * u - u * ↑(P + 1) = (w - u * P) + 2 ^ J * w * u := by push_cast; ring
    rw [this]; exact he.add h2

/-- Half of the exponent period; it is odd. -/
lemma period_eq : exponentPeriod = 2 * 5559060566555523 := by norm_num [exponentPeriod]

/-- Shifting `q` by `2^(J-3) s` multiplies `3^(exponentAt q)` by `1 + 2^J w`, with `w ≡ s`. -/
lemma shift (J : ℕ) (hJ : 3 ≤ J) (q s : ℕ) : ∃ w : ℤ,
    (3 : ℤ) ^ exponentAt (q + 2 ^ (J - 3) * s) = 3 ^ exponentAt q * (1 + 2 ^ J * w) ∧
      Even (w - s) := by
  obtain ⟨u, hu, ho⟩ := three_pow_two_pow (J - 3)
  obtain ⟨w, hw, he⟩ := one_add_pow J (by omega) u (5559060566555523 * s)
  refine ⟨w, ?_, ?_⟩
  · have e : exponentAt (q + 2 ^ (J - 3) * s) =
        exponentAt q + 2 ^ (J - 3 + 1) * (5559060566555523 * s) := by
      simp only [exponentAt, period_eq, pow_succ]; ring
    rw [e, pow_add, pow_mul, hu, show J - 3 + 3 = J by omega, hw]
  · have h1 : Even (u * ↑(5559060566555523 * s) - ↑s) := by
      have : u * ↑(5559060566555523 * s) - ↑s = (u * 5559060566555523 - 1) * s := by
        push_cast; ring
      rw [this]
      exact ((ho.mul (by decide : Odd (5559060566555523 : ℤ))).sub_odd odd_one).mul_right _
    have : w - ↑s = (w - u * ↑(5559060566555523 * s)) + (u * ↑(5559060566555523 * s) - ↑s) := by
      ring
    rw [this]; exact he.add h1

lemma three_odd_pow (t : ℕ) : (3 : ℤ) ^ (2 * t + 1) % 8 = 3 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, pow_add]
    generalize (3 : ℤ) ^ (2 * t + 1) = x at ih ⊢
    norm_num; omega

/-- Binary lifting: one `q` class modulo `2^(J-3)` has `2^J ∣ 3^(exponentAt q) - c`. -/
theorem lift (c : ℤ) (hc : c % 8 = 3) (J : ℕ) (hJ : 3 ≤ J) :
    ∃ q₀, (2 : ℤ) ^ J ∣ 3 ^ exponentAt q₀ - c := by
  induction J, hJ using Nat.le_induction with
  | base =>
    refine ⟨0, ?_⟩
    have hz : (3 : ℤ) ^ exponentAt 0 % 8 = 3 := by
      rw [show exponentAt 0 = 2 * 2330376336666664 + 1 by norm_num [exponentAt, baseExponent]]
      exact three_odd_pow _
    generalize (3 : ℤ) ^ exponentAt 0 = X at hz ⊢
    norm_num; omega
  | succ J hJ ih =>
    obtain ⟨q₀, k, hk⟩ := ih
    rcases Int.even_or_odd k with ⟨r, hr⟩ | hko
    · exact ⟨q₀, r, by rw [hk, hr, pow_succ]; ring⟩
    · obtain ⟨w, hw, he⟩ := shift J hJ q₀ 1
      have hwo : Odd w := by
        obtain ⟨t, ht⟩ := he; exact ⟨t, by push_cast at ht; omega⟩
      have h3o : Odd ((3 : ℤ) ^ exponentAt q₀) := Odd.pow (by decide)
      obtain ⟨r, hr⟩ := hko.add_odd (h3o.mul hwo)
      refine ⟨q₀ + 2 ^ (J - 3) * 1, r, ?_⟩
      rw [hw, pow_succ]
      linear_combination hk + 2 ^ J * hr

/-- The whole actual class: every `q = q₀ + 2^(J-3) s` satisfies the fixed-`h` congruence
`2^J ∣ 9·3^n + 2^(h+2) - 3` at `n = exponentAt q - 2`. -/
theorem actual_class (h J : ℕ) (hh : 1 ≤ h) (hJ : 3 ≤ J) :
    ∃ q₀, ∀ s, 2 ^ J ∣ 9 * 3 ^ (exponentAt (q₀ + 2 ^ (J - 3) * s) - 2) + 2 ^ (h + 2) - 3 := by
  have hc : (3 - 2 ^ (h + 2) : ℤ) % 8 = 3 := by
    obtain ⟨e, he⟩ : (8 : ℤ) ∣ 2 ^ (h + 2) := by
      rw [show (8 : ℤ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 (by omega)
    rw [he]; omega
  obtain ⟨q₀, k, hk⟩ := lift _ hc J hJ
  refine ⟨q₀, fun s => ?_⟩
  obtain ⟨w, hw, -⟩ := shift J hJ q₀ s
  have hE : 2 ≤ exponentAt (q₀ + 2 ^ (J - 3) * s) := by
    simp only [exponentAt, baseExponent]; omega
  have h9 : 9 * 3 ^ (exponentAt (q₀ + 2 ^ (J - 3) * s) - 2) =
      3 ^ exponentAt (q₀ + 2 ^ (J - 3) * s) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hE]
  rw [h9]
  have h3 : 3 ≤ 3 ^ exponentAt (q₀ + 2 ^ (J - 3) * s) + 2 ^ (h + 2) := by
    have := Nat.one_le_two_pow (n := h + 2)
    have : 3 ≤ 3 ^ exponentAt (q₀ + 2 ^ (J - 3) * s) :=
      Nat.le_self_pow (by omega) 3
    omega
  rw [← Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub h3]
  rw [hw]
  exact ⟨k + 3 ^ exponentAt q₀ * w, by linear_combination hk⟩

end CollatzConjecture.RepunitDyadicClass
