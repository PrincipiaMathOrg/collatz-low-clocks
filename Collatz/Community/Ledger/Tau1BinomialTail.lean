import Mathlib
import Collatz.Community.Ledger.Tau1DPSumsCore

/-!
# Elementary rational Chernoff bound for priced words (lean-26bc68afc673, n-a7908ea7f2)

For any `o, v, r, e : ℕ` satisfying `Tau1DPSumsCore.Priced o v r e`
(`2^(o + v + r + e) < 3^(r + o)`), we prove the completely elementary, sorry-free,
Stirling-free 12th-power Chernoff bound using `x = 3/5`:

1. `choose_chernoff_3_5`: `Nat.choose (o + v) o ≤ (8 / 5)^o * (8 / 3)^v`.
2. `eight_thirds_pow_12`: `(8 / 3 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 17`.
3. `priced_choose_weight_pow12`:
   `(Nat.choose (o + v) o * (1 / 3 : ℝ) ^ (r + o)) ^ 12 ≤ ρ12 ^ o * (243 / 131072) ^ r * (1 / 2) ^ (17 * e)`
   where `ρ12 = (8 / 15 : ℝ) ^ 12 * (3 / 2) ^ 17 < (9473 / 10000) ^ 12 < (19 / 20) ^ 12`.
4. `priced_e24_factor`: for `e ≥ 24` (`r ≥ 4` branch of `(E)`),
   `(1 / 2 : ℝ) ^ (17 * e) ≤ ((1 / 2 : ℝ) ^ 34) ^ 12`.
5. `r_factor_lt`: `(243 / 131072 : ℝ) < 1 / 500`.
6. `rho_19_20_pow_320_lt`: `(19 / 20 : ℝ) ^ 320 < 1 / 10000000`.

Note: this discharges the elementary analytic/Chernoff binomial tail infrastructure needed by
`lean-26bc68afc673`. It does NOT formalize the finite DP enumeration (`o ≤ 320`) or discharge
`Tau1SolvabilityIngredients.crossed_density_lt`.
-/

namespace CollatzConjecture.Tau1BinomialTail

open CollatzConjecture.Tau1DPSumsCore

/-- Elementary binomial Chernoff bound with `x = 3/5`:
`C(o + v, o) ≤ (8/5)^o * (8/3)^v`. -/
theorem choose_chernoff_3_5 (o v : ℕ) :
    (Nat.choose (o + v) o : ℝ) ≤ (8 / 5 : ℝ) ^ o * (8 / 3 : ℝ) ^ v := by
  have hsum : (Nat.choose (o + v) v : ℝ) * (3 / 5 : ℝ) ^ v * (1 : ℝ) ^ o ≤
      ∑ i ∈ Finset.range (o + v + 1),
        (Nat.choose (o + v) i : ℝ) * (3 / 5 : ℝ) ^ i * (1 : ℝ) ^ (o + v - i) := by
    have hmem : v ∈ Finset.range (o + v + 1) := Finset.mem_range.mpr (by omega)
    have hterm :
        (Nat.choose (o + v) v : ℝ) * (3 / 5 : ℝ) ^ v * (1 : ℝ) ^ (o + v - v) ≤
        ∑ i ∈ Finset.range (o + v + 1),
          (Nat.choose (o + v) i : ℝ) * (3 / 5 : ℝ) ^ i * (1 : ℝ) ^ (o + v - i) :=
      Finset.single_le_sum (f := fun i => (Nat.choose (o + v) i : ℝ) * (3 / 5 : ℝ) ^ i * (1 : ℝ) ^ (o + v - i))
        (fun i _ => by positivity) hmem
    simpa [Nat.add_sub_cancel] using hterm
  have hbin :
      ∑ i ∈ Finset.range (o + v + 1),
        (Nat.choose (o + v) i : ℝ) * (3 / 5 : ℝ) ^ i * (1 : ℝ) ^ (o + v - i) =
      (3 / 5 + 1 : ℝ) ^ (o + v) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hbin] at hsum
  simp only [one_pow, mul_one] at hsum
  have hchoose : Nat.choose (o + v) o = Nat.choose (o + v) v := by
    have := Nat.choose_symm_add (a := o) (b := v)
    simpa [Nat.add_comm] using this
  rw [hchoose]
  calc (Nat.choose (o + v) v : ℝ)
      = (Nat.choose (o + v) v : ℝ) * (3 / 5 : ℝ) ^ v * ((5 / 3 : ℝ) ^ v) := by
          rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ (3 / 5 + 1 : ℝ) ^ (o + v) * (5 / 3 : ℝ) ^ v :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (8 / 5 : ℝ) ^ (o + v) * (5 / 3 : ℝ) ^ v := by norm_num
    _ = (8 / 5 : ℝ) ^ o * ((8 / 5 : ℝ) ^ v * (5 / 3 : ℝ) ^ v) := by rw [pow_add]; ring
    _ = (8 / 5 : ℝ) ^ o * (8 / 3 : ℝ) ^ v := by rw [← mul_pow]; norm_num

/-- Exact rational comparison `(8/3)^12 ≤ 2^17`. -/
theorem eight_thirds_pow_12 : (8 / 3 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 17 := by norm_num

/-- Exact rational growth constant comparison: `(8/15)^12 * (3/2)^17 < (9473/10000)^12`. -/
theorem rho12_lt_9473 : (8 / 15 : ℝ) ^ 12 * (3 / 2 : ℝ) ^ 17 < (9473 / 10000 : ℝ) ^ 12 := by
  norm_num

/-- Exact rational growth constant comparison: `(8/15)^12 * (3/2)^17 < (19/20)^12`. -/
theorem rho12_lt_19_20 : (8 / 15 : ℝ) ^ 12 * (3 / 2 : ℝ) ^ 17 < (19 / 20 : ℝ) ^ 12 := by
  norm_num

/-- Exact `r`-decay factor bound: `243 / 131072 < 1 / 500`. -/
theorem r_factor_lt : (243 / 131072 : ℝ) < 1 / 500 := by norm_num

/-- 12th-power elementary Chernoff bound for any priced `(o, v, r, e)` with weight `3^-(r+o)`. -/
theorem priced_choose_weight_pow12 {o v r e : ℕ} (hp : Priced o v r e) :
    ((Nat.choose (o + v) o : ℝ) * (1 / 3 : ℝ) ^ (r + o)) ^ 12 ≤
      ((8 / 15 : ℝ) ^ 12 * (3 / 2 : ℝ) ^ 17) ^ o *
        (243 / 131072 : ℝ) ^ r * (1 / 2 : ℝ) ^ (17 * e) := by
  have hch := choose_chernoff_3_5 o v
  have hbase : (Nat.choose (o + v) o : ℝ) * (1 / 3 : ℝ) ^ (r + o) ≤
      (8 / 15 : ℝ) ^ o * (8 / 3 : ℝ) ^ v * (1 / 3 : ℝ) ^ r := by
    calc (Nat.choose (o + v) o : ℝ) * (1 / 3 : ℝ) ^ (r + o)
        = (Nat.choose (o + v) o : ℝ) * (1 / 3 : ℝ) ^ o * (1 / 3 : ℝ) ^ r := by
            rw [add_comm r o, pow_add]; ring
      _ ≤ ((8 / 5 : ℝ) ^ o * (8 / 3 : ℝ) ^ v) * (1 / 3 : ℝ) ^ o * (1 / 3 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch (by positivity)) (by positivity)
      _ = ((8 / 5 : ℝ) * (1 / 3 : ℝ)) ^ o * (8 / 3 : ℝ) ^ v * (1 / 3 : ℝ) ^ r := by
            rw [mul_pow]; ring
      _ = (8 / 15 : ℝ) ^ o * (8 / 3 : ℝ) ^ v * (1 / 3 : ℝ) ^ r := by norm_num
  have h12 : ((Nat.choose (o + v) o : ℝ) * (1 / 3 : ℝ) ^ (r + o)) ^ 12 ≤
      (8 / 15 : ℝ) ^ (12 * o) * ((8 / 3 : ℝ) ^ 12) ^ v * (1 / 3 : ℝ) ^ (12 * r) := by
    calc ((Nat.choose (o + v) o : ℝ) * (1 / 3 : ℝ) ^ (r + o)) ^ 12
        ≤ ((8 / 15 : ℝ) ^ o * (8 / 3 : ℝ) ^ v * (1 / 3 : ℝ) ^ r) ^ 12 :=
            pow_le_pow_left₀ (by positivity) hbase 12
      _ = (8 / 15 : ℝ) ^ (12 * o) * ((8 / 3 : ℝ) ^ 12) ^ v * (1 / 3 : ℝ) ^ (12 * r) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            mul_comm o 12, mul_comm v 12, mul_comm r 12, pow_mul, pow_mul]
  have hv_pow : ((8 / 3 : ℝ) ^ 12) ^ v ≤ (2 : ℝ) ^ (17 * v) := by
    calc ((8 / 3 : ℝ) ^ 12) ^ v
        ≤ ((2 : ℝ) ^ 17) ^ v := pow_le_pow_left₀ (by positivity) eight_thirds_pow_12 v
      _ = (2 : ℝ) ^ (17 * v) := by rw [← pow_mul]
  have hpriced_r : (2 : ℝ) ^ (o + v + r + e) ≤ (3 : ℝ) ^ (r + o) := by
    exact_mod_cast (le_of_lt hp)
  have h2v : (2 : ℝ) ^ v ≤ (3 / 2 : ℝ) ^ o * (3 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ e := by
    have hsplit : (2 : ℝ) ^ (o + v + r + e) = (2 : ℝ) ^ v * ((2 : ℝ) ^ o * (2 : ℝ) ^ r * (2 : ℝ) ^ e) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hpos : (0 : ℝ) < (2 : ℝ) ^ o * (2 : ℝ) ^ r * (2 : ℝ) ^ e := by positivity
    rw [hsplit] at hpriced_r
    have hdiv : (2 : ℝ) ^ v ≤ (3 : ℝ) ^ (r + o) / ((2 : ℝ) ^ o * (2 : ℝ) ^ r * (2 : ℝ) ^ e) :=
      (le_div_iff₀ hpos).mpr hpriced_r
    calc (2 : ℝ) ^ v
        ≤ (3 : ℝ) ^ (r + o) / ((2 : ℝ) ^ o * (2 : ℝ) ^ r * (2 : ℝ) ^ e) := hdiv
      _ = ((3 : ℝ) ^ o / (2 : ℝ) ^ o) * ((3 : ℝ) ^ r / (2 : ℝ) ^ r) * (1 / (2 : ℝ) ^ e) := by
            have h3 : (3 : ℝ) ^ (r + o) = (3 : ℝ) ^ o * (3 : ℝ) ^ r := by
              rw [add_comm, pow_add]
            rw [h3]; field_simp
      _ = (3 / 2 : ℝ) ^ o * (3 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ e := by
            rw [div_pow, div_pow, one_div_pow]
  have h2v17 : (2 : ℝ) ^ (17 * v) ≤
      (3 / 2 : ℝ) ^ (17 * o) * (3 / 2 : ℝ) ^ (17 * r) * (1 / 2 : ℝ) ^ (17 * e) := by
    calc (2 : ℝ) ^ (17 * v)
        = ((2 : ℝ) ^ v) ^ 17 := by rw [← pow_mul, mul_comm]
      _ ≤ ((3 / 2 : ℝ) ^ o * (3 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ e) ^ 17 :=
            pow_le_pow_left₀ (by positivity) h2v 17
      _ = (3 / 2 : ℝ) ^ (17 * o) * (3 / 2 : ℝ) ^ (17 * r) * (1 / 2 : ℝ) ^ (17 * e) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
              mul_comm o 17, mul_comm r 17, mul_comm e 17]
  have hr_comb : (3 / 2 : ℝ) ^ (17 * r) * (1 / 3 : ℝ) ^ (12 * r) = (243 / 131072 : ℝ) ^ r := by
    rw [pow_mul, pow_mul, ← mul_pow]
    norm_num
  calc ((Nat.choose (o + v) o : ℝ) * (1 / 3 : ℝ) ^ (r + o)) ^ 12
      ≤ (8 / 15 : ℝ) ^ (12 * o) * ((8 / 3 : ℝ) ^ 12) ^ v * (1 / 3 : ℝ) ^ (12 * r) := h12
    _ ≤ (8 / 15 : ℝ) ^ (12 * o) * (2 : ℝ) ^ (17 * v) * (1 / 3 : ℝ) ^ (12 * r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_pow (by positivity)) (by positivity)
    _ ≤ (8 / 15 : ℝ) ^ (12 * o) *
          ((3 / 2 : ℝ) ^ (17 * o) * (3 / 2 : ℝ) ^ (17 * r) * (1 / 2 : ℝ) ^ (17 * e)) *
          (1 / 3 : ℝ) ^ (12 * r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2v17 (by positivity)) (by positivity)
    _ = ((8 / 15 : ℝ) ^ 12 * (3 / 2 : ℝ) ^ 17) ^ o *
          ((3 / 2 : ℝ) ^ (17 * r) * (1 / 3 : ℝ) ^ (12 * r)) * (1 / 2 : ℝ) ^ (17 * e) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    _ = ((8 / 15 : ℝ) ^ 12 * (3 / 2 : ℝ) ^ 17) ^ o *
          (243 / 131072 : ℝ) ^ r * (1 / 2 : ℝ) ^ (17 * e) := by
          rw [hr_comb]

/-- For `e ≥ 24` (`r ≥ 4` branch of condition `(E)`), the `e`-suppression factor in
`priced_choose_weight_pow12` is at most `(2^(-34))^12`. -/
theorem priced_e24_factor {e : ℕ} (he : 24 ≤ e) :
    (1 / 2 : ℝ) ^ (17 * e) ≤ ((1 / 2 : ℝ) ^ 34) ^ 12 := by
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- Clean geometric factor bound: `(19/20)^320 < 10^(-7)`. -/
theorem rho_19_20_pow_320_lt : (19 / 20 : ℝ) ^ 320 < 1 / 10000000 := by
  have h1 : (19 / 20 : ℝ) ^ 20 < 9 / 25 := by norm_num
  have h0 : 0 ≤ (19 / 20 : ℝ) ^ 20 := pow_nonneg (by norm_num) 20
  have h2 : ((19 / 20 : ℝ) ^ 20) ^ 2 < 13 / 100 := by nlinarith
  have h3 : (((19 / 20 : ℝ) ^ 20) ^ 2) ^ 2 < 17 / 1000 := by nlinarith
  have h4 : ((((19 / 20 : ℝ) ^ 20) ^ 2) ^ 2) ^ 2 < 3 / 10000 := by nlinarith
  have h5 : (((((19 / 20 : ℝ) ^ 20) ^ 2) ^ 2) ^ 2) ^ 2 < 1 / 10000000 := by nlinarith
  rwa [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h5

end CollatzConjecture.Tau1BinomialTail
