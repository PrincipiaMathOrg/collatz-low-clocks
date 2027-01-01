import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
Stage 6 for jackrichardson's flat Gauss spectrum / parity grouping
note n-d9a7c371d9 (part lean-f926bf62ffe3). Stages 1-5
(`FlatGaussParityCore`, `FlatGaussEncoding`,
`FlatGaussAutocorrMean`, `FlatGaussRMean`, `FlatGaussFRecursion`,
local PASS, poller-wired, not landed at writing) proved the
flat-spectrum value, parity grouping, the `gauss` encoding and its
parity multiplier, the autocorrelation mean in unit-mean and
`r`-mean form, and the recursive `f_s` encoding with lift
invariance. Earlier lemmas are reproduced below so this file is
self-contained. Encoding as in stage 5: `alpha i = (1/4)*(3/4)^i`
(jackrichardson's `alpha_{i+1}`), `Aop` his `A` read mod the period,
`F s = f_{s+1}` of period `2*3^s`.

What is proved here, exactly:
- The mean identity in the encoding (`mean_normSq_Aop_F`): with
  `Aeven`/`Aodd` the even/odd sub-sums of `Aop` (jackrichardson's
  `E`/`O` under the index shift), the mean of `|A F_{t+1}|^2` over
  `r < 2*3^(t+1)` equals the sum of the means of `|Aeven F_{t+1}|^2`
  and `|Aodd F_{t+1}|^2`. Proof: shift by `2*3^t` multiplies
  `F_{t+1}` by `omega`/`omega^2` by parity, so the even/odd parts
  pick up conjugate multipliers and the cross term cancels over the
  triple of shifts.
- Finite Fourier inversion in autocorrelation form
  (`fourier_normSq_autocorr`): for a character `chi` of a finite
  additive group, `|sum_x f x * conj (chi x)|^2` is the real part of
  `sum_h (sum_x f (x+h) * conj (f x)) * conj (chi h)`.
- The flat Gauss spectrum from inversion
  (`normSq_fourierHatZ_of_autocorr`): `|fourierHatZ t k|^2` is `0`
  if `3 | k` and `3/(2N)`, `N = 2*3^(t+1)`, otherwise, UNDER the
  explicit autocorrelation-value hypothesis (autocorrelation sum
  `N` at shift `0`, `-N/2` at shifts `+-2*3^t`, `0` elsewhere).

Explicit gaps (not claimed): evaluating that autocorrelation
hypothesis from the stage-4 `r`-mean (classifying `2^h - 1` by
3-adic valuation for every shift), `E_s <= 9/7`, and `C_h` decay.
Neither callback is discharged; Collatz is not proved.
-/


namespace FlatGaussMeanIdentity

open Complex

/-- jackrichardson's Gauss kernel `g(r) = exp (2*pi*i * 2^r / 3^(s+1))`
(n-d9a7c371d9 §1), as a function on `ℕ`; periodicity below shows it
descends to `Z/(2*3^s)`. -/
noncomputable def gauss (s r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1)))

/-- The primitive cube root of unity `exp (2*pi*i/3)`. -/
noncomputable def omega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ))

/-- LTE input, divisibility form: `3^(s+1) ∣ 2^(2*3^s) - 1`. -/
theorem three_pow_dvd (s : ℕ) : 3 ^ (s + 1) ∣ 2 ^ (2 * 3 ^ s) - 1 := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    obtain ⟨u, hu⟩ := ih
    have ha : 2 ^ (2 * 3 ^ s) = 1 + 3 ^ (s + 1) * u := by
      have h1 : 1 ≤ 2 ^ (2 * 3 ^ s) := Nat.one_le_two_pow
      omega
    have hcube : 2 ^ (2 * 3 ^ (s + 1)) = (2 ^ (2 * 3 ^ s)) ^ 3 := by
      rw [← pow_mul]
      congr 1
      rw [pow_succ]
      ring
    refine ⟨u + 3 ^ (s + 1) * u ^ 2 + 3 ^ (2 * s + 1) * u ^ 3, ?_⟩
    rw [hcube, ha]
    have h3 : (3 : ℕ) ^ (s + 1 + 1) = 3 * 3 ^ (s + 1) := by rw [pow_succ]; ring
    rw [h3]
    have hexp : (1 + 3 ^ (s + 1) * u) ^ 3 - 1
        = 3 * 3 ^ (s + 1) * (u + 3 ^ (s + 1) * u ^ 2 + 3 ^ (2 * s + 1) * u ^ 3) := by
      have ea : (3 : ℕ) ^ (s + 1) = 3 * 3 ^ s := by rw [pow_succ]; ring
      have eb : (3 : ℕ) ^ (2 * s + 1) = 3 * (3 ^ s) ^ 2 := by
        rw [pow_succ, mul_comm 2 s, pow_mul]; ring
      rw [ea, eb]
      generalize hgen : 3 ^ s = b
      have h : (1 + 3 * b * u) ^ 3
          = 1 + 3 * (3 * b) * (u + 3 * b * u ^ 2 + 3 * b ^ 2 * u ^ 3) := by ring
      omega
    exact hexp

/-- LTE input, sharp form: `2^(2*3^t) ≡ 1 + 3^(t+1) [MOD 3^(t+2)]`,
i.e. `(2^(2*3^t) - 1) / 3^(t+1) ≡ 1 [MOD 3]`. This is the
`2^M = 1 + 3^(s-1) * u`, `u ≡ 1 [MOD 3]` input of n-d9a7c371d9 §3. -/
theorem two_pow_exists (t : ℕ) :
    ∃ k : ℕ, 2 ^ (2 * 3 ^ t) = 1 + 3 ^ (t + 1) + 3 ^ (t + 2) * k := by
  induction t with
  | zero => exact ⟨0, by norm_num⟩
  | succ t ih =>
    obtain ⟨k, hk⟩ := ih
    have hcube : 2 ^ (2 * 3 ^ (t + 1)) = (2 ^ (2 * 3 ^ t)) ^ 3 := by
      rw [← pow_mul]
      congr 1
      rw [pow_succ]
      ring
    refine ⟨k + 3 ^ t * (1 + 3 * k) ^ 2 + 3 ^ (2 * t) * (1 + 3 * k) ^ 3, ?_⟩
    rw [hcube, hk]
    have e1 : (3 : ℕ) ^ (t + 1 + 1) = 9 * 3 ^ t := by
      rw [pow_add]; norm_num; ring
    have e2 : (3 : ℕ) ^ (t + 1 + 2) = 27 * 3 ^ t := by
      rw [pow_add]; norm_num; ring
    have e3 : (3 : ℕ) ^ (t + 1) = 3 * 3 ^ t := by rw [pow_succ]; ring
    have e4 : (3 : ℕ) ^ (t + 2) = 9 * 3 ^ t := by
      rw [pow_add]; norm_num; ring
    have e5 : (3 : ℕ) ^ (2 * t) = (3 ^ t) ^ 2 := by
      rw [mul_comm 2 t, pow_mul]
    rw [e5, e1, e2, e3]
    clear hk hcube e1 e2 e3 e4 e5
    set a := 3 ^ t with hgen
    ring

theorem two_pow_modEq (t : ℕ) :
    2 ^ (2 * 3 ^ t) ≡ 1 + 3 ^ (t + 1) [MOD 3 ^ (t + 2)] := by
  obtain ⟨k, hk⟩ := two_pow_exists t
  rw [Nat.ModEq, hk, Nat.add_mul_mod_self_left]

/-- Periodicity: `gauss s` has period `2 * 3^s`, so it descends to
`Z/(2*3^s)` as in n-d9a7c371d9 §1. -/
theorem gauss_periodic (s r : ℕ) : gauss s (r + 2 * 3 ^ s) = gauss s r := by
  obtain ⟨u, hu⟩ := three_pow_dvd s
  have ha : (2 : ℕ) ^ (2 * 3 ^ s) = 1 + 3 ^ (s + 1) * u := by
    have h1 : 1 ≤ 2 ^ (2 * 3 ^ s) := Nat.one_le_two_pow
    omega
  unfold gauss
  have harg : 2 * Real.pi * Complex.I
        * ((2 : ℝ) ^ (r + 2 * 3 ^ s) / (3 : ℝ) ^ (s + 1))
      = 2 * Real.pi * Complex.I * ((2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1))
        + ((2 ^ r * u : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
    have h2 : (2 : ℝ) ^ (r + 2 * 3 ^ s)
        = (2 : ℝ) ^ r + (2 : ℝ) ^ r * (3 : ℝ) ^ (s + 1) * u := by
      rw [pow_add]
      have hac : ((2 : ℕ) ^ (2 * 3 ^ s) : ℝ) = 1 + (3 : ℝ) ^ (s + 1) * u := by
        exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) ha
      have hpow : (2 : ℝ) ^ (2 * 3 ^ s) = ((2 : ℕ) ^ (2 * 3 ^ s) : ℝ) := by
        push_cast; ring
      rw [hpow, hac]; ring
    have hreal : (2 : ℝ) ^ (r + 2 * 3 ^ s) / (3 : ℝ) ^ (s + 1)
        = (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) + (2 : ℝ) ^ r * u := by
      rw [h2]
      have hne : (3 : ℝ) ^ (s + 1) ≠ 0 := by positivity
      field_simp
    have hrealc : ((2 : ℝ) ^ (r + 2 * 3 ^ s) / (3 : ℝ) ^ (s + 1) : ℂ)
        = (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) + (2 : ℝ) ^ r * u := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hreal
    push_cast at hrealc
    push_cast
    linear_combination (2 * Real.pi * Complex.I) * hrealc
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Shift formula: shifting the argument multiplies by the phase
`exp (2*pi*i * 2^r * (2^h - 1) / 3^(s+1))`. -/
theorem gauss_shift (s r h : ℕ) :
    gauss s (r + h)
      = gauss s r
        * Complex.exp (2 * Real.pi * Complex.I
            * ((2 : ℝ) ^ r * ((2 : ℝ) ^ h - 1) / (3 : ℝ) ^ (s + 1))) := by
  unfold gauss
  rw [← Complex.exp_add]
  congr 1
  rw [pow_add]
  have h3 : (3 : ℝ) ^ (s + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- `gauss s r` lies on the unit circle. -/
theorem normSq_gauss (s r : ℕ) : Complex.normSq (gauss s r) = 1 := by
  unfold gauss
  have h : (2 * Real.pi * Complex.I * ((2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1)) : ℂ)
      = ((2 * Real.pi * ((2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- Autocorrelation summand (n-d9a7c371d9 §1):
`g(r+h) * conj (g(r)) = exp (2*pi*i * 2^r * (2^h - 1) / 3^(s+1))`.
Evaluating the mean of this over `r mod 2*3^s` is the remaining
autocorrelation computation, not claimed here. -/
theorem gauss_autocorr_summand (s r h : ℕ) :
    gauss s (r + h) * starRingEnd ℂ (gauss s r)
      = Complex.exp (2 * Real.pi * Complex.I
          * ((2 : ℝ) ^ r * ((2 : ℝ) ^ h - 1) / (3 : ℝ) ^ (s + 1))) := by
  rw [gauss_shift]
  have hg : gauss s r * starRingEnd ℂ (gauss s r) = 1 := by
    rw [Complex.mul_conj, normSq_gauss]; simp
  calc gauss s r * Complex.exp (2 * Real.pi * Complex.I
          * ((2 : ℝ) ^ r * ((2 : ℝ) ^ h - 1) / (3 : ℝ) ^ (s + 1)))
        * starRingEnd ℂ (gauss s r)
      = Complex.exp (2 * Real.pi * Complex.I
          * ((2 : ℝ) ^ r * ((2 : ℝ) ^ h - 1) / (3 : ℝ) ^ (s + 1)))
        * (gauss s r * starRingEnd ℂ (gauss s r)) := by ring
    _ = _ := by rw [hg, mul_one]

/-- Parity multiplier for the level-`(t+2)` kernel (n-d9a7c371d9 §3 at
`s = t + 2`, `M = 2*3^t`): shifting by `M` multiplies `gauss (t+1)` by
`exp (2*pi*i * 2^r / 3)`. -/
theorem gauss_multiplier (t r : ℕ) :
    gauss (t + 1) (r + 2 * 3 ^ t)
      = Complex.exp (2 * Real.pi * Complex.I * ((2 : ℝ) ^ r / 3))
        * gauss (t + 1) r := by
  obtain ⟨k, hk⟩ := two_pow_exists t
  unfold gauss
  have h2 : (2 : ℝ) ^ (r + 2 * 3 ^ t)
      = (2 : ℝ) ^ r + (2 : ℝ) ^ r * (3 : ℝ) ^ (t + 1)
        + (2 : ℝ) ^ r * (3 : ℝ) ^ (t + 2) * k := by
    rw [pow_add]
    have hac : ((2 : ℕ) ^ (2 * 3 ^ t) : ℝ)
        = 1 + (3 : ℝ) ^ (t + 1) + (3 : ℝ) ^ (t + 2) * k := by
      exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) hk
    have hpow : (2 : ℝ) ^ (2 * 3 ^ t) = ((2 : ℕ) ^ (2 * 3 ^ t) : ℝ) := by
      push_cast; ring
    rw [hpow, hac]; ring
  have hreal : (2 : ℝ) ^ (r + 2 * 3 ^ t) / (3 : ℝ) ^ (t + 1 + 1)
      = (2 : ℝ) ^ r / 3 + (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1)
        + (2 : ℝ) ^ r * k := by
    rw [h2]
    have h3 : (3 : ℝ) ^ (t + 1 + 1) = 3 * (3 : ℝ) ^ (t + 1) := by
      rw [pow_succ]; ring
    have h3b : (3 : ℝ) ^ (t + 2) = 3 * (3 : ℝ) ^ (t + 1) := by
      rw [pow_succ]; ring
    rw [h3]
    have hne : (3 : ℝ) ^ (t + 1) ≠ 0 := by positivity
    field_simp
    ring
  have harg : 2 * Real.pi * Complex.I
        * ((2 : ℝ) ^ (r + 2 * 3 ^ t) / (3 : ℝ) ^ (t + 1 + 1))
      = 2 * Real.pi * Complex.I * ((2 : ℝ) ^ r / 3)
        + 2 * Real.pi * Complex.I * ((2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1))
        + ((2 ^ r * k : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
    have hrealc : ((2 : ℝ) ^ (r + 2 * 3 ^ t) / (3 : ℝ) ^ (t + 1 + 1) : ℂ)
        = (2 : ℝ) ^ r / 3 + (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1)
          + (2 : ℝ) ^ r * k := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hreal
    push_cast at hrealc
    push_cast
    linear_combination (2 * Real.pi * Complex.I) * hrealc
  rw [harg, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The multiplier factor is `omega` at even `r`: this is
`omega^{(-1)^r}` for even `r` in n-d9a7c371d9 §3. -/
theorem exp_two_pow_div_three_even (q : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((2 : ℝ) ^ (2 * q) / 3)) = omega := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ, 4 ^ q = 1 + 3 * u := by
    induction q with
    | zero => exact ⟨0, by norm_num⟩
    | succ q ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨1 + 4 * u, by rw [pow_succ, hu]; ring⟩
  unfold omega
  have harg : 2 * Real.pi * Complex.I * ((2 : ℝ) ^ (2 * q) / 3)
      = 2 * Real.pi * Complex.I * (1 / 3 : ℝ)
        + ((u : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
    have h2 : (2 : ℝ) ^ (2 * q) = 1 + 3 * u := by
      have : (2 : ℝ) ^ (2 * q) = ((4 ^ q : ℕ) : ℝ) := by
        rw [pow_mul]; push_cast; ring
      rw [this, hu]; push_cast; ring
    have h2c : ((2 : ℝ) ^ (2 * q) : ℂ) = 1 + 3 * u := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h2
    push_cast at h2c
    push_cast
    linear_combination (2 * Real.pi * Complex.I / 3) * h2c
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The multiplier factor is `omega^2` at odd `r`: this is
`omega^{(-1)^r}` for odd `r` in n-d9a7c371d9 §3. -/
theorem exp_two_pow_div_three_odd (q : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((2 : ℝ) ^ (2 * q + 1) / 3))
      = omega ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ, 4 ^ q = 1 + 3 * u := by
    induction q with
    | zero => exact ⟨0, by norm_num⟩
    | succ q ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨1 + 4 * u, by rw [pow_succ, hu]; ring⟩
  unfold omega
  rw [← Complex.exp_nat_mul]
  have harg : 2 * Real.pi * Complex.I * ((2 : ℝ) ^ (2 * q + 1) / 3)
      = 2 * (2 * Real.pi * Complex.I * (1 / 3 : ℝ))
        + ((2 * u : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
    have h2 : (2 : ℝ) ^ (2 * q + 1) = 2 + 6 * u := by
      have : (2 : ℝ) ^ (2 * q + 1) = 2 * ((4 ^ q : ℕ) : ℝ) := by
        rw [pow_succ, pow_mul]; push_cast; ring
      rw [this, hu]; push_cast; ring
    have h2c : ((2 : ℝ) ^ (2 * q + 1) : ℂ) = 2 + 6 * u := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h2
    push_cast at h2c
    push_cast
    linear_combination (2 * Real.pi * Complex.I / 3) * h2c
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  norm_num




/-- jackrichardson's weights `alpha_{i+1} = (1/4) * (3/4)^i`
(n-d9a7c371d9 notation, `q = 3/4`), as a real weight. -/
noncomputable def alpha (i : ℕ) : ℝ := (1 / 4) * (3 / 4) ^ i

theorem alpha_nonneg (i : ℕ) : 0 ≤ alpha i := by
  unfold alpha; positivity

theorem summable_alpha : Summable alpha := by
  unfold alpha
  exact Summable.mul_left _ (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem tsum_alpha : ∑' i, alpha i = 1 := by
  unfold alpha
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- jackrichardson's averaging operator `(A f)(r) = sum_i alpha_i f(r-i)`
read modulo the period `N`: the shift `r - (i+1)` is taken mod `N`. -/
noncomputable def Aop (N : ℕ) (f : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑' i, (alpha i : ℂ) * f ((r + N - (i + 1) % N) % N)

/-- Lift invariance: `Aop N f` is invariant under shifting `r` by the
period `N`. This is the lift part of `f_s(r+M) = omega^{(-1)^r} f_s(r)`
(n-d9a7c371d9 §3): the lifted factor does not see the shift. -/
theorem Aop_add_period (N : ℕ) (f : ℕ → ℂ) (r : ℕ) :
    Aop N f (r + N) = Aop N f r := by
  unfold Aop
  apply tsum_congr
  intro i
  congr 2
  have h : (r + N + N - (i + 1) % N) % N = (r + N - (i + 1) % N) % N := by
    by_cases hN : N = 0
    · simp [hN]
    · have hle : (i + 1) % N ≤ r + N := by
        have := Nat.mod_lt (i + 1) (Nat.pos_of_ne_zero hN)
        omega
      have heq : r + N + N - (i + 1) % N = (r + N - (i + 1) % N) + N := by omega
      rw [heq, Nat.add_mod_right]
  exact h

/-- If `‖f‖ <= 1` pointwise then `‖Aop N f r‖ <= 1`: the weights are a
probability distribution. This makes the `tsum` in `Aop` the intended
convergent sum for the recursively defined `F` below. -/
theorem norm_Aop_le_one {N : ℕ} {f : ℕ → ℂ} (hf : ∀ r, ‖f r‖ ≤ 1) (r : ℕ) :
    ‖Aop N f r‖ ≤ 1 := by
  have hbound : ∀ i, ‖(alpha i : ℂ) * f ((r + N - (i + 1) % N) % N)‖ ≤ alpha i := by
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (alpha_nonneg i)]
    calc alpha i * ‖f ((r + N - (i + 1) % N) % N)‖
        ≤ alpha i * 1 :=
          mul_le_mul_of_nonneg_left (hf _) (alpha_nonneg i)
      _ = alpha i := mul_one _
  have hsumm_norm : Summable
      (fun i => ‖(alpha i : ℂ) * f ((r + N - (i + 1) % N) % N)‖) := by
    apply Summable.of_norm_bounded summable_alpha
    intro i
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound i
  have hsumm : Summable (fun i => (alpha i : ℂ) * f ((r + N - (i + 1) % N) % N)) :=
    Summable.of_norm hsumm_norm
  calc ‖Aop N f r‖
      ≤ ∑' i, ‖(alpha i : ℂ) * f ((r + N - (i + 1) % N) % N)‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' i, alpha i := by
        apply Summable.tsum_le_tsum _ hsumm_norm summable_alpha
        exact hbound
    _ = 1 := tsum_alpha

/-- jackrichardson's recursive sequence, shifted by one index:
`F s = f_{s+1}` on `Z/(2*3^s)`, with `F 0 r = exp (2*pi*i * 2^r / 3)`
and `F (s+1) r = gauss (s+1) r * (A (F s))(r mod 2*3^s)`
(n-d9a7c371d9 notation). -/
noncomputable def F : ℕ → ℕ → ℂ
  | 0, r => gauss 0 r
  | s + 1, r => gauss (s + 1) r * Aop (2 * 3 ^ s) (F s) r

theorem F_zero (r : ℕ) : F 0 r = gauss 0 r := rfl

theorem F_succ (s r : ℕ) :
    F (s + 1) r = gauss (s + 1) r * Aop (2 * 3 ^ s) (F s) r := rfl

/-- `F s` has period `2*3^s`, i.e. descends to `Z/(2*3^s)`. -/
theorem F_periodic (s r : ℕ) : F s (r + 2 * 3 ^ s) = F s r := by
  induction s generalizing r with
  | zero => exact gauss_periodic 0 r
  | succ s ih =>
    rw [F_succ, F_succ]
    have hgauss : gauss (s + 1) (r + 2 * 3 ^ (s + 1)) = gauss (s + 1) r :=
      gauss_periodic (s + 1) r
    have hAop : Aop (2 * 3 ^ s) (F s) (r + 2 * 3 ^ (s + 1))
        = Aop (2 * 3 ^ s) (F s) r := by
      have h3 : 2 * 3 ^ (s + 1) = 2 * 3 ^ s + 2 * 3 ^ s + 2 * 3 ^ s := by
        rw [pow_succ]; ring
      rw [h3]
      have e1 : r + (2 * 3 ^ s + 2 * 3 ^ s + 2 * 3 ^ s)
          = (r + 2 * 3 ^ s + 2 * 3 ^ s) + 2 * 3 ^ s := by ring
      rw [e1, Aop_add_period]
      have e2 : r + 2 * 3 ^ s + 2 * 3 ^ s = (r + 2 * 3 ^ s) + 2 * 3 ^ s := by ring
      rw [e2, Aop_add_period, Aop_add_period]
    rw [hgauss, hAop]

/-- `‖F s r‖ <= 1` for all `s, r`: unit-modulus kernel times a
probability average of the previous level. -/
theorem norm_F_le_one (s r : ℕ) : ‖F s r‖ ≤ 1 := by
  induction s generalizing r with
  | zero =>
    rw [F_zero]
    have h := normSq_gauss 0 r
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (gauss 0 r)]
  | succ s ih =>
    rw [F_succ, norm_mul]
    have hg : ‖gauss (s + 1) r‖ = 1 := by
      have h := normSq_gauss (s + 1) r
      rw [Complex.normSq_eq_norm_sq] at h
      nlinarith [norm_nonneg (gauss (s + 1) r)]
    rw [hg, one_mul]
    exact norm_Aop_le_one (fun r' => ih r') r

/-- The §3 multiplier in the encoding, even case: for `r = 2q`,
`F (t+1) (r + 2*3^t) = omega * F (t+1) r`. The lift factor is
invariant under the shift `2*3^t` (`Aop_add_period`); the `gauss`
factor contributes `omega` (`gauss_multiplier`,
`exp_two_pow_div_three_even`). -/
theorem F_multiplier_even (t q : ℕ) :
    F (t + 1) (2 * q + 2 * 3 ^ t) = omega * F (t + 1) (2 * q) := by
  rw [F_succ, F_succ, Aop_add_period, gauss_multiplier,
    exp_two_pow_div_three_even]
  ring

/-- The §3 multiplier in the encoding, odd case: for `r = 2q+1`,
`F (t+1) (r + 2*3^t) = omega^2 * F (t+1) r`. Together with the even
case this is `f_s(r+M) = omega^{(-1)^r} f_s(r)`, `M = 2*3^(s-2)`,
at `s = t+2` (n-d9a7c371d9 §3). The mean identity
`mean |A f_s|^2 = mean |A_even f_s|^2 + mean |A_odd f_s|^2` in the
encoding, Fourier inversion, `E_s <= 9/7` and `C_h` decay remain
explicit gaps. -/
theorem F_multiplier_odd (t q : ℕ) :
    F (t + 1) (2 * q + 1 + 2 * 3 ^ t) = omega ^ 2 * F (t + 1) (2 * q + 1) := by
  have hAop : Aop (2 * 3 ^ t) (F t) (2 * q + 1 + 2 * 3 ^ t)
      = Aop (2 * 3 ^ t) (F t) (2 * q + 1) := Aop_add_period _ _ _
  rw [F_succ, F_succ, hAop, gauss_multiplier, exp_two_pow_div_three_odd]
  ring


/-! ## Stage 6: Fourier inversion and the mean identity in the encoding

Stage 6 for jackrichardson's n-d9a7c371d9 (part lean-f926bf62ffe3),
reproducing stage 5 above so the file is self-contained. Proved here:
the even/odd split of `Aop`, the shift multipliers for the two halves,
the mean identity `mean |A F|^2 = mean |A_even F|^2 + mean |A_odd F|^2`
in the encoding, and finite Fourier inversion in autocorrelation form
applied to `gauss` under the explicit autocorrelation-value hypothesis
(the classification of which shifts give `1`, `-1/2`, `0` from the
stage-4 `r`-mean is the remaining explicit gap, as are `E_s <= 9/7`
and `C_h` decay). Neither callback is discharged; Collatz is not proved.
-/

theorem omega_re : omega.re = -1 / 2 := by
  have harg : (2 * Real.pi * Complex.I * (1 / 3 : ℝ))
      = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold omega
  rw [harg, Complex.exp_ofReal_mul_I_re]
  have he : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [he, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

theorem omega_im : omega.im = Real.sqrt 3 / 2 := by
  have harg : (2 * Real.pi * Complex.I * (1 / 3 : ℝ))
      = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  unfold omega
  rw [harg, Complex.exp_ofReal_mul_I_im]
  have he : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [he, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem omega_sq : omega ^ 2 = ⟨-1 / 2, -Real.sqrt 3 / 2⟩ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [pow_two, omega_re, omega_im] <;> nlinarith [h3]

theorem one_add_omega_add_omega_sq : 1 + omega + omega ^ 2 = 0 := by
  rw [omega_sq]
  apply Complex.ext <;> simp [omega_re, omega_im] <;> ring

theorem omega_cube : omega ^ 3 = 1 := by
  have h := one_add_omega_add_omega_sq
  have h2 : omega ^ 3 - 1 = 0 := by
    have he : omega ^ 3 - 1 = (omega - 1) * (1 + omega + omega ^ 2) := by ring
    rw [he, h]; ring
  exact sub_eq_zero.mp h2

theorem normSq_omega : Complex.normSq omega = 1 := by
  simp only [Complex.normSq_apply, omega_re, omega_im]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

theorem normSq_omega_sq : Complex.normSq (omega ^ 2) = 1 := by
  rw [omega_sq]
  simp only [Complex.normSq_apply]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

/-- Parity-grouping cross-term identity (stage 1, reproduced): the three
shifted squared norms sum to `3 * (|e|^2 + |o|^2)`. -/
theorem parity_grouping_pointwise (e o : ℂ) :
    Complex.normSq (e + o)
      + Complex.normSq (omega * e + omega ^ 2 * o)
      + Complex.normSq (omega ^ 2 * e + omega * o)
    = 3 * (Complex.normSq e + Complex.normSq o) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, omega_re, omega_im]
  rw [omega_sq]
  simp only [Complex.mul_re, Complex.mul_im]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  nlinarith [h3, sq_nonneg (e.re + o.re), sq_nonneg (e.im + o.im),
    sq_nonneg (e.re - o.re), sq_nonneg (e.im - o.im)]

/-- jackrichardson's `O(r) = sum_{i odd} alpha_i f(r-i)` in the encoding:
`i = 2j+1` in his indexing is `alpha (2j)` with shift `2j+1` here. -/
noncomputable def Aodd (N : ℕ) (f : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑' j, (alpha (2 * j) : ℂ) * f ((r + N - (2 * j + 1) % N) % N)

/-- jackrichardson's `E(r) = sum_{i even} alpha_i f(r-i)` in the encoding:
`i = 2j+2` in his indexing is `alpha (2j+1)` with shift `2j+2` here. -/
noncomputable def Aeven (N : ℕ) (f : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑' j, (alpha (2 * j + 1) : ℂ) * f ((r + N - (2 * j + 2) % N) % N)

theorem summable_alpha_even : Summable (fun j => alpha (2 * j)) := by
  have heq : (fun j => alpha (2 * j))
      = fun j => (1 / 4 : ℝ) * ((3 / 4 : ℝ) ^ 2) ^ j := by
    funext j
    unfold alpha
    rw [← pow_mul]
  rw [heq]
  exact Summable.mul_left _
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem summable_alpha_odd : Summable (fun j => alpha (2 * j + 1)) := by
  have heq : (fun j => alpha (2 * j + 1))
      = fun j => (1 / 4 * (3 / 4) : ℝ) * ((3 / 4 : ℝ) ^ 2) ^ j := by
    funext j
    unfold alpha
    rw [pow_succ, ← pow_mul]
    ring
  rw [heq]
  exact Summable.mul_left _
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem summable_Aodd_terms {N : ℕ} {f : ℕ → ℂ} (hf : ∀ r, ‖f r‖ ≤ 1)
    (r : ℕ) :
    Summable (fun j => (alpha (2 * j) : ℂ)
      * f ((r + N - (2 * j + 1) % N) % N)) := by
  apply Summable.of_norm_bounded summable_alpha_even
  intro j
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (alpha_nonneg _)]
  calc alpha (2 * j) * ‖f ((r + N - (2 * j + 1) % N) % N)‖
      ≤ alpha (2 * j) * 1 :=
        mul_le_mul_of_nonneg_left (hf _) (alpha_nonneg _)
    _ = alpha (2 * j) := mul_one _

theorem summable_Aeven_terms {N : ℕ} {f : ℕ → ℂ} (hf : ∀ r, ‖f r‖ ≤ 1)
    (r : ℕ) :
    Summable (fun j => (alpha (2 * j + 1) : ℂ)
      * f ((r + N - (2 * j + 2) % N) % N)) := by
  apply Summable.of_norm_bounded summable_alpha_odd
  intro j
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (alpha_nonneg _)]
  calc alpha (2 * j + 1) * ‖f ((r + N - (2 * j + 2) % N) % N)‖
      ≤ alpha (2 * j + 1) * 1 :=
        mul_le_mul_of_nonneg_left (hf _) (alpha_nonneg _)
    _ = alpha (2 * j + 1) := mul_one _

/-- The even/odd split of the averaging operator in the encoding:
`Aop = Aodd + Aeven` (jackrichardson's `A f = E + O`, n-d9a7c371d9 §3). -/
theorem Aop_eq_Aodd_add_Aeven {N : ℕ} {f : ℕ → ℂ} (hf : ∀ r, ‖f r‖ ≤ 1)
    (r : ℕ) :
    Aop N f r = Aodd N f r + Aeven N f r := by
  unfold Aop Aodd Aeven
  rw [← tsum_even_add_odd
    (f := fun i => (alpha i : ℂ) * f ((r + N - (i + 1) % N) % N))
    (summable_Aodd_terms hf r) (summable_Aeven_terms hf r)]


/-- The §3 multiplier as a function of parity: `omega` at even `r`,
`omega^2` at odd `r`. -/
noncomputable def cyc (r : ℕ) : ℂ := if Even r then omega else omega ^ 2

theorem cyc_of_even {r : ℕ} (hr : Even r) : cyc r = omega := if_pos hr

theorem cyc_of_not_even {r : ℕ} (hr : ¬ Even r) : cyc r = omega ^ 2 :=
  if_neg hr

theorem normSq_cyc (r : ℕ) : Complex.normSq (cyc r) = 1 := by
  by_cases hr : Even r
  · rw [cyc_of_even hr]; exact normSq_omega
  · rw [cyc_of_not_even hr]; exact normSq_omega_sq

theorem cyc_cube (r : ℕ) : cyc r ^ 3 = 1 := by
  by_cases hr : Even r
  · rw [cyc_of_even hr]; exact omega_cube
  · rw [cyc_of_not_even hr, ← pow_mul]
    have : omega ^ (2 * 3) = (omega ^ 3) ^ 2 := by ring
    rw [this, omega_cube]; norm_num

theorem cyc_add_even {r m : ℕ} (hm : Even m) : cyc (r + m) = cyc r := by
  unfold cyc
  by_cases hr : Even r
  · rw [if_pos hr, if_pos (hr.add hm)]
  · rw [if_neg hr, if_neg (fun h => hr (by
      obtain ⟨a, ha⟩ := h
      obtain ⟨b, hb⟩ := hm
      exact ⟨a - b, by omega⟩))]

theorem F_multiplier_parity (t r : ℕ) :
    F (t + 1) (r + 2 * 3 ^ t) = cyc r * F (t + 1) r := by
  rcases Nat.even_or_odd r with hr | hr
  · have hr' := hr
    obtain ⟨q, hq⟩ := hr
    rw [cyc_of_even hr', hq]
    have : q + q = 2 * q := by ring
    rw [this]
    exact F_multiplier_even t q
  · obtain ⟨q, hq⟩ := hr
    have hne : ¬ Even r := by rintro ⟨a, ha⟩; omega
    rw [cyc_of_not_even hne, hq]
    exact F_multiplier_odd t q

theorem F_add_mul_period (s x k : ℕ) :
    F s (x + k * (2 * 3 ^ s)) = F s x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : x + (k + 1) * (2 * 3 ^ s)
        = (x + k * (2 * 3 ^ s)) + 2 * 3 ^ s := by ring
    rw [he, F_periodic, ih]

/-- Shifting the modular index by `M = 2*3^t` inside `F (t+1)` multiplies
by `cyc` of the unshifted index parity. -/
theorem F_index_shift (t r d : ℕ) (hd : d < 2 * 3 ^ (t + 1)) :
    F (t + 1) ((r + 2 * 3 ^ t + 2 * 3 ^ (t + 1) - d) % (2 * 3 ^ (t + 1)))
      = cyc ((r + 2 * 3 ^ (t + 1) - d) % (2 * 3 ^ (t + 1)))
        * F (t + 1) ((r + 2 * 3 ^ (t + 1) - d) % (2 * 3 ^ (t + 1))) := by
  set N := 2 * 3 ^ (t + 1) with hN
  set M := 2 * 3 ^ t with hM
  set a := (r + N - d) % N with ha
  have hNM : N = 3 * M := by rw [hN, hM, pow_succ']; ring
  have hNpos : 0 < N := by rw [hN]; positivity
  have haN : a < N := Nat.mod_lt _ hNpos
  have hMN : M < N := by omega
  have hcong : (r + M + N - d) % N = (a + M) % N := by
    have he : r + M + N - d = (r + N - d) + M := by omega
    rw [he, Nat.add_mod, ← ha, Nat.mod_eq_of_lt hMN]
  rw [hcong]
  show F (t + 1) ((a + M) % N) = cyc a * F (t + 1) a
  by_cases h : a + M < N
  · rw [Nat.mod_eq_of_lt h, hM]
    exact F_multiplier_parity t a
  · have hlt : a + M - N < N := by omega
    have hmod : (a + M) % N = a + M - N := by
      have he : a + M = (a + M - N) + N := by omega
      calc (a + M) % N = ((a + M - N) + N) % N := by nth_rewrite 1 [he]; rfl
        _ = (a + M - N) % N := Nat.add_mod_right _ _
        _ = a + M - N := Nat.mod_eq_of_lt hlt
    rw [hmod]
    have hper : F (t + 1) (a + M) = F (t + 1) (a + M - N) := by
      have he : a + M = (a + M - N) + 1 * (2 * 3 ^ (t + 1)) := by
        rw [← hN]; omega
      nth_rewrite 1 [he]
      rw [F_add_mul_period]
    rw [← hper, hM]
    exact F_multiplier_parity t a

theorem even_index_iff {N r d : ℕ} (hN : Even N) (hd : Even d)
    (hdN : d ≤ N) :
    Even ((r + N - d) % N) ↔ Even r := by
  have h1 : (r + N - d) % N ≡ r + N - d [MOD 2] :=
    (Nat.mod_modEq (r + N - d) N).of_dvd (by obtain ⟨k, hk⟩ := hN; exact ⟨k, by omega⟩)
  obtain ⟨k, hk⟩ := hN
  obtain ⟨l, hl⟩ := hd
  unfold Nat.ModEq at h1
  rw [Nat.even_iff, Nat.even_iff]
  omega

theorem not_even_index_iff {N r d : ℕ} (hN : Even N) (hd : Odd d)
    (hdN : d ≤ N) :
    Even ((r + N - d) % N) ↔ ¬ Even r := by
  have h1 : (r + N - d) % N ≡ r + N - d [MOD 2] :=
    (Nat.mod_modEq (r + N - d) N).of_dvd (by obtain ⟨k, hk⟩ := hN; exact ⟨k, by omega⟩)
  obtain ⟨k, hk⟩ := hN
  obtain ⟨l, hl⟩ := hd
  unfold Nat.ModEq at h1
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- Shift of the even half: `Aeven (r+M) = cyc r * Aeven r`,
`M = 2*3^t`, at level `F (t+1)` (jackrichardson n-d9a7c371d9 §3). -/
theorem Aeven_shift (t r : ℕ) :
    Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) (r + 2 * 3 ^ t)
      = cyc r * Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) r := by
  unfold Aeven
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  set N := 2 * 3 ^ (t + 1) with hN
  have hNpos : 0 < N := by rw [hN]; positivity
  have hdlt : (2 * j + 2) % N < N := Nat.mod_lt _ hNpos
  have hdeven : Even ((2 * j + 2) % N) := by
    have h1 : (2 * j + 2) % N ≡ 2 * j + 2 [MOD 2] :=
      (Nat.mod_modEq (2 * j + 2) N).of_dvd ⟨3 ^ (t + 1), by rw [hN]⟩
    unfold Nat.ModEq at h1
    exact ⟨((2 * j + 2) % N) / 2, by omega⟩
  have hNeven : Even N := ⟨3 ^ (t + 1), by rw [hN]; ring⟩
  have hpar : Even ((r + N - (2 * j + 2) % N) % N) ↔ Even r :=
    even_index_iff hNeven hdeven (le_of_lt hdlt)
  have hshift := F_index_shift t r ((2 * j + 2) % N) hdlt
  rw [← hN] at hshift
  rw [hshift]
  have hcyc : cyc ((r + N - (2 * j + 2) % N) % N) = cyc r := by
    unfold cyc
    by_cases hr : Even r
    · rw [if_pos hr, if_pos (hpar.mpr hr)]
    · rw [if_neg hr, if_neg (fun h => hr (hpar.mp h))]
  rw [hcyc]
  ring

/-- Shift of the odd half: `Aodd (r+M) = (cyc r)^2 * Aodd r`. -/
theorem Aodd_shift (t r : ℕ) :
    Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) (r + 2 * 3 ^ t)
      = cyc r ^ 2 * Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r := by
  unfold Aodd
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  set N := 2 * 3 ^ (t + 1) with hN
  have hNpos : 0 < N := by rw [hN]; positivity
  have hdlt : (2 * j + 1) % N < N := Nat.mod_lt _ hNpos
  have hdodd : Odd ((2 * j + 1) % N) := by
    have h1 : (2 * j + 1) % N ≡ 2 * j + 1 [MOD 2] :=
      (Nat.mod_modEq (2 * j + 1) N).of_dvd ⟨3 ^ (t + 1), by rw [hN]⟩
    unfold Nat.ModEq at h1
    exact ⟨((2 * j + 1) % N) / 2, by omega⟩
  have hNeven : Even N := ⟨3 ^ (t + 1), by rw [hN]; ring⟩
  have hpar : Even ((r + N - (2 * j + 1) % N) % N) ↔ ¬ Even r :=
    not_even_index_iff hNeven hdodd (le_of_lt hdlt)
  have hshift := F_index_shift t r ((2 * j + 1) % N) hdlt
  rw [← hN] at hshift
  rw [hshift]
  have hcyc : cyc ((r + N - (2 * j + 1) % N) % N) = cyc r ^ 2 := by
    by_cases hr : Even r
    · rw [cyc_of_even hr, cyc_of_not_even (fun h => (hpar.mp h) hr)]
    · rw [cyc_of_not_even hr, cyc_of_even (hpar.mpr hr)]
      have h4 : (omega ^ 2) ^ 2 = omega := by
        have : (omega ^ 2) ^ 2 = omega ^ 3 * omega := by ring
        rw [this, omega_cube, one_mul]
      rw [h4]
  rw [hcyc]
  ring


theorem Aeven_shift_twice (t r : ℕ) :
    Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) (r + 2 * (2 * 3 ^ t))
      = cyc r ^ 2 * Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) r := by
  have he : r + 2 * (2 * 3 ^ t) = (r + 2 * 3 ^ t) + 2 * 3 ^ t := by ring
  rw [he, Aeven_shift, Aeven_shift,
    cyc_add_even (⟨3 ^ t, by ring⟩ : Even (2 * 3 ^ t))]
  ring

theorem Aodd_shift_twice (t r : ℕ) :
    Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) (r + 2 * (2 * 3 ^ t))
      = cyc r * Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r := by
  have he : r + 2 * (2 * 3 ^ t) = (r + 2 * 3 ^ t) + 2 * 3 ^ t := by ring
  rw [he, Aodd_shift, Aodd_shift,
    cyc_add_even (⟨3 ^ t, by ring⟩ : Even (2 * 3 ^ t))]
  have h4 : cyc r ^ 2 * (cyc r ^ 2 * Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r)
      = cyc r ^ 3 * (cyc r * Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r) := by ring
  rw [h4, cyc_cube, one_mul]

theorem triple_abstract (E O c : ℂ) (hc : c = omega ∨ c = omega ^ 2) :
    Complex.normSq (O + E) + Complex.normSq (c ^ 2 * O + c * E)
      + Complex.normSq (c * O + c ^ 2 * E)
    = 3 * (Complex.normSq E + Complex.normSq O) := by
  have h := parity_grouping_pointwise E O
  rcases hc with rfl | rfl
  · rw [add_comm O E, add_comm (omega ^ 2 * O) (omega * E),
      add_comm (omega * O) (omega ^ 2 * E)]
    linarith [h]
  · have h4 : (omega ^ 2) ^ 2 = omega := by
      have he : (omega ^ 2) ^ 2 = omega ^ 3 * omega := by ring
      rw [he, omega_cube, one_mul]
    rw [h4, add_comm O E, add_comm (omega * O) (omega ^ 2 * E),
      add_comm (omega ^ 2 * O) (omega * E)]
    linarith [h]

/-- Triple grouping at one residue: the three shifts by `M = 2*3^t`
kill the even/odd cross term (jackrichardson n-d9a7c371d9 §3). -/
theorem triple_normSq_Aop (t r : ℕ) :
    Complex.normSq (Aop (2 * 3 ^ (t + 1)) (F (t + 1)) r)
      + Complex.normSq (Aop (2 * 3 ^ (t + 1)) (F (t + 1)) (r + 2 * 3 ^ t))
      + Complex.normSq
          (Aop (2 * 3 ^ (t + 1)) (F (t + 1)) (r + 2 * (2 * 3 ^ t)))
    = 3 * (Complex.normSq (Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) r)
        + Complex.normSq (Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r)) := by
  have hf : ∀ x, ‖F (t + 1) x‖ ≤ 1 := fun x => norm_F_le_one (t + 1) x
  have h0 : Aop (2 * 3 ^ (t + 1)) (F (t + 1)) r
      = Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r
        + Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) r :=
    Aop_eq_Aodd_add_Aeven hf r
  have h1 : Aop (2 * 3 ^ (t + 1)) (F (t + 1)) (r + 2 * 3 ^ t)
      = cyc r ^ 2 * Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r
        + cyc r * Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) r := by
    rw [Aop_eq_Aodd_add_Aeven hf (r + 2 * 3 ^ t), Aodd_shift t r,
      Aeven_shift t r]
  have h2 : Aop (2 * 3 ^ (t + 1)) (F (t + 1)) (r + 2 * (2 * 3 ^ t))
      = cyc r * Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r
        + cyc r ^ 2 * Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) r := by
    rw [Aop_eq_Aodd_add_Aeven hf (r + 2 * (2 * 3 ^ t)),
      Aodd_shift_twice t r, Aeven_shift_twice t r]
  rw [h0, h1, h2]
  exact triple_abstract _ _ _
    (by by_cases hr : Even r
        · exact Or.inl (cyc_of_even hr)
        · exact Or.inr (cyc_of_not_even hr))

theorem sum_range_triple (M : ℕ) (g : ℕ → ℝ) :
    ∑ r ∈ Finset.range (3 * M), g r
      = ∑ r ∈ Finset.range M, (g r + g (r + M) + g (r + 2 * M)) := by
  have h1 : (3 * M) = M + (M + M) := by ring
  have e1 : ∑ r ∈ Finset.range M, g (M + r)
      = ∑ r ∈ Finset.range M, g (r + M) :=
    Finset.sum_congr rfl fun r _ => by congr 1; ring
  have e2 : ∑ r ∈ Finset.range M, g (M + (M + r))
      = ∑ r ∈ Finset.range M, g (r + 2 * M) :=
    Finset.sum_congr rfl fun r _ => by congr 1; ring
  rw [h1, Finset.sum_range_add, Finset.sum_range_add, e1, e2,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- The mean identity in the encoding (jackrichardson n-d9a7c371d9 §3):
`mean |A F|^2 = mean |A_even F|^2 + mean |A_odd F|^2` over
`Z/(2*3^(t+1))`, where `F (t+1) = f_{t+2}` in his indexing. -/
theorem mean_normSq_Aop_F (t : ℕ) :
    (1 / (2 * 3 ^ (t + 1) : ℝ))
        * ∑ r ∈ Finset.range (2 * 3 ^ (t + 1)),
            Complex.normSq (Aop (2 * 3 ^ (t + 1)) (F (t + 1)) r)
      = (1 / (2 * 3 ^ (t + 1) : ℝ))
          * ∑ r ∈ Finset.range (2 * 3 ^ (t + 1)),
              Complex.normSq (Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) r)
        + (1 / (2 * 3 ^ (t + 1) : ℝ))
          * ∑ r ∈ Finset.range (2 * 3 ^ (t + 1)),
              Complex.normSq (Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r) := by
  set M := 2 * 3 ^ t with hM
  have hN : 2 * 3 ^ (t + 1) = 3 * M := by rw [hM, pow_succ']; ring
  have hsumAop : ∑ r ∈ Finset.range (2 * 3 ^ (t + 1)),
        Complex.normSq (Aop (2 * 3 ^ (t + 1)) (F (t + 1)) r)
      = 3 * (∑ r ∈ Finset.range M,
            Complex.normSq (Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) r)
          + ∑ r ∈ Finset.range M,
            Complex.normSq (Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r)) := by
    have hrange : Finset.range (2 * 3 ^ (t + 1)) = Finset.range (3 * M) := by
      rw [hN]
    rw [hrange, sum_range_triple, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have h := triple_normSq_Aop t r
    rw [← hM] at h
    rw [h]
    ring
  have hsumEven : ∑ r ∈ Finset.range (2 * 3 ^ (t + 1)),
        Complex.normSq (Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) r)
      = 3 * ∑ r ∈ Finset.range M,
          Complex.normSq (Aeven (2 * 3 ^ (t + 1)) (F (t + 1)) r) := by
    have hrange : Finset.range (2 * 3 ^ (t + 1)) = Finset.range (3 * M) := by
      rw [hN]
    rw [hrange, sum_range_triple, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hM, Aeven_shift, Aeven_shift_twice, Complex.normSq_mul,
      Complex.normSq_mul, normSq_cyc]
    have h2 : Complex.normSq (cyc r ^ 2) = 1 := by
      rw [pow_two, Complex.normSq_mul, normSq_cyc]; norm_num
    rw [h2]
    ring
  have hsumOdd : ∑ r ∈ Finset.range (2 * 3 ^ (t + 1)),
        Complex.normSq (Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r)
      = 3 * ∑ r ∈ Finset.range M,
          Complex.normSq (Aodd (2 * 3 ^ (t + 1)) (F (t + 1)) r) := by
    have hrange : Finset.range (2 * 3 ^ (t + 1)) = Finset.range (3 * M) := by
      rw [hN]
    rw [hrange, sum_range_triple, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hM, Aodd_shift, Aodd_shift_twice, Complex.normSq_mul,
      Complex.normSq_mul, normSq_cyc]
    have h2 : Complex.normSq (cyc r ^ 2) = 1 := by
      rw [pow_two, Complex.normSq_mul, normSq_cyc]; norm_num
    rw [h2]
    ring
  rw [hsumAop, hsumEven, hsumOdd]
  ring


theorem normSq_eq_re_mul_conj (z : ℂ) :
    Complex.normSq z = (z * starRingEnd ℂ z).re := by
  rw [Complex.mul_conj]
  simp

/-- Finite Fourier inversion in autocorrelation form: for a character
`χ` of a finite additive group, `|hat f|^2` is the character transform
of the autocorrelation of `f`. This is the inversion step of
jackrichardson's n-d9a7c371d9 §1, before evaluating the autocorrelation. -/
theorem fourier_normSq_autocorr {G : Type*} [AddCommGroup G] [Fintype G]
    (f χ : G → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (hχnorm : ∀ x, Complex.normSq (χ x) = 1) :
    Complex.normSq (∑ x, f x * starRingEnd ℂ (χ x))
      = (∑ h, (∑ x, f (x + h) * starRingEnd ℂ (f x))
          * starRingEnd ℂ (χ h)).re := by
  have hconj : starRingEnd ℂ (∑ x, f x * starRingEnd ℂ (χ x))
      = ∑ y, starRingEnd ℂ (f y) * χ y := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp [map_mul]
  have hprod : (∑ x, f x * starRingEnd ℂ (χ x))
        * starRingEnd ℂ (∑ x, f x * starRingEnd ℂ (χ x))
      = ∑ h, (∑ x, f (x + h) * starRingEnd ℂ (f x))
          * starRingEnd ℂ (χ h) := by
    rw [hconj, Finset.sum_mul_sum, Finset.sum_comm]
    have hterm : ∀ y : G,
        (∑ x, (f x * starRingEnd ℂ (χ x))
            * (starRingEnd ℂ (f y) * χ y))
          = ∑ h, (f (y + h) * starRingEnd ℂ (f y))
              * starRingEnd ℂ (χ h) := by
      intro y
      rw [← Equiv.sum_comp (Equiv.addLeft y)
        (fun x => (f x * starRingEnd ℂ (χ x))
          * (starRingEnd ℂ (f y) * χ y))]
      apply Finset.sum_congr rfl
      intro h _
      have hχy : starRingEnd ℂ (χ y) * χ y = 1 := by
        have h1 : χ y * starRingEnd ℂ (χ y) = 1 := by
          rw [Complex.mul_conj, hχnorm]; simp
        rw [mul_comm]; exact h1
      calc (f (y + h) * starRingEnd ℂ (χ (y + h)))
            * (starRingEnd ℂ (f y) * χ y)
          = (f (y + h) * starRingEnd ℂ (f y))
              * ((starRingEnd ℂ (χ y) * χ y)
                * starRingEnd ℂ (χ h)) := by
            rw [hχ y h]
            simp only [map_mul]
            ring
        _ = (f (y + h) * starRingEnd ℂ (f y))
              * starRingEnd ℂ (χ h) := by
            rw [hχy, one_mul]
    rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_mul]
  rw [normSq_eq_re_mul_conj, hprod]


/-- The Fourier character `exp (-2*pi*i*k*x/N)` on `Z/(2*3^(t+1))`. -/
noncomputable def charZ (t k : ℕ) (x : ZMod (2 * 3 ^ (t + 1))) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I
    * ((k : ℝ) * x.val / ((2 * 3 ^ (t + 1) : ℕ) : ℝ))))

theorem charZ_add (t k : ℕ) (x y : ZMod (2 * 3 ^ (t + 1))) :
    charZ t k (x + y) = charZ t k x * charZ t k y := by
  have hNpos : (0 : ℝ) < (2 * 3 ^ (t + 1) : ℕ) := by positivity
  have hval : (x + y).val = (x.val + y.val) % (2 * 3 ^ (t + 1)) :=
    ZMod.val_add x y
  have hdecomp : x.val + y.val
      = (x + y).val + (2 * 3 ^ (t + 1)) * ((x.val + y.val) / (2 * 3 ^ (t + 1))) := by
    rw [hval]
    exact (Nat.mod_add_div (x.val + y.val) (2 * 3 ^ (t + 1))).symm
  have hq : ((k : ℝ) * (x + y).val / ((2 * 3 ^ (t + 1) : ℕ) : ℝ))
      = (k : ℝ) * x.val / ((2 * 3 ^ (t + 1) : ℕ) : ℝ)
        + (k : ℝ) * y.val / ((2 * 3 ^ (t + 1) : ℕ) : ℝ)
        - k * (((x.val + y.val) / (2 * 3 ^ (t + 1)) : ℕ) : ℝ) := by
    have hcast : ((x.val : ℝ) + y.val)
        = ((x + y).val : ℝ)
          + (2 * 3 ^ (t + 1) : ℝ)
            * (((x.val + y.val) / (2 * 3 ^ (t + 1)) : ℕ) : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) hdecomp
      push_cast at h
      linarith [h]
    field_simp
    have hk := congrArg (fun z : ℝ => (k : ℝ) * z) hcast
    push_cast at hk
    push_cast
    linear_combination -hk
  set q := (x.val + y.val) / (2 * 3 ^ (t + 1)) with hqdef
  clear_value q
  unfold charZ
  have he : -(2 * Real.pi * Complex.I
        * ((k : ℝ) * (x + y).val / ((2 * 3 ^ (t + 1) : ℕ) : ℝ)))
      = (-(2 * Real.pi * Complex.I
            * ((k : ℝ) * x.val / ((2 * 3 ^ (t + 1) : ℕ) : ℝ)))
          + -(2 * Real.pi * Complex.I
            * ((k : ℝ) * y.val / ((2 * 3 ^ (t + 1) : ℕ) : ℝ))))
        + ((k * q : ℕ) : ℤ)
          * (2 * Real.pi * Complex.I) := by
    have hqC := congrArg (fun z : ℝ => (z : ℂ)) hq
    push_cast at hqC
    have hNcast : (((2 * 3 ^ (t + 1) : ℕ) : ℝ) : ℂ)
        = 2 * 3 ^ (t + 1) := by push_cast; ring
    rw [hNcast]
    push_cast
    linear_combination (-(2 * Real.pi * Complex.I)) * hqC
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.exp_add]

theorem normSq_charZ (t k : ℕ) (x : ZMod (2 * 3 ^ (t + 1))) :
    Complex.normSq (charZ t k x) = 1 := by
  unfold charZ
  have harg : -(2 * Real.pi * Complex.I
        * ((k : ℝ) * x.val / ((2 * 3 ^ (t + 1) : ℕ) : ℝ)))
      = ((-(2 * Real.pi
          * ((k : ℝ) * x.val / ((2 * 3 ^ (t + 1) : ℕ) : ℝ))) : ℝ) : ℂ)
        * Complex.I := by push_cast; ring
  rw [harg]
  have hnorm : ‖Complex.exp (((-(2 * Real.pi
        * ((k : ℝ) * x.val / ((2 * 3 ^ (t + 1) : ℕ) : ℝ))) : ℝ) : ℂ)
        * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [Complex.normSq_eq_norm_sq, hnorm]
  norm_num

/-- Fourier transform of the Gauss kernel on `Z/(2*3^(t+1))`, with the
`1/N` normalization of jackrichardson's n-d9a7c371d9 §1. -/
noncomputable def fourierHatZ (t k : ℕ) : ℂ :=
  (1 / (2 * 3 ^ (t + 1) : ℂ))
    * ∑ x : ZMod (2 * 3 ^ (t + 1)),
        gauss (t + 1) x.val * starRingEnd ℂ (charZ t k x)

theorem omega_pow_mod (k : ℕ) : omega ^ k = omega ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3]
  rw [pow_add, pow_mul, omega_cube, one_pow, one_mul]

theorem omega_pow_re (k : ℕ) :
    (omega ^ k).re = if 3 ∣ k then 1 else -1 / 2 := by
  rw [omega_pow_mod]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have hdvd : 3 ∣ k := by omega
    rw [if_pos hdvd, h]
    simp
  · have hndvd : ¬ 3 ∣ k := by omega
    rw [if_neg hndvd, h]
    simp [omega_re]
  · have hndvd : ¬ 3 ∣ k := by omega
    rw [if_neg hndvd, h]
    rw [omega_sq]


theorem conj_charZ_mul (t k m : ℕ) (hm : m < 2 * 3 ^ (t + 1)) :
    starRingEnd ℂ (charZ t k ((m : ℕ) : ZMod (2 * 3 ^ (t + 1))))
      = Complex.exp (2 * Real.pi * Complex.I
          * ((k : ℝ) * m / ((2 * 3 ^ (t + 1) : ℕ) : ℝ))) := by
  unfold charZ
  rw [ZMod.val_natCast_of_lt hm]
  have hconj : starRingEnd ℂ (Complex.exp (-(2 * Real.pi * Complex.I
        * ((k : ℝ) * m / ((2 * 3 ^ (t + 1) : ℕ) : ℝ)))))
      = Complex.exp (starRingEnd ℂ (-(2 * Real.pi * Complex.I
        * ((k : ℝ) * m / ((2 * 3 ^ (t + 1) : ℕ) : ℝ))))) := by
    rw [← Complex.exp_conj]
  rw [hconj]
  congr 1
  simp [map_neg, map_mul, map_div₀, map_pow, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]

theorem conj_charZ_M (t k : ℕ) :
    starRingEnd ℂ (charZ t k ((2 * 3 ^ t : ℕ) : ZMod (2 * 3 ^ (t + 1))))
      = omega ^ k := by
  have hm : 2 * 3 ^ t < 2 * 3 ^ (t + 1) := by
    rw [pow_succ]
    have h3 : (0 : ℕ) < 3 ^ t := by positivity
    omega
  rw [conj_charZ_mul t k _ hm]
  have hexp : (2 * Real.pi * Complex.I
        * (((k : ℝ) : ℂ) * ((2 * 3 ^ t : ℕ) : ℂ)
            / (((2 * 3 ^ (t + 1) : ℕ) : ℝ) : ℂ)))
      = k * (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) := by
    push_cast
    field_simp
    ring
  rw [hexp, Complex.exp_nat_mul]
  rfl

theorem conj_charZ_twoM (t k : ℕ) :
    starRingEnd ℂ
        (charZ t k ((2 * (2 * 3 ^ t) : ℕ) : ZMod (2 * 3 ^ (t + 1))))
      = omega ^ (2 * k) := by
  have hm : 2 * (2 * 3 ^ t) < 2 * 3 ^ (t + 1) := by
    rw [pow_succ]
    have h3 : (0 : ℕ) < 3 ^ t := by positivity
    omega
  rw [conj_charZ_mul t k _ hm]
  have hexp : (2 * Real.pi * Complex.I
        * (((k : ℝ) : ℂ) * ((2 * (2 * 3 ^ t) : ℕ) : ℂ)
            / (((2 * 3 ^ (t + 1) : ℕ) : ℝ) : ℂ)))
      = ((2 * k : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) := by
    push_cast
    field_simp
    ring
  rw [hexp, Complex.exp_nat_mul]
  rfl

/-- Flat Gauss spectrum via Fourier inversion (jackrichardson
n-d9a7c371d9 §1), under the explicit autocorrelation-value hypothesis:
the autocorrelation sum is `N` at shift `0`, `-N/2` at shifts
`+-2*3^t`, and `0` elsewhere. Evaluating that hypothesis from the
stage-4 `r`-mean (classifying `2^h - 1` by 3-adic valuation) is the
remaining explicit gap. -/
theorem normSq_fourierHatZ_of_autocorr (t k : ℕ)
    (H : ∀ h : ZMod (2 * 3 ^ (t + 1)),
      (∑ x : ZMod (2 * 3 ^ (t + 1)),
          gauss (t + 1) (x + h).val
            * starRingEnd ℂ (gauss (t + 1) x.val))
        = if h = 0 then (2 * 3 ^ (t + 1) : ℂ)
          else if h = ((2 * 3 ^ t : ℕ) : ZMod (2 * 3 ^ (t + 1)))
              ∨ h = ((2 * (2 * 3 ^ t) : ℕ) : ZMod (2 * 3 ^ (t + 1)))
            then -((2 * 3 ^ (t + 1) : ℂ) / 2)
          else 0) :
    Complex.normSq (fourierHatZ t k)
      = if 3 ∣ k then 0 else 3 / (2 * (2 * 3 ^ (t + 1) : ℝ)) := by
  set N := 2 * 3 ^ (t + 1) with hN
  set M : ZMod N := ((2 * 3 ^ t : ℕ) : ZMod (2 * 3 ^ (t + 1))) with hM
  set M2 : ZMod N := ((2 * (2 * 3 ^ t) : ℕ) : ZMod (2 * 3 ^ (t + 1))) with hM2
  have hMlt : 2 * 3 ^ t < N := by
    rw [hN, pow_succ]
    have h3 : (0 : ℕ) < 3 ^ t := by positivity
    omega
  have hM2lt : 2 * (2 * 3 ^ t) < N := by
    rw [hN, pow_succ]
    have h3 : (0 : ℕ) < 3 ^ t := by positivity
    omega
  have hMval : M.val = 2 * 3 ^ t := ZMod.val_natCast_of_lt hMlt
  have hM2val : M2.val = 2 * (2 * 3 ^ t) := ZMod.val_natCast_of_lt hM2lt
  have hMne : M ≠ 0 := by
    intro h
    rw [h] at hMval
    simp at hMval
  have hM2ne : M2 ≠ 0 := by
    intro h
    rw [h] at hM2val
    simp at hM2val
  have hMM2 : M ≠ M2 := by
    intro h
    rw [h] at hMval
    rw [hM2val] at hMval
    have h3 : (0 : ℕ) < 3 ^ t := by positivity
    omega
  have hsum : (∑ h : ZMod N,
        (∑ x : ZMod N, gauss (t + 1) (x + h).val
            * starRingEnd ℂ (gauss (t + 1) x.val))
          * starRingEnd ℂ (charZ t k h))
      = (N : ℂ) - ((N : ℂ) / 2) * (omega ^ k + omega ^ (2 * k)) := by
    have hterm : ∀ h : ZMod N,
        (∑ x : ZMod N, gauss (t + 1) (x + h).val
            * starRingEnd ℂ (gauss (t + 1) x.val))
          * starRingEnd ℂ (charZ t k h)
        = (if h = 0 then (2 * 3 ^ (t + 1) : ℂ)
            else if h = M ∨ h = M2 then -((2 * 3 ^ (t + 1) : ℂ) / 2) else 0)
          * starRingEnd ℂ (charZ t k h) := by
      intro h
      rw [H h]
    rw [Finset.sum_congr rfl (fun h _ => hterm h)]
    have hsupp : (∑ h ∈ ({0, M, M2} : Finset (ZMod N)),
          (if h = 0 then (2 * 3 ^ (t + 1) : ℂ)
            else if h = M ∨ h = M2 then -((2 * 3 ^ (t + 1) : ℂ) / 2) else 0)
            * starRingEnd ℂ (charZ t k h))
        = ∑ h : ZMod N,
          (if h = 0 then (2 * 3 ^ (t + 1) : ℂ)
            else if h = M ∨ h = M2 then -((2 * 3 ^ (t + 1) : ℂ) / 2) else 0)
            * starRingEnd ℂ (charZ t k h) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro h _ hh
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
      rw [if_neg hh.1, if_neg (by tauto), zero_mul]
    rw [← hsupp]
    rw [Finset.sum_insert (by simp [Ne.symm hMne, Ne.symm hM2ne]),
      Finset.sum_insert (by simp [hMM2]), Finset.sum_singleton]
    have hchar0 : starRingEnd ℂ (charZ t k (0 : ZMod N)) = 1 := by
      unfold charZ
      simp
    rw [if_pos rfl, if_neg hMne, if_pos (Or.inl rfl),
      if_neg hM2ne, if_pos (Or.inr rfl), hchar0,
      conj_charZ_M, conj_charZ_twoM]
    rw [hN]
    push_cast
    ring
  unfold fourierHatZ
  rw [Complex.normSq_mul,
    fourier_normSq_autocorr (fun x : ZMod N => gauss (t + 1) x.val)
      (charZ t k) (charZ_add t k) (normSq_charZ t k), hsum]
  have hNreal : (0 : ℝ) < N := by rw [hN]; positivity
  have hre : ((N : ℂ) - ((N : ℂ) / 2) * (omega ^ k + omega ^ (2 * k))).re
      = N - (N / 2) * ((omega ^ k).re + (omega ^ (2 * k)).re) := by
    simp [Complex.sub_re, Complex.mul_re, Complex.div_re]
  rw [hre, omega_pow_re k, omega_pow_re (2 * k)]
  have hnorm1 : Complex.normSq (1 / (2 * 3 ^ (t + 1) : ℂ))
      = 1 / (N : ℝ) ^ 2 := by
    have hcast : (2 * 3 ^ (t + 1) : ℂ) = (N : ℂ) := by
      rw [hN]
      push_cast
      ring
    rw [hcast, Complex.normSq_div]
    simp [Complex.normSq_natCast]
    ring
  rw [hnorm1]
  by_cases hk : 3 ∣ k
  · have hk2 : 3 ∣ 2 * k := Dvd.dvd.mul_left hk 2
    rw [if_pos hk, if_pos hk, if_pos hk2]
    field_simp
    ring
  · have hk2 : ¬ 3 ∣ 2 * k := by
      intro h
      apply hk
      omega
    rw [if_neg hk, if_neg hk, if_neg hk2]
    field_simp
    rw [hN]
    push_cast
    ring

#print axioms mean_normSq_Aop_F
#print axioms fourier_normSq_autocorr
#print axioms normSq_fourierHatZ_of_autocorr


end FlatGaussMeanIdentity
