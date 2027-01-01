import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
Stage 5 for jackrichardson's flat Gauss spectrum / parity grouping
note n-d9a7c371d9 (part lean-f926bf62ffe3). Stages 1-4
(`FlatGaussParityCore`, `FlatGaussEncoding`,
`FlatGaussAutocorrMean`, `FlatGaussRMean`, local PASS, poller-wired,
not landed at writing) proved the flat-spectrum value, parity
grouping, the `gauss` encoding and its parity multiplier, and the
autocorrelation mean in unit-mean and `r`-mean form. The stage-2
`gauss` lemmas are reproduced below so this file is self-contained.

What is proved here, exactly: the recursive encoding of
jackrichardson's `f_s` and its lift invariance. With
`alpha i = (1/4) * (3/4)^i` (his `alpha_{i+1}`, `q = 3/4`),
`Aop N f r = sum' i, alpha i * f ((r + N - (i+1) % N) % N)` is his
`(A f)(r) = sum_i alpha_i f(r-i)` read modulo the period `N`, and
`F 0 = gauss 0`, `F (s+1) r = gauss (s+1) r * Aop (2*3^s) (F s) r`
is his `f_{s+1}` shifted by one index (`F s = f_{s+1}`, period
`2*3^s`). Proved: `alpha` summable with sum `1`; `Aop` lift
invariance `Aop N f (r + N) = Aop N f r`; `F s` has period `2*3^s`;
`‖F s r‖ <= 1`; and the §3 multiplier in the encoding,
`F (t+1) (r + 2*3^t) = omega * F (t+1) r` for even `r` and
`= omega^2 * F (t+1) r` for odd `r` (lift part invariant under the
shift, `gauss` part contributes the multiplier).

Explicit gaps (not claimed): Fourier inversion, the mean identity
`mean |A f_s|^2 = mean |A_even f_s|^2 + mean |A_odd f_s|^2` in the
encoding, `E_s <= 9/7`, and `C_h` decay. Neither callback is
discharged; Collatz is not proved.
-/


namespace FlatGaussFRecursion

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

#print axioms F_multiplier_even
#print axioms F_multiplier_odd
#print axioms norm_F_le_one

end FlatGaussFRecursion
