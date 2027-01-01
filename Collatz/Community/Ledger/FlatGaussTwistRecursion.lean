import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
Stage 13 for jackrichardson's flat Gauss spectrum / parity grouping
note n-d9a7c371d9 and head-bound note n-3e40b701ef (part
lean-f926bf62ffe3), following stage 10 (`FlatGaussEIdentification`,
findings n-e24ed705cd).

Credit: the mechanism and paper proof are jackrichardson's.  Stages
5, 6, 9 and 10 material is reproduced below so this file is
self-contained.

What is proved here, exactly.  The stage-10 consumer needs a head
bound `|Corr s h| <= 1/20` for `h = 2,4,6,8,10`.  That bound is
FALSE at small levels: `Corr 1 2 = -1/2` exactly
(`Corr_one_two`), so no all-`s` head bound exists; numerically
(float64 recursion, separate script) the head maximum first drops
to `<= 1/20` at `s = 7` and decreases through `s = 12`, so a
uniform bound for `s >= 7` is the actual open statement, equivalent
in difficulty to the dyadic-orbit bound of n-3e40b701ef section 3.
Towards that orbit argument this file formalizes jackrichardson's
twisted values `Twist s h c` (= `t_{s+1}(h,c)` in n-3e40b701ef):
`‖Twist s h c‖ <= 1` for all `s h c`, and the vanishing criterion
`Twist (t+1) h c = 0` unless `3 ∣ c + h % 2` (i.e. unless
`c + 2^h - 1 = 0 mod 3`), by the triple-lift argument.

Stage 12 (below, after the stage-11 material) formalizes the
dyadic-orbit recursion itself (`Corr_succ_eq_orbit`), the absolute
orbit-sum bound (`abs_Corr_succ_le_orbitSum`, `OrbitSum_le_one`),
and sparse-parity vanishing (`TwistZ_orbit_eq_zero_h2/h4/h0`).

Stage 13 (below, after the stage-12 material) proves the
sparse-parity OrbitSum weights `12/49` (`h = 2,4 mod 6`, in
particular head shifts `2,4,8,10`) and `25/49` (`h = 0 mod 6`,
in particular `h = 6`) at every level `>= 1`, and isolates the
exact orbit-sum smallness hypothesis that would give the
`s >= 7` head bound (`head_le_of_orbitSum`).  The weights alone
do not give it: the prefactor is about `7`.

Explicit gaps, not claimed: the uniform head bound for `s >= 7`
(equivalently a uniform orbit-sum smallness bound), `C_h` decay,
and server landing of stages 1-13.  Neither callback is
discharged; Collatz is not proved.

Stage 14 (below, after the stage-13 material) formalizes
jackrichardson's general twisted recursion (n-ab3a3c42fd section 1):
for `3 ∣ c + 2^h - 1`, `Twist (s+1) h c` equals the prefactor
`Bmean s / Bmean (s+1)` times the dyadic-orbit double series of
`TwistZ s (h+j-i) (2^(j+1) * ((c + 2^h - 1)/3))`, with the
absolute bound by the generalized orbit sum `GenOrbitSum`.
This is the recursion whose sup-norm amplification (`~12/7` per
step after sparse parity) jackrichardson identified as the barrier:
it does NOT prove orbit-sum smallness.  Explicit gaps remain the
uniform head bound for `s >= 7`, `C_h` decay, and server landing
of stages 1-14.  Neither callback is discharged; Collatz is not
proved.
-/

namespace FlatGaussTwistRecursion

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
  apply Complex.ext <;> simp [omega_re, omega_im] <;> ring <;> ring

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

theorem sum_range_triple {α : Type*} [CommRing α] (M : ℕ) (g : ℕ → α) :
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

/-- The abstract `E_s` series from n-d9a7c371d9 / n-3e40b701ef,
indexed by `h = 2k+2`. -/
noncomputable def Eof (C : ℕ → ℝ) : ℝ :=
  1 + 2 * ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 1) * C (2 * k + 2)

theorem summable_pow_succ :
    Summable fun k : ℕ => (9 / 16 : ℝ) ^ (k + 1) := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9 / 16)
    (by norm_num : (9 / 16 : ℝ) < 1)).mul_left (9 / 16 : ℝ)
  simpa [pow_succ'] using h

theorem summable_terms {C : ℕ → ℝ}
    (hC : ∀ k : ℕ, |C (2 * k + 2)| ≤ 1) :
    Summable fun k : ℕ => (9 / 16 : ℝ) ^ (k + 1) * C (2 * k + 2) := by
  apply Summable.of_norm_bounded summable_pow_succ
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hp : |(9 / 16 : ℝ)| = 9 / 16 := by norm_num
  rw [hp]
  have hpow : (0:ℝ) ≤ (9 / 16) ^ (k + 1) := by positivity
  calc (9 / 16 : ℝ) ^ (k + 1) * |C (2 * k + 2)|
      ≤ (9 / 16 : ℝ) ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left (hC k) hpow
    _ = (9 / 16 : ℝ) ^ (k + 1) := mul_one _

theorem tsum_pow_add_six :
    ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 6)
      = (9 / 16 : ℝ) ^ 6 / (1 - 9 / 16) := by
  have h : (fun k : ℕ => (9 / 16 : ℝ) ^ (k + 6))
      = fun k : ℕ => (9 / 16 : ℝ) ^ 6 * (9 / 16 : ℝ) ^ k := by
    funext k
    rw [← pow_add]
    congr 1
    ring
  rw [h, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num), ← div_eq_mul_inv]

/-- Corrected sufficient head bound: if every even correlation is at
most `1` in absolute value and the head correlations
`C_2, C_4, C_6, C_8, C_10` are at most `1/20`, then the abstract
`E` series is at most `9/7`. -/
theorem Eof_le_of_head {C : ℕ → ℝ}
    (hC : ∀ k : ℕ, |C (2 * k + 2)| ≤ 1)
    (hhead : ∀ k : ℕ, k < 5 → |C (2 * k + 2)| ≤ 1 / 20) :
    Eof C ≤ 9 / 7 := by
  have hsumm := summable_terms hC
  have hsplit := (hsumm.sum_add_tsum_nat_add 5).symm
  have hhead_bound :
      ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1) * C (2 * k + 2)
        ≤ (1 / 20) * ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk5 : k < 5 := Finset.mem_range.mp hk
    have hpow : (0:ℝ) ≤ (9 / 16) ^ (k + 1) := by positivity
    calc (9 / 16 : ℝ) ^ (k + 1) * C (2 * k + 2)
        ≤ (9 / 16 : ℝ) ^ (k + 1) * |C (2 * k + 2)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hpow
      _ ≤ (9 / 16 : ℝ) ^ (k + 1) * (1 / 20) :=
          mul_le_mul_of_nonneg_left (hhead k hk5) hpow
      _ = (1 / 20) * (9 / 16 : ℝ) ^ (k + 1) := by ring
  have htail_summ :
      Summable fun k : ℕ => (9 / 16 : ℝ) ^ (k + 6) := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9 / 16)
      (by norm_num : (9 / 16 : ℝ) < 1)).mul_left ((9 / 16 : ℝ) ^ 6)
    have heq : (fun k : ℕ => (9 / 16 : ℝ) ^ 6 * (9 / 16 : ℝ) ^ k)
        = fun k : ℕ => (9 / 16 : ℝ) ^ (k + 6) := by
      funext k
      rw [← pow_add]
      congr 1
      ring
    rwa [heq] at h
  have htail_bound :
      ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 5 + 1) * C (2 * (k + 5) + 2)
        ≤ ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 6) := by
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 5).mpr hsumm) htail_summ
    intro k
    have hpow : (0:ℝ) ≤ (9 / 16) ^ (k + 5 + 1) := by positivity
    have hpow_eq : (9 / 16 : ℝ) ^ (k + 6) = (9 / 16 : ℝ) ^ (k + 5 + 1) := by
      congr 1
    rw [hpow_eq]
    calc (9 / 16 : ℝ) ^ (k + 5 + 1) * C (2 * (k + 5) + 2)
        ≤ (9 / 16 : ℝ) ^ (k + 5 + 1) * |C (2 * (k + 5) + 2)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hpow
      _ ≤ (9 / 16 : ℝ) ^ (k + 5 + 1) * 1 :=
          mul_le_mul_of_nonneg_left (hC (k + 5)) hpow
      _ = (9 / 16 : ℝ) ^ (k + 5 + 1) := mul_one _
  unfold Eof
  rw [hsplit]
  have hnum :
      (1:ℝ) + 2 * ((1 / 20) * ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1)
        + (9 / 16 : ℝ) ^ 6 / (1 - 9 / 16)) ≤ 9 / 7 := by
    norm_num [Finset.sum_range_succ]
  calc 1 + 2 * (∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1) * C (2 * k + 2)
        + ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 5 + 1) * C (2 * (k + 5) + 2))
      ≤ 1 + 2 * ((1 / 20) * ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1)
          + ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 6)) := by
        have := add_le_add hhead_bound htail_bound
        linarith
    _ = 1 + 2 * ((1 / 20) * ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1)
          + (9 / 16 : ℝ) ^ 6 / (1 - 9 / 16)) := by
        rw [tsum_pow_add_six]
    _ ≤ 9 / 7 := hnum



/-! ### Abstract averaging operator on a finite additive group -/

section Abstract


/-- jackrichardson's averaging operator on a finite additive group:
`(Az f) x = sum_i alpha_i f (x - (i+1))`, `alpha_i = (1/4)(3/4)^i`. -/
noncomputable def Az {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) (x : G) : ℂ :=
  ∑' i : ℕ, (alpha i : ℂ) * f (x - ((i : G) + 1))

/-- Unnormalized autocorrelation at integer shift `d`:
`sum_x f (x + d) * conj (f x)`. -/
noncomputable def autocorr {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) (d : ℤ) : ℂ :=
  ∑ x : G, f (x + (d : G)) * star (f x)

/-- Unnormalized mean-square mass `sum_x |f x|^2`. -/
noncomputable def Bsum {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) : ℝ :=
  ∑ x : G, Complex.normSq (f x)

theorem Bsum_nonneg {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) : 0 ≤ Bsum f :=
  Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _

theorem autocorr_zero {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) : autocorr f 0 = (Bsum f : ℂ) := by
  unfold autocorr Bsum
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [Complex.normSq_eq_conj_mul_self]
  ring

theorem autocorr_neg {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) (d : ℤ) :
    autocorr f (-d) = star (autocorr f d) := by
  unfold autocorr
  rw [star_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addRight (d : G))
  intro x
  simp only [Equiv.coe_addRight]
  rw [star_mul, star_star]
  have h1 : x + (d : G) + ((-d : ℤ) : G) = x := by
    push_cast
    abel
  rw [h1]

theorem norm_autocorr_le {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) (d : ℤ) :
    ‖autocorr f d‖ ≤ Bsum f := by
  have hshift : ∑ x : G, Complex.normSq (f (x + (d : G))) = Bsum f := by
    unfold Bsum
    exact Fintype.sum_equiv (Equiv.addRight (d : G))
      (fun x => Complex.normSq (f (x + (d : G))))
      (fun x => Complex.normSq (f x)) (fun x => rfl)
  calc ‖autocorr f d‖
      ≤ ∑ x : G, ‖f (x + (d : G)) * star (f x)‖ :=
        norm_sum_le _ _
    _ = ∑ x : G, ‖f (x + (d : G))‖ * ‖f x‖ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [norm_mul, norm_star]
    _ ≤ ∑ x : G, (‖f (x + (d : G))‖ ^ 2 + ‖f x‖ ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro x _
        have h := two_mul_le_add_sq ‖f (x + (d : G))‖ ‖f x‖
        linarith
    _ = Bsum f := by
        have hdiv : ∑ x : G, (‖f (x + (d : G))‖ ^ 2 + ‖f x‖ ^ 2) / 2
            = (1 / 2) * ∑ x : G, (‖f (x + (d : G))‖ ^ 2 + ‖f x‖ ^ 2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
        rw [hdiv, Finset.sum_add_distrib]
        have e1 : ∑ x : G, ‖f (x + (d : G))‖ ^ 2 = Bsum f := by
          rw [← hshift]
          apply Finset.sum_congr rfl
          intro x _
          rw [Complex.normSq_eq_norm_sq]
        have e2 : ∑ x : G, ‖f x‖ ^ 2 = Bsum f := by
          unfold Bsum
          apply Finset.sum_congr rfl
          intro x _
          rw [Complex.normSq_eq_norm_sq]
        rw [e1, e2]
        ring

theorem abs_re_autocorr_le {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) (d : ℤ) :
    |(autocorr f d).re| ≤ Bsum f :=
  le_trans (Complex.abs_re_le_norm _) (norm_autocorr_le f d)

/-- A uniform bound for `f` on the finite group, as a sum of norms. -/
theorem exists_norm_le {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : G, ‖f x‖ ≤ M := by
  refine ⟨∑ x : G, ‖f x‖, Finset.sum_nonneg fun x _ => norm_nonneg _, fun x => ?_⟩
  exact Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ x)

theorem summable_Az_terms {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) (x : G) :
    Summable fun i : ℕ => (alpha i : ℂ) * f (x - ((i : G) + 1)) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_le f
  apply Summable.of_norm_bounded (Summable.mul_right M summable_alpha)
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (alpha_nonneg i)]
  exact mul_le_mul_of_nonneg_left (hM _) (alpha_nonneg i)

/-- The double series obtained by expanding `sum_x |Az f x|^2`:
term `(i, j)` is `alpha_i alpha_j (autocorr f (j - i)).re`. -/
noncomputable def doubleTerm {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) (p : ℕ × ℕ) : ℝ :=
  alpha p.1 * alpha p.2 * (autocorr f ((p.2 : ℤ) - p.1)).re

theorem summable_alpha_prod_mul (c : ℝ) (hc : 0 ≤ c) :
    Summable fun p : ℕ × ℕ => (alpha p.1 * c) * alpha p.2 :=
  (Summable.mul_right c summable_alpha).mul_of_nonneg summable_alpha
    (fun i => mul_nonneg (alpha_nonneg i) hc) (fun j => alpha_nonneg j)

theorem summable_doubleTerm {G : Type*} [CommRing G] [Fintype G] (f : G → ℂ) : Summable (doubleTerm f) := by
  apply Summable.of_norm_bounded
    (summable_alpha_prod_mul (Bsum f) (Bsum_nonneg f))
  intro p
  unfold doubleTerm
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (alpha_nonneg p.1), abs_of_nonneg (alpha_nonneg p.2)]
  have h := abs_re_autocorr_le f ((p.2 : ℤ) - p.1)
  calc alpha p.1 * alpha p.2 * |(autocorr f ((p.2 : ℤ) - p.1)).re|
      ≤ alpha p.1 * alpha p.2 * Bsum f :=
        mul_le_mul_of_nonneg_left h
          (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
    _ = (alpha p.1 * Bsum f) * alpha p.2 := by ring

theorem normSq_eq_re_mul_star (z : ℂ) :
    Complex.normSq z = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj]
  simp

theorem summable_Az_prod_terms {G : Type*} [CommRing G] [Fintype G]
    (f : G → ℂ) (x : G) :
    Summable fun p : ℕ × ℕ =>
      ((alpha p.1 : ℂ) * f (x - ((p.1 : G) + 1))) *
        ((alpha p.2 : ℂ) * star (f (x - ((p.2 : G) + 1)))) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_le f
  apply Summable.of_norm_bounded
    (summable_alpha_prod_mul (M ^ 2) (sq_nonneg M))
  intro p
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (alpha_nonneg p.1),
    abs_of_nonneg (alpha_nonneg p.2), norm_star]
  calc alpha p.1 * ‖f (x - ((p.1 : G) + 1))‖ *
        (alpha p.2 * ‖f (x - ((p.2 : G) + 1))‖)
      ≤ alpha p.1 * M * (alpha p.2 * M) := by
        apply mul_le_mul _ _
          (mul_nonneg (alpha_nonneg p.2) (norm_nonneg _))
          (mul_nonneg (alpha_nonneg p.1) hM0)
        · exact mul_le_mul_of_nonneg_left (hM _) (alpha_nonneg p.1)
        · exact mul_le_mul_of_nonneg_left (hM _) (alpha_nonneg p.2)
    _ = (alpha p.1 * M ^ 2) * alpha p.2 := by ring

theorem normSq_Az_eq {G : Type*} [CommRing G] [Fintype G]
    (f : G → ℂ) (x : G) :
    Complex.normSq (Az f x)
      = (∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ) *
          (f (x - ((p.1 : G) + 1)) * star (f (x - ((p.2 : G) + 1))))).re := by
  have hstar : star (Az f x)
      = ∑' j : ℕ, (alpha j : ℂ) * star (f (x - ((j : G) + 1))) := by
    unfold Az
    rw [Complex.star_def, Complex.conj_tsum]
    apply tsum_congr
    intro j
    simp only [map_mul, Complex.conj_ofReal, Complex.star_def]
  have hsumm_conj : Summable fun j : ℕ =>
      (alpha j : ℂ) * star (f (x - ((j : G) + 1))) := by
    obtain ⟨M, hM0, hM⟩ := exists_norm_le f
    apply Summable.of_norm_bounded (Summable.mul_right M summable_alpha)
    intro j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (alpha_nonneg j), norm_star]
    exact mul_le_mul_of_nonneg_left (hM _) (alpha_nonneg j)
  rw [normSq_eq_re_mul_star, hstar]
  unfold Az
  rw [(summable_Az_terms f x).tsum_mul_tsum hsumm_conj
    (summable_Az_prod_terms f x)]
  congr 1
  apply tsum_congr
  intro p
  push_cast
  ring

theorem sum_shift_autocorr {G : Type*} [CommRing G] [Fintype G]
    (f : G → ℂ) (i j : ℕ) :
    ∑ x : G, f (x - ((i : G) + 1)) * star (f (x - ((j : G) + 1)))
      = autocorr f ((j : ℤ) - i) := by
  unfold autocorr
  symm
  apply Fintype.sum_equiv (Equiv.addRight ((j : G) + 1))
  intro x
  simp only [Equiv.coe_addRight]
  congr 1
  · congr 1
    have hcast : (((j : ℤ) - i : ℤ) : G) = (j : G) - (i : G) := by
      push_cast
      ring
    rw [hcast]
    abel
  · congr 1
    congr 1
    abel

theorem sum_normSq_Az_eq_tsum_doubleTerm {G : Type*} [CommRing G] [Fintype G]
    (f : G → ℂ) :
    ∑ x : G, Complex.normSq (Az f x) = ∑' p : ℕ × ℕ, doubleTerm f p := by
  have h1 : ∑ x : G, Complex.normSq (Az f x)
      = (∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ) *
          autocorr f ((p.2 : ℤ) - p.1)).re := by
    have hsum : ∑ x : G, Complex.normSq (Az f x)
        = (∑ x : G, ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ) *
            (f (x - ((p.1 : G) + 1)) *
              star (f (x - ((p.2 : G) + 1))))).re := by
      calc ∑ x : G, Complex.normSq (Az f x)
          = ∑ x : G, (∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ) *
              (f (x - ((p.1 : G) + 1)) *
                star (f (x - ((p.2 : G) + 1))))).re :=
            Finset.sum_congr rfl fun x _ => normSq_Az_eq f x
        _ = (∑ x : G, ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ) *
              (f (x - ((p.1 : G) + 1)) *
                star (f (x - ((p.2 : G) + 1))))).re := by
            exact (map_sum Complex.reAddGroupHom _ Finset.univ).symm
    rw [hsum]
    congr 1
    rw [← Summable.tsum_finsetSum]
    · apply tsum_congr
      intro p
      rw [← Finset.mul_sum, sum_shift_autocorr]
    · intro x _
      -- summability in p for fixed x
      obtain ⟨M, hM0, hM⟩ := exists_norm_le f
      apply Summable.of_norm_bounded
        (summable_alpha_prod_mul (M ^ 2) (sq_nonneg M))
      intro p
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2)),
        norm_mul, norm_star]
      calc alpha p.1 * alpha p.2 *
            (‖f (x - ((p.1 : G) + 1))‖ * ‖f (x - ((p.2 : G) + 1))‖)
          ≤ alpha p.1 * alpha p.2 * (M * M) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
            exact mul_le_mul (hM _) (hM _) (norm_nonneg _) hM0
        _ = (alpha p.1 * M ^ 2) * alpha p.2 := by ring
  rw [h1]
  have hsumm : Summable fun p : ℕ × ℕ =>
      ((alpha p.1 * alpha p.2 : ℝ) : ℂ) * autocorr f ((p.2 : ℤ) - p.1) := by
    apply Summable.of_norm_bounded
      (summable_alpha_prod_mul (Bsum f) (Bsum_nonneg f))
    intro p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))]
    calc alpha p.1 * alpha p.2 * ‖autocorr f ((p.2 : ℤ) - p.1)‖
        ≤ alpha p.1 * alpha p.2 * Bsum f :=
          mul_le_mul_of_nonneg_left (norm_autocorr_le f _)
            (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
      _ = (alpha p.1 * Bsum f) * alpha p.2 := by ring
  rw [← Complex.reCLM_apply, ContinuousLinearMap.map_tsum _ hsumm]
  apply tsum_congr
  intro p
  unfold doubleTerm
  simp [Complex.mul_re]

/-- Reindex pairs `(i, j)` by difference and minimum:
`(i, j) ↦ (j - i, min i j)`. -/
def pairEquiv : ℕ × ℕ ≃ ℤ × ℕ where
  toFun p := ((p.2 : ℤ) - p.1, min p.1 p.2)
  invFun q := (q.2 + Int.toNat (-q.1), q.2 + Int.toNat q.1)
  left_inv p := by
    obtain ⟨i, j⟩ := p
    simp only [Prod.mk.injEq]
    constructor <;> omega
  right_inv q := by
    obtain ⟨d, n⟩ := q
    simp only [Prod.mk.injEq]
    constructor
    · push_cast
      omega
    · omega

theorem doubleTerm_pairEquiv_symm {G : Type*} [CommRing G] [Fintype G]
    (f : G → ℂ) (d : ℤ) (n : ℕ) :
    doubleTerm f (pairEquiv.symm (d, n))
      = alpha (n + Int.toNat (-d)) * alpha (n + Int.toNat d) *
          (autocorr f d).re := by
  unfold doubleTerm pairEquiv
  simp only [Equiv.coe_fn_symm_mk]
  have hidx : ((n + Int.toNat d : ℕ) : ℤ) - ((n + Int.toNat (-d) : ℕ) : ℤ) = d := by
    push_cast
    omega
  rw [hidx]

theorem alpha_mul_alpha (a b : ℕ) :
    alpha a * alpha b = (1 / 16) * (3 / 4 : ℝ) ^ (a + b) := by
  unfold alpha
  rw [pow_add]
  ring

theorem tsum_doubleTerm_fiber {G : Type*} [CommRing G] [Fintype G]
    (f : G → ℂ) (d : ℤ) :
    ∑' n : ℕ, doubleTerm f (pairEquiv.symm (d, n))
      = (1 / 7) * (3 / 4 : ℝ) ^ d.natAbs * (autocorr f d).re := by
  have hterm : ∀ n : ℕ, doubleTerm f (pairEquiv.symm (d, n))
      = ((1 / 16) * (3 / 4 : ℝ) ^ d.natAbs * (autocorr f d).re) *
          (9 / 16 : ℝ) ^ n := by
    intro n
    rw [doubleTerm_pairEquiv_symm, alpha_mul_alpha]
    have hsum : n + Int.toNat (-d) + (n + Int.toNat d)
        = d.natAbs + 2 * n := by omega
    rw [hsum, pow_add]
    have hpow : (3 / 4 : ℝ) ^ (2 * n) = (9 / 16 : ℝ) ^ n := by
      rw [pow_mul]
      norm_num
    rw [hpow]
    ring
  rw [tsum_congr hterm, Summable.tsum_mul_left]
  · rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem sum_normSq_Az_eq_series {G : Type*} [CommRing G] [Fintype G]
    (f : G → ℂ) :
    ∑ x : G, Complex.normSq (Az f x)
      = (1 / 7) * (Bsum f
          + 2 * ∑' k : ℕ, (3 / 4 : ℝ) ^ (k + 1) *
              (autocorr f ((k : ℤ) + 1)).re) := by
  rw [sum_normSq_Az_eq_tsum_doubleTerm]
  have hsumm_q : Summable fun q : ℤ × ℕ =>
      doubleTerm f (pairEquiv.symm q) := by
    have h := (pairEquiv.symm.summable_iff).mpr (summable_doubleTerm f)
    exact h
  have htsum : ∑' p : ℕ × ℕ, doubleTerm f p
      = ∑' d : ℤ, (1 / 7) * (3 / 4 : ℝ) ^ d.natAbs * (autocorr f d).re := by
    have h1 : ∑' p : ℕ × ℕ, doubleTerm f p
        = ∑' q : ℤ × ℕ, doubleTerm f (pairEquiv.symm q) := by
      have h := Equiv.tsum_eq pairEquiv
        (fun q : ℤ × ℕ => doubleTerm f (pairEquiv.symm q))
      simpa using h
    rw [h1, hsumm_q.tsum_prod' (fun d => hsumm_q.prod_factor d)]
    apply tsum_congr
    intro d
    exact tsum_doubleTerm_fiber f d
  rw [htsum]
  have hsumm_F : Summable fun d : ℤ =>
      (1 / 7) * (3 / 4 : ℝ) ^ d.natAbs * (autocorr f d).re := by
    apply Summable.congr (hsumm_q.prod)
    intro d
    exact tsum_doubleTerm_fiber f d
  have heven : Function.Even fun d : ℤ =>
      (1 / 7) * (3 / 4 : ℝ) ^ d.natAbs * (autocorr f d).re := by
    intro d
    simp only [Int.natAbs_neg, autocorr_neg]
    simp [Complex.star_def]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsumm_F]
  have hpnat : ∑' n : ℕ+, (1 / 7) * (3 / 4 : ℝ) ^ (n : ℤ).natAbs *
        (autocorr f (n : ℤ)).re
      = ∑' k : ℕ, (1 / 7) * (3 / 4 : ℝ) ^ (k + 1) *
          (autocorr f ((k : ℤ) + 1)).re := by
    calc ∑' n : ℕ+, (1 / 7) * (3 / 4 : ℝ) ^ (n : ℤ).natAbs *
          (autocorr f (n : ℤ)).re
        = ∑' n : ℕ+, (fun m : ℕ => (1 / 7) * (3 / 4 : ℝ) ^ (m : ℤ).natAbs *
            (autocorr f (m : ℤ)).re) n := by
          apply tsum_congr
          intro n
          simp
      _ = ∑' k : ℕ, (fun m : ℕ => (1 / 7) * (3 / 4 : ℝ) ^ (m : ℤ).natAbs *
            (autocorr f (m : ℤ)).re) (k + 1) :=
          tsum_pnat_eq_tsum_succ (f := fun m : ℕ =>
            (1 / 7) * (3 / 4 : ℝ) ^ (m : ℤ).natAbs *
              (autocorr f (m : ℤ)).re)
      _ = ∑' k : ℕ, (1 / 7) * (3 / 4 : ℝ) ^ (k + 1) *
            (autocorr f ((k : ℤ) + 1)).re := by
          apply tsum_congr
          intro k
          have h1 : ((k + 1 : ℕ) : ℤ).natAbs = k + 1 := by omega
          have h2 : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by push_cast; ring
          simp only []
          rw [h1, h2]
  rw [hpnat]
  have hzero : (1 / 7) * (3 / 4 : ℝ) ^ (0 : ℤ).natAbs *
        (autocorr f 0).re = (1 / 7) * Bsum f := by
    rw [autocorr_zero]
    simp
  rw [hzero, nsmul_eq_mul]
  have hsumm_pos : Summable fun k : ℕ =>
      (3 / 4 : ℝ) ^ (k + 1) * (autocorr f ((k : ℤ) + 1)).re := by
    apply Summable.of_norm_bounded
      (Summable.mul_left (Bsum f)
        ((summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num))))
    intro k
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (by norm_num) (k + 1))]
    calc (3 / 4 : ℝ) ^ (k + 1) * |(autocorr f ((k : ℤ) + 1)).re|
        ≤ (3 / 4 : ℝ) ^ (k + 1) * Bsum f :=
          mul_le_mul_of_nonneg_left (abs_re_autocorr_le f _) (pow_nonneg (by norm_num) (k + 1))
      _ = Bsum f * (3 / 4 : ℝ) ^ (k + 1) := by ring
  have hmul : (∑' k : ℕ, (1 / 7) * (3 / 4 : ℝ) ^ (k + 1) *
        (autocorr f ((k : ℤ) + 1)).re)
      = (1 / 7) * ∑' k : ℕ, (3 / 4 : ℝ) ^ (k + 1) *
          (autocorr f ((k : ℤ) + 1)).re := by
    rw [← Summable.tsum_mul_left (1 / 7 : ℝ) hsumm_pos]
    apply tsum_congr
    intro k
    ring
  rw [hmul]
  push_cast
  ring

end Abstract

/-! ### Instantiation at `F s = f_{s+1}` -/

section Instantiate

instance (s : ℕ) : NeZero (2 * 3 ^ s) :=
  ⟨by positivity⟩

/-- `F s` descended to `ZMod (2*3^s)`. -/
noncomputable def fZ (s : ℕ) : ZMod (2 * 3 ^ s) → ℂ :=
  fun x => F s x.val

/-- Actual mean-square mass `Bmean s = mean_r |F s r|^2`
(jackrichardson's `B_{s+1}`). -/
noncomputable def Bmean (s : ℕ) : ℝ :=
  Bsum (fZ s) / (2 * 3 ^ s)

/-- Actual normalized correlation `Corr s h = C_h^(s+1)` in
jackrichardson's notation: real part of the mean of
`F s (r+h) * conj (F s r)`, divided by `Bmean s` (the factors of
the period cancel). -/
noncomputable def Corr (s h : ℕ) : ℝ :=
  (autocorr (fZ s) (h : ℤ)).re / Bsum (fZ s)

theorem F_modEq (s a b : ℕ) (h : a ≡ b [MOD 2 * 3 ^ s]) :
    F s a = F s b := by
  have hmod : ∀ c : ℕ, F s (c % (2 * 3 ^ s)) = F s c := by
    intro c
    have he : c = c % (2 * 3 ^ s) + (c / (2 * 3 ^ s)) * (2 * 3 ^ s) := by
      rw [Nat.mul_comm (c / (2 * 3 ^ s)) (2 * 3 ^ s)]
      exact (Nat.mod_add_div c (2 * 3 ^ s)).symm
    conv_rhs => rw [he]
    rw [F_add_mul_period]
  rw [← hmod a, ← hmod b, h]

theorem sum_zmod_val_eq_sum_range {M : Type*} [AddCommMonoid M]
    (N : ℕ) [NeZero N] (g : ℕ → M) :
    ∑ x : ZMod N, g x.val = ∑ r ∈ Finset.range N, g r := by
  refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro x _ y _ h
    exact ZMod.val_injective N h
  · intro r hr
    exact ⟨(r : ZMod N), Finset.mem_univ _,
      ZMod.val_cast_of_lt (Finset.mem_range.mp hr)⟩
  · intro x _
    rfl

theorem Bmean_eq_mean_range (s : ℕ) :
    Bmean s = (1 / (2 * 3 ^ s : ℝ)) *
      ∑ r ∈ Finset.range (2 * 3 ^ s), Complex.normSq (F s r) := by
  unfold Bmean Bsum fZ
  rw [sum_zmod_val_eq_sum_range (2 * 3 ^ s) (fun r => Complex.normSq (F s r))]
  field_simp

theorem fZ_add_nat (s : ℕ) (x : ZMod (2 * 3 ^ s)) (h : ℕ) :
    fZ s (x + (h : ZMod (2 * 3 ^ s))) = F s (x.val + h) := by
  unfold fZ
  apply F_modEq
  have hcast : (((x + (h : ZMod (2 * 3 ^ s))).val : ℕ) : ZMod (2 * 3 ^ s))
      = ((x.val + h : ℕ) : ZMod (2 * 3 ^ s)) := by
    rw [ZMod.natCast_zmod_val]
    push_cast
    rw [ZMod.natCast_zmod_val]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

theorem autocorr_fZ_eq_sum_range (s h : ℕ) :
    autocorr (fZ s) (h : ℤ)
      = ∑ r ∈ Finset.range (2 * 3 ^ s),
          F s (r + h) * star (F s r) := by
  unfold autocorr
  rw [← sum_zmod_val_eq_sum_range (2 * 3 ^ s)
    (fun r => F s (r + h) * star (F s r))]
  apply Finset.sum_congr rfl
  intro x _
  have hcast : (((h : ℤ)) : ZMod (2 * 3 ^ s)) = (h : ZMod (2 * 3 ^ s)) := by
    push_cast
    ring
  rw [hcast, fZ_add_nat]
  rfl

theorem Az_fZ_eq_Aop (s r : ℕ) :
    Az (fZ s) (r : ZMod (2 * 3 ^ s)) = Aop (2 * 3 ^ s) (F s) r := by
  unfold Az Aop
  apply tsum_congr
  intro i
  congr 1
  unfold fZ
  apply F_modEq
  have hcast : ((((r : ZMod (2 * 3 ^ s)) - ((i : ZMod (2 * 3 ^ s)) + 1)).val : ℕ)
        : ZMod (2 * 3 ^ s))
      = (((r + 2 * 3 ^ s - (i + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s) : ℕ)
          : ZMod (2 * 3 ^ s)) := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_mod]
    have hle : (i + 1) % (2 * 3 ^ s) ≤ r + 2 * 3 ^ s := by
      have hlt := Nat.mod_lt (i + 1) (show 0 < 2 * 3 ^ s by positivity)
      omega
    rw [Nat.cast_sub hle]
    push_cast
    rw [ZMod.natCast_mod]
    have hN : (2 : ZMod (2 * 3 ^ s)) * (3 : ZMod (2 * 3 ^ s)) ^ s = 0 := by
      have h := ZMod.natCast_self (2 * 3 ^ s)
      push_cast at h
      exact h
    rw [hN]
    push_cast
    ring
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

theorem sum_range_normSq_Aop_triple (s : ℕ) :
    ∑ r ∈ Finset.range (2 * 3 ^ (s + 1)),
        Complex.normSq (Aop (2 * 3 ^ s) (F s) r)
      = 3 * ∑ r ∈ Finset.range (2 * 3 ^ s),
          Complex.normSq (Aop (2 * 3 ^ s) (F s) r) := by
  have hN : 2 * 3 ^ (s + 1) = 3 * (2 * 3 ^ s) := by
    rw [pow_succ']; ring
  rw [hN, sum_range_triple, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Aop_add_period]
  have h2 : Aop (2 * 3 ^ s) (F s) (r + 2 * (2 * 3 ^ s))
      = Aop (2 * 3 ^ s) (F s) r := by
    have he : r + 2 * (2 * 3 ^ s) = (r + 2 * 3 ^ s) + 2 * 3 ^ s := by ring
    rw [he, Aop_add_period, Aop_add_period]
  rw [h2]
  ring

theorem Bmean_succ_eq (s : ℕ) :
    Bmean (s + 1)
      = (1 / (2 * 3 ^ s : ℝ)) *
          ∑ r ∈ Finset.range (2 * 3 ^ s),
            Complex.normSq (Aop (2 * 3 ^ s) (F s) r) := by
  rw [Bmean_eq_mean_range]
  have hterm : ∀ r : ℕ, Complex.normSq (F (s + 1) r)
      = Complex.normSq (Aop (2 * 3 ^ s) (F s) r) := by
    intro r
    rw [F_succ, Complex.normSq_mul, normSq_gauss, one_mul]
  rw [Finset.sum_congr rfl (fun r _ => hterm r),
    sum_range_normSq_Aop_triple]
  have hN : (2 * 3 ^ (s + 1) : ℝ) = 3 * (2 * 3 ^ s) := by
    rw [pow_succ']; push_cast; ring
  rw [hN]
  field_simp

theorem sum_range_normSq_Aop_eq_sum_Az (s : ℕ) :
    ∑ r ∈ Finset.range (2 * 3 ^ s),
        Complex.normSq (Aop (2 * 3 ^ s) (F s) r)
      = ∑ x : ZMod (2 * 3 ^ s), Complex.normSq (Az (fZ s) x) := by
  rw [← sum_zmod_val_eq_sum_range (2 * 3 ^ s)
    (fun r => Complex.normSq (Aop (2 * 3 ^ s) (F s) r))]
  apply Finset.sum_congr rfl
  intro x _
  have h := Az_fZ_eq_Aop s x.val
  rw [ZMod.natCast_zmod_val] at h
  rw [← h]

theorem summable_Aop_terms_F (s r : ℕ) :
    Summable fun i : ℕ =>
      (alpha i : ℂ) * F s ((r + 2 * 3 ^ s - (i + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s)) := by
  apply Summable.of_norm_bounded summable_alpha
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (alpha_nonneg i)]
  calc alpha i * ‖F s ((r + 2 * 3 ^ s - (i + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))‖
      ≤ alpha i * 1 :=
        mul_le_mul_of_nonneg_left (norm_F_le_one s _) (alpha_nonneg i)
    _ = alpha i := mul_one _

/-- One-step recurrence for the averaging operator at level `s`:
`Aop (r+1) = (1/4) F s r + (3/4) Aop r`. -/
theorem Aop_succ_eq (s r : ℕ) :
    Aop (2 * 3 ^ s) (F s) (r + 1)
      = (1 / 4 : ℂ) * F s r + (3 / 4 : ℂ) * Aop (2 * 3 ^ s) (F s) r := by
  have hindex : ∀ i r : ℕ,
      F s ((r + 2 * 3 ^ s - (i + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))
        = F s (r + 2 * 3 ^ s * (i + 1) - (i + 1)) := by
    intro i r
    apply F_modEq
    have hcast : (((r + 2 * 3 ^ s - (i + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s) : ℕ)
          : ZMod (2 * 3 ^ s))
        = ((r + 2 * 3 ^ s * (i + 1) - (i + 1) : ℕ) : ZMod (2 * 3 ^ s)) := by
      rw [ZMod.natCast_mod]
      have hle1 : (i + 1) % (2 * 3 ^ s) ≤ r + 2 * 3 ^ s := by
        have hlt := Nat.mod_lt (i + 1) (show 0 < 2 * 3 ^ s by positivity)
        omega
      have hle2 : i + 1 ≤ r + 2 * 3 ^ s * (i + 1) := by
        have hpos : 1 ≤ 2 * 3 ^ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
        nlinarith [Nat.mul_le_mul_right (i + 1) hpos]
      rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
      push_cast
      rw [ZMod.natCast_mod]
      have hN : (2 : ZMod (2 * 3 ^ s)) * (3 : ZMod (2 * 3 ^ s)) ^ s = 0 := by
        have h := ZMod.natCast_self (2 * 3 ^ s)
        push_cast at h
        exact h
      have hN' : ((2 * 3 ^ s : ℕ) : ZMod (2 * 3 ^ s)) = 0 :=
        ZMod.natCast_self _
      push_cast
      linear_combination (1 - ((i : ZMod (2 * 3 ^ s)) + 1)) * hN
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hsplit := ((summable_Aop_terms_F s (r + 1)).sum_add_tsum_nat_add 1).symm
  simp only [Finset.range_one, Finset.sum_singleton] at hsplit
  conv_lhs =>
    unfold Aop
    rw [hsplit]
  have hzero : (alpha 0 : ℂ) *
        F s ((r + 1 + 2 * 3 ^ s - (0 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))
      = (1 / 4 : ℂ) * F s r := by
    rw [hindex 0 (r + 1)]
    have he : r + 1 + 2 * 3 ^ s * (0 + 1) - (0 + 1) = r + 2 * 3 ^ s := by omega
    rw [he, F_periodic]
    unfold alpha
    norm_num
  rw [hzero]
  congr 1
  unfold Aop
  rw [← Summable.tsum_mul_left (3 / 4 : ℂ) (summable_Aop_terms_F s r)]
  apply tsum_congr
  intro i
  rw [hindex (i + 1) (r + 1), hindex i r]
  have he : r + 1 + 2 * 3 ^ s * (i + 1 + 1) - (i + 1 + 1)
      = (r + 2 * 3 ^ s * (i + 1) - (i + 1)) + 2 * 3 ^ s := by
    have hpos : 1 ≤ 2 * 3 ^ s := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hle : i + 1 ≤ r + 2 * 3 ^ s * (i + 1) := by
      nlinarith [Nat.mul_le_mul_right (i + 1) hpos]
    have hexp : 2 * 3 ^ s * (i + 1 + 1)
        = 2 * 3 ^ s * (i + 1) + 2 * 3 ^ s := by ring
    rw [hexp]
    omega
  rw [he, F_periodic]
  unfold alpha
  push_cast
  ring

theorem exists_ne_zero_F (s : ℕ) :
    ∃ r : ℕ, r < 2 * 3 ^ s ∧ F s r ≠ 0 := by
  induction s with
  | zero =>
    refine ⟨0, by norm_num, ?_⟩
    intro h
    have hnorm := normSq_gauss 0 0
    rw [← F_zero, h] at hnorm
    simp at hnorm
  | succ s ih =>
    obtain ⟨r, hrlt, hrne⟩ := ih
    by_contra hcon
    push_neg at hcon
    have hAop : ∀ t : ℕ, t < 2 * 3 ^ (s + 1) →
        Aop (2 * 3 ^ s) (F s) t = 0 := by
      intro t ht
      have hF := hcon t ht
      rw [F_succ] at hF
      rcases mul_eq_zero.mp hF with hg | ha
      · have hnorm := normSq_gauss (s + 1) t
        rw [hg] at hnorm
        simp at hnorm
      · exact ha
    have hr1 : r + 1 < 2 * 3 ^ (s + 1) := by
      have hN : 2 * 3 ^ (s + 1) = 3 * (2 * 3 ^ s) := by
        rw [pow_succ']; ring
      omega
    have hrec := Aop_succ_eq s r
    rw [hAop (r + 1) hr1, hAop r (by
      have hN : 2 * 3 ^ (s + 1) = 3 * (2 * 3 ^ s) := by
        rw [pow_succ']; ring
      omega)] at hrec
    simp at hrec
    exact hrne hrec

theorem Bsum_fZ_pos (s : ℕ) : 0 < Bsum (fZ s) := by
  obtain ⟨r, hrlt, hrne⟩ := exists_ne_zero_F s
  unfold Bsum
  apply Finset.sum_pos' (fun x _ => Complex.normSq_nonneg _)
  refine ⟨(r : ZMod (2 * 3 ^ s)), Finset.mem_univ _, ?_⟩
  unfold fZ
  rw [ZMod.val_cast_of_lt hrlt]
  exact Complex.normSq_pos.mpr hrne

theorem Bmean_pos (s : ℕ) : 0 < Bmean s := by
  unfold Bmean
  apply div_pos (Bsum_fZ_pos s)
  positivity

theorem Corr_abs_le_one (s h : ℕ) : |Corr s h| ≤ 1 := by
  unfold Corr
  rw [abs_div, abs_of_pos (Bsum_fZ_pos s)]
  exact div_le_one_of_le₀ (abs_re_autocorr_le (fZ s) (h : ℤ))
    (le_of_lt (Bsum_fZ_pos s))


theorem star_omega : star omega = omega ^ 2 := by
  rw [Complex.star_def, omega_sq]
  apply Complex.ext <;> simp [omega_re, omega_im] <;> ring

theorem star_omega_sq : star (omega ^ 2) = omega := by
  rw [star_pow, star_omega, ← pow_mul]
  have h : omega ^ (2 * 2) = omega ^ 3 * omega := by ring
  rw [h, omega_cube, one_mul]

theorem one_add_omega_sq_add_omega_sq_sq :
    1 + omega ^ 2 + (omega ^ 2) ^ 2 = 0 := by
  have h : (omega ^ 2) ^ 2 = omega := by
    rw [← pow_mul]
    have h2 : omega ^ (2 * 2) = omega ^ 3 * omega := by ring
    rw [h2, omega_cube, one_mul]
  rw [h]
  have h3 := one_add_omega_add_omega_sq
  linear_combination h3

/-- Odd correlations vanish at levels `s >= 1`: the triple-shift
multiplier `cyc` kills the autocorrelation sum at odd shift. -/
theorem autocorr_fZ_odd (t h : ℕ) (hh : Odd h) :
    autocorr (fZ (t + 1)) (h : ℤ) = 0 := by
  rw [autocorr_fZ_eq_sum_range]
  have hN : 2 * 3 ^ (t + 1) = 3 * (2 * 3 ^ t) := by
    rw [pow_succ']; ring
  rw [hN, sum_range_triple (2 * 3 ^ t) (fun r => F (t + 1) (r + h) * star (F (t + 1) r))]
  apply Finset.sum_eq_zero
  intro r _
  set M := 2 * 3 ^ t with hM
  have hMeven : Even M := ⟨3 ^ t, by rw [hM]; ring⟩
  -- multiplier at shift M and 2M
  have hmult : ∀ a : ℕ, F (t + 1) (a + M) = cyc a * F (t + 1) a := by
    intro a
    rw [hM]
    exact F_multiplier_parity t a
  have hmult2 : ∀ a : ℕ, F (t + 1) (a + 2 * M) = (cyc a) ^ 2 * F (t + 1) a := by
    intro a
    have he : a + 2 * M = (a + M) + M := by ring
    rw [he, hmult, hmult, cyc_add_even hMeven]
    ring
  have htermM : F (t + 1) (r + M + h) * star (F (t + 1) (r + M))
      = (cyc (r + h) * star (cyc r)) *
          (F (t + 1) (r + h) * star (F (t + 1) r)) := by
    have e1 : r + M + h = (r + h) + M := by ring
    rw [e1, hmult, hmult, star_mul]
    ring
  have hterm2M : F (t + 1) (r + 2 * M + h) * star (F (t + 1) (r + 2 * M))
      = (cyc (r + h) * star (cyc r)) ^ 2 *
          (F (t + 1) (r + h) * star (F (t + 1) r)) := by
    have e1 : r + 2 * M + h = (r + h) + 2 * M := by ring
    rw [e1, hmult2, hmult2, star_mul, star_pow]
    ring
  rw [htermM, hterm2M]
  -- the factor u = cyc (r+h) * star (cyc r) is omega or omega^2
  have hu : cyc (r + h) * star (cyc r) = omega
      ∨ cyc (r + h) * star (cyc r) = omega ^ 2 := by
    rcases Nat.even_or_odd r with hr | hr
    · left
      have hne : ¬ Even (r + h) := by
        obtain ⟨a, ha⟩ := hr
        obtain ⟨b, hb⟩ := hh
        rintro ⟨c, hc⟩
        omega
      rw [cyc_of_not_even hne, cyc_of_even hr, star_omega, ← pow_add]
      have h2 : omega ^ (2 + 2) = omega ^ 3 * omega := by ring
      rw [h2, omega_cube, one_mul]
    · right
      have hne : ¬ Even r := by
        obtain ⟨a, ha⟩ := hr
        rintro ⟨c, hc⟩
        omega
      have hev : Even (r + h) := by
        obtain ⟨a, ha⟩ := hr
        obtain ⟨b, hb⟩ := hh
        exact ⟨a + b + 1, by omega⟩
      rw [cyc_of_even hev, cyc_of_not_even hne, star_omega_sq, ← pow_two]
  rcases hu with hu | hu
  · rw [hu]
    have h3 := one_add_omega_add_omega_sq
    linear_combination (F (t + 1) (r + h) * star (F (t + 1) r)) * h3
  · rw [hu]
    have h3 := one_add_omega_sq_add_omega_sq_sq
    linear_combination (F (t + 1) (r + h) * star (F (t + 1) r)) * h3

/-- The identification: for `s >= 1`, the actual ratio
`7 * Bmean (s+1) / Bmean s` equals the abstract series
`Eof (Corr s)` of stage 9. -/
theorem seven_mul_Bmean_succ_div_eq_Eof (t : ℕ) :
    7 * Bmean (t + 1 + 1) / Bmean (t + 1) = Eof (Corr (t + 1)) := by
  set s := t + 1 with hs
  have hBpos : 0 < Bsum (fZ s) := Bsum_fZ_pos s
  have hNpos : (0:ℝ) < 2 * 3 ^ s := by positivity
  -- series for sum |Az|^2
  have hseries := sum_normSq_Az_eq_series (fZ s)
  have hBmean_succ : Bmean (s + 1)
      = (1 / (2 * 3 ^ s : ℝ)) * ((1 / 7) * (Bsum (fZ s)
          + 2 * ∑' k : ℕ, (3 / 4 : ℝ) ^ (k + 1) *
              (autocorr (fZ s) ((k : ℤ) + 1)).re)) := by
    rw [Bmean_succ_eq, sum_range_normSq_Aop_eq_sum_Az, hseries]
  -- odd terms vanish: reduce to even shifts 2k+2
  have ha_summ : Summable fun m : ℕ =>
      (3 / 4 : ℝ) ^ m * (autocorr (fZ s) (m : ℤ)).re := by
    apply Summable.of_norm_bounded
      (Summable.mul_left (Bsum (fZ s))
        (summable_geometric_of_lt_one (r := (3 / 4 : ℝ))
          (by norm_num) (by norm_num)))
    intro m
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (by norm_num) m)]
    calc (3 / 4 : ℝ) ^ m * |(autocorr (fZ s) (m : ℤ)).re|
        ≤ (3 / 4 : ℝ) ^ m * Bsum (fZ s) :=
          mul_le_mul_of_nonneg_left (abs_re_autocorr_le _ _)
            (pow_nonneg (by norm_num) m)
      _ = Bsum (fZ s) * (3 / 4 : ℝ) ^ m := by ring
  have hodd_zero : ∀ k : ℕ,
      (3 / 4 : ℝ) ^ (2 * k + 1) * (autocorr (fZ s) ((2 * k + 1 : ℕ) : ℤ)).re
        = 0 := by
    intro k
    have h := autocorr_fZ_odd t (2 * k + 1) ⟨k, by ring⟩
    rw [← hs] at h
    rw [h]
    simp
  have heven_odd := tsum_even_add_odd
    (f := fun m : ℕ => (3 / 4 : ℝ) ^ m * (autocorr (fZ s) (m : ℤ)).re)
    (ha_summ.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ)))
    (by
      apply Summable.congr (summable_zero)
      intro k
      exact (hodd_zero k).symm)
  rw [tsum_congr (fun k => hodd_zero k), tsum_zero, add_zero] at heven_odd
  -- relate shifted series to even series
  have hshift : ∑' k : ℕ, (3 / 4 : ℝ) ^ (k + 1) *
        (autocorr (fZ s) ((k : ℤ) + 1)).re
      = ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 1) *
          (autocorr (fZ s) ((2 * k + 2 : ℕ) : ℤ)).re := by
    have h1 : ∑' m : ℕ, (3 / 4 : ℝ) ^ m * (autocorr (fZ s) (m : ℤ)).re
        = Bsum (fZ s) + ∑' k : ℕ, (3 / 4 : ℝ) ^ (k + 1) *
            (autocorr (fZ s) ((k : ℤ) + 1)).re := by
      have h := (ha_summ.sum_add_tsum_nat_add 1).symm
      simp only [Finset.range_one, Finset.sum_singleton] at h
      rw [h]
      congr 1
      simp [autocorr_zero]
    have h2 : ∑' j : ℕ, (3 / 4 : ℝ) ^ (2 * j) *
          (autocorr (fZ s) ((2 * j : ℕ) : ℤ)).re
        = Bsum (fZ s) + ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 1) *
            (autocorr (fZ s) ((2 * k + 2 : ℕ) : ℤ)).re := by
      have hsumm_even : Summable fun j : ℕ =>
          (3 / 4 : ℝ) ^ (2 * j) * (autocorr (fZ s) ((2 * j : ℕ) : ℤ)).re := by
        have hcomp := ha_summ.comp_injective
          (f := fun m : ℕ => (3 / 4 : ℝ) ^ m * (autocorr (fZ s) (m : ℤ)).re)
          (i := fun j : ℕ => 2 * j)
          (mul_right_injective₀ (two_ne_zero' ℕ))
        exact hcomp
      have h : ∑' j : ℕ, (3 / 4 : ℝ) ^ (2 * j) *
            (autocorr (fZ s) ((2 * j : ℕ) : ℤ)).re
          = (3 / 4 : ℝ) ^ (2 * 0) * (autocorr (fZ s) ((2 * 0 : ℕ) : ℤ)).re
            + ∑' k : ℕ, (3 / 4 : ℝ) ^ (2 * (k + 1)) *
                (autocorr (fZ s) ((2 * (k + 1) : ℕ) : ℤ)).re := by
        have h' := (hsumm_even.sum_add_tsum_nat_add 1).symm
        simp only [Finset.range_one, Finset.sum_singleton] at h'
        exact h'
      refine h.trans ?_
      have hterm0 : (3 / 4 : ℝ) ^ (2 * 0) *
            (autocorr (fZ s) ((2 * 0 : ℕ) : ℤ)).re = Bsum (fZ s) := by
        simp [autocorr_zero]
      have htsum_eq : ∑' k : ℕ, (3 / 4 : ℝ) ^ (2 * (k + 1)) *
            (autocorr (fZ s) ((2 * (k + 1) : ℕ) : ℤ)).re
          = ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 1) *
              (autocorr (fZ s) ((2 * k + 2 : ℕ) : ℤ)).re := by
        apply tsum_congr
        intro k
        have hpow : (3 / 4 : ℝ) ^ (2 * (k + 1)) = (9 / 16 : ℝ) ^ (k + 1) := by
          rw [pow_mul]
          norm_num
        have hidx : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [hpow, hidx]
      exact congrArg₂ (· + ·) hterm0 htsum_eq
    have hcombine : Bsum (fZ s) + ∑' k : ℕ, (3 / 4 : ℝ) ^ (k + 1) *
          (autocorr (fZ s) ((k : ℤ) + 1)).re
        = Bsum (fZ s) + ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 1) *
            (autocorr (fZ s) ((2 * k + 2 : ℕ) : ℤ)).re := by
      exact h1.symm.trans (heven_odd.symm.trans h2)
    exact add_left_cancel hcombine
  -- assemble ratio
  unfold Eof Corr
  rw [hBmean_succ, hshift,
    show Bmean s = Bsum (fZ s) / (2 * 3 ^ s) from rfl]
  have hCorr_series : ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 1) *
        ((autocorr (fZ s) ((2 * k + 2 : ℕ) : ℤ)).re / Bsum (fZ s))
      = (∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 1) *
          (autocorr (fZ s) ((2 * k + 2 : ℕ) : ℤ)).re) / Bsum (fZ s) := by
    rw [← tsum_div_const]
    apply tsum_congr
    intro k
    ring
  rw [hCorr_series]
  field_simp

/-- Consumer corollary: a head bound `|Corr (t+1) h| <= 1/20` for
`h = 2,4,6,8,10` would give the actual ratio bound
`7 * Bmean (t+2) / Bmean (t+1) <= 9/7`.  The head bound itself is
not proved here; it is the open step of n-3e40b701ef. -/
theorem seven_mul_Bmean_succ_div_le_of_head (t : ℕ)
    (hhead : ∀ k : ℕ, k < 5 → |Corr (t + 1) (2 * k + 2)| ≤ 1 / 20) :
    7 * Bmean (t + 1 + 1) / Bmean (t + 1) ≤ 9 / 7 := by
  rw [seven_mul_Bmean_succ_div_eq_Eof t]
  exact Eof_le_of_head (fun k => Corr_abs_le_one (t + 1) (2 * k + 2)) hhead


/-! ## Stage 11: small-level obstruction and twisted values -/

/-- `F 0` at even arguments is `omega`. -/
theorem F_zero_even (q : ℕ) : F 0 (2 * q) = omega := by
  rw [F_zero]
  unfold gauss
  norm_num
  exact exp_two_pow_div_three_even q

/-- `F 0` at odd arguments is `omega^2`. -/
theorem F_zero_odd (q : ℕ) : F 0 (2 * q + 1) = omega ^ 2 := by
  rw [F_zero]
  unfold gauss
  norm_num
  exact exp_two_pow_div_three_odd q

/-- Even-index alpha weights are geometric with ratio `9/16`. -/
theorem alpha_even_eq (k : ℕ) : alpha (2 * k) = (1 / 4) * (9 / 16 : ℝ) ^ k := by
  unfold alpha
  rw [pow_mul]
  norm_num

/-- Odd-index alpha weights are geometric with ratio `9/16`. -/
theorem alpha_odd_eq (k : ℕ) :
    alpha (2 * k + 1) = (3 / 16) * (9 / 16 : ℝ) ^ k := by
  unfold alpha
  rw [pow_succ, pow_mul]
  norm_num
  ring

theorem summable_alpha_even : Summable fun k : ℕ => alpha (2 * k) := by
  simp only [alpha_even_eq]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9 / 16)
    (by norm_num : (9 / 16 : ℝ) < 1)).mul_left (1 / 4)

theorem summable_alpha_odd : Summable fun k : ℕ => alpha (2 * k + 1) := by
  simp only [alpha_odd_eq]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9 / 16)
    (by norm_num : (9 / 16 : ℝ) < 1)).mul_left (3 / 16)

/-- Even-index alpha weights sum to `4/7`. -/
theorem tsum_alpha_even : ∑' k : ℕ, alpha (2 * k) = 4 / 7 := by
  rw [tsum_congr alpha_even_eq, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Odd-index alpha weights sum to `3/7`. -/
theorem tsum_alpha_odd : ∑' k : ℕ, alpha (2 * k + 1) = 3 / 7 := by
  rw [tsum_congr alpha_odd_eq, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem norm_F_zero (a : ℕ) : ‖F 0 a‖ = 1 := by
  have h := normSq_gauss 0 a
  rw [Complex.normSq_eq_norm_sq] at h
  show ‖gauss 0 a‖ = 1
  nlinarith [norm_nonneg (gauss 0 a)]

set_option maxHeartbeats 1600000 in
/-- The level-0 averaging operator at even `r`:
`(4/7) * omega^2 + (3/7) * omega`. -/
theorem Aop_two_F_zero_even (q : ℕ) :
    Aop 2 (F 0) (2 * q) = (4 / 7 : ℂ) * omega ^ 2 + (3 / 7 : ℂ) * omega := by
  have hF0 : F 0 0 = omega := by
    have h := F_zero_even 0
    norm_num at h
    exact h
  have hF1 : F 0 1 = omega ^ 2 := by
    have h := F_zero_odd 0
    norm_num at h
    exact h
  have heven : ∀ k : ℕ,
      (alpha (2 * k) : ℂ) * F 0 ((2 * q + 2 - (2 * k + 1) % 2) % 2)
        = (alpha (2 * k) : ℂ) * omega ^ 2 := by
    intro k
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    have hidx : (2 * q + 2 - 1) % 2 = 1 := by omega
    rw [hmod, hidx, hF1]
  have hodd : ∀ k : ℕ,
      (alpha (2 * k + 1) : ℂ) * F 0 ((2 * q + 2 - (2 * k + 1 + 1) % 2) % 2)
        = (alpha (2 * k + 1) : ℂ) * omega := by
    intro k
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hidx : (2 * q + 2 - 0) % 2 = 0 := by omega
    rw [hmod, hidx, hF0]
  have hsum_even : Summable fun k : ℕ =>
      (alpha (2 * k) : ℂ) * F 0 ((2 * q + 2 - (2 * k + 1) % 2) % 2) := by
    apply Summable.of_norm_bounded summable_alpha_even
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (alpha_nonneg _), norm_F_zero, mul_one]
  have hsum_odd : Summable fun k : ℕ =>
      (alpha (2 * k + 1) : ℂ) * F 0 ((2 * q + 2 - (2 * k + 1 + 1) % 2) % 2) := by
    apply Summable.of_norm_bounded summable_alpha_odd
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (alpha_nonneg _), norm_F_zero, mul_one]
  unfold Aop
  rw [← tsum_even_add_odd hsum_even hsum_odd, tsum_congr heven,
    tsum_congr hodd, tsum_mul_right, tsum_mul_right,
    ← Complex.ofReal_tsum,
    ← Complex.ofReal_tsum,
    tsum_alpha_even, tsum_alpha_odd]
  norm_num

set_option maxHeartbeats 1600000 in
/-- The level-0 averaging operator at odd `r`:
`(4/7) * omega + (3/7) * omega^2`. -/
theorem Aop_two_F_zero_odd (q : ℕ) :
    Aop 2 (F 0) (2 * q + 1) = (4 / 7 : ℂ) * omega + (3 / 7 : ℂ) * omega ^ 2 := by
  have hred : Aop 2 (F 0) (2 * q + 1) = Aop 2 (F 0) 1 := by
    induction q with
    | zero => norm_num
    | succ q ih =>
      have he : 2 * (q + 1) + 1 = (2 * q + 1) + 2 := by ring
      rw [he, Aop_add_period, ih]
  have hF0 : F 0 0 = omega := by
    have h := F_zero_even 0
    norm_num at h
    exact h
  have hF1 : F 0 1 = omega ^ 2 := by
    have h := F_zero_odd 0
    norm_num at h
    exact h
  have heven : ∀ k : ℕ,
      (alpha (2 * k) : ℂ) * F 0 ((1 + 2 - (2 * k + 1) % 2) % 2)
        = (alpha (2 * k) : ℂ) * omega := by
    intro k
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    have hidx : (1 + 2 - 1) % 2 = 0 := by omega
    rw [hmod, hidx, hF0]
  have hodd : ∀ k : ℕ,
      (alpha (2 * k + 1) : ℂ) * F 0 ((1 + 2 - (2 * k + 1 + 1) % 2) % 2)
        = (alpha (2 * k + 1) : ℂ) * omega ^ 2 := by
    intro k
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hidx : (1 + 2 - 0) % 2 = 1 := by omega
    rw [hmod, hidx, hF1]
  have hsum_even : Summable fun k : ℕ =>
      (alpha (2 * k) : ℂ) * F 0 ((1 + 2 - (2 * k + 1) % 2) % 2) := by
    apply Summable.of_norm_bounded summable_alpha_even
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (alpha_nonneg _), norm_F_zero, mul_one]
  have hsum_odd : Summable fun k : ℕ =>
      (alpha (2 * k + 1) : ℂ) * F 0 ((1 + 2 - (2 * k + 1 + 1) % 2) % 2) := by
    apply Summable.of_norm_bounded summable_alpha_odd
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (alpha_nonneg _), norm_F_zero, mul_one]
  rw [hred]
  unfold Aop
  rw [← tsum_even_add_odd hsum_even hsum_odd, tsum_congr heven,
    tsum_congr hodd, tsum_mul_right, tsum_mul_right,
    ← Complex.ofReal_tsum,
    ← Complex.ofReal_tsum,
    tsum_alpha_even, tsum_alpha_odd]
  norm_num

/-- `|F 1 r|^2 = 13/49` for every `r`. -/
theorem normSq_F_one_eq (r : ℕ) : Complex.normSq (F 1 r) = 13 / 49 := by
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [F_succ, Complex.normSq_mul, normSq_gauss, one_mul]
  rcases Nat.even_or_odd r with hr | hr
  · obtain ⟨q, hq⟩ := hr
    have he : r = 2 * q := by omega
    rw [he, show Aop (2 * 3 ^ 0) (F 0) (2 * q)
        = (4 / 7 : ℂ) * omega ^ 2 + (3 / 7 : ℂ) * omega from
        Aop_two_F_zero_even q]
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [omega_re, omega_im]
    have h2 : (omega ^ 2).re = -1 / 2 := by rw [omega_sq]
    have h3 : (omega ^ 2).im = -Real.sqrt 3 / 2 := by rw [omega_sq]
    rw [h2, h3]
    norm_num
    nlinarith [hsqrt]
  · obtain ⟨q, hq⟩ := hr
    rw [hq, show Aop (2 * 3 ^ 0) (F 0) (2 * q + 1)
        = (4 / 7 : ℂ) * omega + (3 / 7 : ℂ) * omega ^ 2 from
        Aop_two_F_zero_odd q]
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [omega_re, omega_im]
    have h2 : (omega ^ 2).re = -1 / 2 := by rw [omega_sq]
    have h3 : (omega ^ 2).im = -Real.sqrt 3 / 2 := by rw [omega_sq]
    rw [h2, h3]
    norm_num
    nlinarith [hsqrt]

/-- Shifting `F 1` by 2 multiplies by the parity factor `cyc r`. -/
theorem F_one_add_two (r : ℕ) : F 1 (r + 2) = cyc r * F 1 r := by
  have hgauss : gauss 1 (r + 2)
      = Complex.exp (2 * Real.pi * Complex.I * ((2 : ℝ) ^ r / 3)) * gauss 1 r := by
    have h := gauss_multiplier 0 r
    norm_num at h
    exact h
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((2 : ℝ) ^ r / 3))
      = cyc r := by
    rcases Nat.even_or_odd r with hr | hr
    · obtain ⟨q, hq⟩ := hr
      have he : r = 2 * q := by omega
      rw [he, exp_two_pow_div_three_even,
        show cyc (2 * q) = omega from cyc_of_even ⟨q, by ring⟩]
    · obtain ⟨q, hq⟩ := hr
      rw [hq, exp_two_pow_div_three_odd,
        show cyc (2 * q + 1) = omega ^ 2 from
          cyc_of_not_even (by rintro ⟨a, ha⟩; omega)]
  have hA : Aop (2 * 3 ^ 0) (F 0) (r + 2) = Aop (2 * 3 ^ 0) (F 0) r :=
    Aop_add_period _ _ _
  rw [F_succ, F_succ, hgauss, hexp, hA]
  ring

/-- Exact small-level obstruction: `Corr 1 2 = -1/2`.  Hence the
stage-10 head bound `|Corr s h| <= 1/20` cannot hold for all `s`;
numerically it first holds at `s = 7`. -/
theorem Corr_one_two : Corr 1 2 = -1 / 2 := by
  have hauto : autocorr (fZ 1) ((2 : ℕ) : ℤ) = -(39 / 49 : ℂ) := by
    rw [autocorr_fZ_eq_sum_range]
    have hterm : ∀ r : ℕ, F 1 (r + 2) * star (F 1 r)
        = cyc r * (13 / 49 : ℂ) := by
      intro r
      rw [F_one_add_two]
      have hmul : F 1 r * star (F 1 r) = (13 / 49 : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, normSq_F_one_eq]
        norm_num
      calc cyc r * F 1 r * star (F 1 r)
          = cyc r * (F 1 r * star (F 1 r)) := by ring
        _ = cyc r * (13 / 49 : ℂ) := by rw [hmul]
    rw [Finset.sum_congr rfl (fun r _ => hterm r), ← Finset.sum_mul]
    have hcyc : ∑ r ∈ Finset.range (2 * 3 ^ 1), cyc r = -3 := by
      have h0 : cyc 0 = omega := cyc_of_even ⟨0, rfl⟩
      have h1 : cyc 1 = omega ^ 2 := cyc_of_not_even (by decide)
      have h2 : cyc 2 = omega := cyc_of_even ⟨1, rfl⟩
      have h3v : cyc 3 = omega ^ 2 := cyc_of_not_even (by decide)
      have h4 : cyc 4 = omega := cyc_of_even ⟨2, rfl⟩
      have h5 : cyc 5 = omega ^ 2 := cyc_of_not_even (by decide)
      norm_num [Finset.sum_range_succ, h0, h1, h2, h3v, h4, h5]
      have h3 := one_add_omega_add_omega_sq
      linear_combination 3 * h3
    rw [hcyc]
    norm_num
  have hB : Bsum (fZ 1) = 78 / 49 := by
    unfold Bsum fZ
    rw [sum_zmod_val_eq_sum_range (2 * 3 ^ 1)
      (fun r => Complex.normSq (F 1 r))]
    rw [Finset.sum_congr rfl (fun r _ => normSq_F_one_eq r)]
    norm_num [Finset.sum_const, Finset.card_range]
  unfold Corr
  rw [hauto, hB]
  norm_num

/-- The head bound of stage 10 fails at level `s = 1`. -/
theorem not_head_bound_one :
    ¬ ∀ k : ℕ, k < 5 → |Corr 1 (2 * k + 2)| ≤ 1 / 20 := by
  intro hhead
  have h := hhead 0 (by norm_num)
  norm_num at h
  rw [Corr_one_two] at h
  norm_num at h

/-- jackrichardson's twisted value `t_{s+1}(h,c)` (n-3e40b701ef):
normalized mean of `exp(2 pi i c 2^r / 3^(s+1)) F s (r+h) conj (F s r)`. -/
noncomputable def Twist (s h c : ℕ) : ℂ :=
  (∑ r ∈ Finset.range (2 * 3 ^ s),
      Complex.exp (2 * Real.pi * Complex.I
        * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) : ℝ) : ℂ))
      * (F s (r + h) * star (F s r)))
    / (Bsum (fZ s) : ℂ)

theorem norm_exp_two_pi_I_mul (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have he : 2 * Real.pi * Complex.I * (x : ℂ)
      = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Shifted mass over one period equals total mass. -/
theorem sum_range_normSq_F_shift (s h : ℕ) :
    ∑ r ∈ Finset.range (2 * 3 ^ s), Complex.normSq (F s (r + h))
      = Bsum (fZ s) := by
  have hshift : ∑ x : ZMod (2 * 3 ^ s),
        Complex.normSq (fZ s (x + (h : ZMod (2 * 3 ^ s))))
      = Bsum (fZ s) := by
    unfold Bsum
    exact Fintype.sum_equiv (Equiv.addRight (h : ZMod (2 * 3 ^ s)))
      (fun x => Complex.normSq (fZ s (x + (h : ZMod (2 * 3 ^ s)))))
      (fun x => Complex.normSq (fZ s x)) (fun x => rfl)
  rw [← hshift, ← sum_zmod_val_eq_sum_range (2 * 3 ^ s)
    (fun r => Complex.normSq (F s (r + h)))]
  apply Finset.sum_congr rfl
  intro x _
  rw [fZ_add_nat]

/-- Twisted values are contractions: `‖Twist s h c‖ <= 1`. -/
theorem norm_Twist_le_one (s h c : ℕ) : ‖Twist s h c‖ ≤ 1 := by
  have hBpos : 0 < Bsum (fZ s) := Bsum_fZ_pos s
  have hsum : ‖∑ r ∈ Finset.range (2 * 3 ^ s),
        Complex.exp (2 * Real.pi * Complex.I
          * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) : ℝ) : ℂ))
        * (F s (r + h) * star (F s r))‖ ≤ Bsum (fZ s) := by
    calc ‖∑ r ∈ Finset.range (2 * 3 ^ s),
            Complex.exp (2 * Real.pi * Complex.I
              * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) : ℝ) : ℂ))
            * (F s (r + h) * star (F s r))‖
        ≤ ∑ r ∈ Finset.range (2 * 3 ^ s), ‖F s (r + h)‖ * ‖F s r‖ := by
          refine le_trans (norm_sum_le _ _) ?_
          apply Finset.sum_le_sum
          intro r _
          rw [norm_mul, norm_mul, norm_star, norm_exp_two_pi_I_mul, one_mul]
      _ ≤ ∑ r ∈ Finset.range (2 * 3 ^ s),
            (‖F s (r + h)‖ ^ 2 + ‖F s r‖ ^ 2) / 2 := by
          apply Finset.sum_le_sum
          intro r _
          have h2 := two_mul_le_add_sq ‖F s (r + h)‖ ‖F s r‖
          linarith
      _ = Bsum (fZ s) := by
          have hdiv : ∑ r ∈ Finset.range (2 * 3 ^ s),
                (‖F s (r + h)‖ ^ 2 + ‖F s r‖ ^ 2) / 2
              = (1 / 2) * ∑ r ∈ Finset.range (2 * 3 ^ s),
                  (‖F s (r + h)‖ ^ 2 + ‖F s r‖ ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            ring
          rw [hdiv, Finset.sum_add_distrib]
          have e1 : ∑ r ∈ Finset.range (2 * 3 ^ s), ‖F s (r + h)‖ ^ 2
              = Bsum (fZ s) := by
            rw [← sum_range_normSq_F_shift s h]
            apply Finset.sum_congr rfl
            intro r _
            rw [Complex.normSq_eq_norm_sq]
          have e2 : ∑ r ∈ Finset.range (2 * 3 ^ s), ‖F s r‖ ^ 2
              = Bsum (fZ s) := by
            have h0 := sum_range_normSq_F_shift s 0
            simp only [add_zero] at h0
            rw [← h0]
            apply Finset.sum_congr rfl
            intro r _
            rw [Complex.normSq_eq_norm_sq]
          rw [e1, e2]
          ring
  unfold Twist
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBpos]
  exact div_le_one_of_le₀ hsum (le_of_lt hBpos)

/-- At twist `c = 0`, the real part of `Twist` is `Corr`. -/
theorem Twist_zero_re (s h : ℕ) : (Twist s h 0).re = Corr s h := by
  unfold Twist Corr
  have hsum : (∑ r ∈ Finset.range (2 * 3 ^ s),
        Complex.exp (2 * Real.pi * Complex.I
          * ((((0 : ℕ) : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) : ℝ) : ℂ))
        * (F s (r + h) * star (F s r)))
      = autocorr (fZ s) (h : ℤ) := by
    rw [autocorr_fZ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro r _
    simp
  rw [hsum]
  simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [ne_of_gt (Bsum_fZ_pos s)]
  rw [Complex.normSq_ofReal]
  ring

/-- Parity exponent: `1` at even `r`, `2` at odd `r`. -/
def parExp (r : ℕ) : ℕ := if Even r then 1 else 2

theorem parExp_add_even {r m : ℕ} (hm : Even m) : parExp (r + m) = parExp r := by
  unfold parExp
  by_cases hr : Even r
  · rw [if_pos hr, if_pos (hr.add hm)]
  · rw [if_neg hr, if_neg (fun h => hr (by
      obtain ⟨a, ha⟩ := h
      obtain ⟨b, hb⟩ := hm
      exact ⟨a - b, by omega⟩))]

theorem omega_pow_mod (n : ℕ) : omega ^ n = omega ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, omega_cube, one_pow, one_mul]

/-- The twist phase at shift `M = 2 * 3^t` picks up `omega^(c * parExp r)`. -/
theorem twist_phase_shift (t c r : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I
        * (((c : ℝ) * (2 : ℝ) ^ (r + 2 * 3 ^ t) / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ))
      = omega ^ (c * parExp r)
        * Complex.exp (2 * Real.pi * Complex.I
            * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ)) := by
  obtain ⟨k, hk⟩ := two_pow_exists t
  have hbase : Complex.exp (2 * Real.pi * Complex.I
        * (((c : ℝ) * (2 : ℝ) ^ r / 3 : ℝ) : ℂ))
      = omega ^ (c * parExp r) := by
    have harg : 2 * Real.pi * Complex.I
          * (((c : ℝ) * (2 : ℝ) ^ r / 3 : ℝ) : ℂ)
        = c * (2 * Real.pi * Complex.I * ((2 : ℝ) ^ r / 3)) := by
      push_cast
      ring
    rw [harg, Complex.exp_nat_mul]
    rcases Nat.even_or_odd r with hr | hr
    · obtain ⟨q, hq⟩ := hr
      have he : r = 2 * q := by omega
      rw [he, exp_two_pow_div_three_even,
        show parExp (2 * q) = 1 from if_pos ⟨q, by ring⟩, mul_one]
    · obtain ⟨q, hq⟩ := hr
      have hne : ¬ Even r := by rintro ⟨a, ha⟩; omega
      rw [hq, exp_two_pow_div_three_odd, ← pow_mul,
        show parExp (2 * q + 1) = 2 from
          if_neg (by rintro ⟨a, ha⟩; omega), mul_comm]
  have hreal : (c : ℝ) * (2 : ℝ) ^ (r + 2 * 3 ^ t) / (3 : ℝ) ^ (t + 1 + 1)
      = (c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1)
        + (c : ℝ) * (2 : ℝ) ^ r / 3
        + (c * 2 ^ r * k : ℕ) := by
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
    rw [h2]
    have h3 : (3 : ℝ) ^ (t + 1 + 1) = 3 * (3 : ℝ) ^ (t + 1) := by
      rw [pow_succ]; ring
    have h3b : (3 : ℝ) ^ (t + 2) = 3 * (3 : ℝ) ^ (t + 1) := by
      rw [pow_succ]; ring
    rw [h3]
    have hne : (3 : ℝ) ^ (t + 1) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have harg : 2 * Real.pi * Complex.I
        * (((c : ℝ) * (2 : ℝ) ^ (r + 2 * 3 ^ t) / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ)
      = 2 * Real.pi * Complex.I
          * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ)
        + 2 * Real.pi * Complex.I * (((c : ℝ) * (2 : ℝ) ^ r / 3 : ℝ) : ℂ)
        + ((c * 2 ^ r * k : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
    have hrealc : (((c : ℝ) * (2 : ℝ) ^ (r + 2 * 3 ^ t)
          / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ)
        = ((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1) : ℝ)
          + ((c : ℝ) * (2 : ℝ) ^ r / 3 : ℝ)
          + (c * 2 ^ r * k : ℕ) := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hreal
    push_cast at hrealc
    push_cast
    linear_combination (2 * Real.pi * Complex.I) * hrealc
  rw [harg, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, hbase]
  ring

/-- One triple-lift step multiplies the twist summand by
`omega ^ ((c + h % 2) * parExp r)`. -/
theorem twist_term_shift (t h c r : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I
        * (((c : ℝ) * (2 : ℝ) ^ (r + 2 * 3 ^ t) / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ))
      * (F (t + 1) (r + 2 * 3 ^ t + h) * star (F (t + 1) (r + 2 * 3 ^ t)))
    = omega ^ ((c + h % 2) * parExp r)
      * (Complex.exp (2 * Real.pi * Complex.I
            * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ))
          * (F (t + 1) (r + h) * star (F (t + 1) r))) := by
  set M := 2 * 3 ^ t with hM
  have hMeven : Even M := ⟨3 ^ t, by rw [hM]; ring⟩
  have hmult : ∀ a : ℕ, F (t + 1) (a + M) = cyc a * F (t + 1) a := by
    intro a
    rw [hM]
    exact F_multiplier_parity t a
  have hFfactor : F (t + 1) (r + M + h) * star (F (t + 1) (r + M))
      = (cyc (r + h) * star (cyc r))
        * (F (t + 1) (r + h) * star (F (t + 1) r)) := by
    have e1 : r + M + h = (r + h) + M := by ring
    rw [e1, hmult, hmult, star_mul]
    ring
  have hcyc : cyc (r + h) * star (cyc r) = omega ^ ((h % 2) * parExp r) := by
    rcases Nat.even_or_odd h with hh | hh
    · have hmod : h % 2 = 0 := Nat.even_iff.mp hh
      rw [hmod]
      simp only [zero_mul, pow_zero]
      rw [cyc_add_even hh, Complex.star_def, Complex.mul_conj, normSq_cyc]
      norm_num
    · have hmod : h % 2 = 1 := Nat.odd_iff.mp hh
      rw [hmod, one_mul]
      rcases Nat.even_or_odd r with hr | hr
      · have hne : ¬ Even (r + h) := by
          obtain ⟨a, ha⟩ := hr
          obtain ⟨b, hb⟩ := hh
          rintro ⟨d, hd⟩
          omega
        unfold parExp
        rw [if_pos hr, pow_one, cyc_of_not_even hne, cyc_of_even hr,
          star_omega, ← pow_add]
        have h2 : omega ^ (2 + 2) = omega ^ 3 * omega := by ring
        rw [h2, omega_cube, one_mul]
      · obtain ⟨a, ha⟩ := hr
        obtain ⟨b, hb⟩ := hh
        have hne : ¬ Even r := by rintro ⟨d, hd⟩; omega
        have hev : Even (r + h) := ⟨a + b + 1, by omega⟩
        unfold parExp
        rw [if_neg hne, cyc_of_even hev, cyc_of_not_even hne, star_omega_sq,
          ← pow_two]
  have hphase := twist_phase_shift t c r
  rw [hM]
  rw [hphase, hFfactor, hcyc]
  have hexp : omega ^ ((c + h % 2) * parExp r)
      = omega ^ (c * parExp r) * omega ^ (h % 2 * parExp r) := by
    rw [add_mul, pow_add]
  rw [hexp]
  ring

/-- Vanishing criterion for twisted values (n-3e40b701ef section 1):
at level `t + 1`, `Twist (t+1) h c = 0` unless `3 ∣ c + h % 2`,
i.e. unless `c + 2^h - 1 = 0 mod 3`. -/
theorem Twist_eq_zero_of_not_dvd (t h c : ℕ) (hc : ¬ 3 ∣ c + h % 2) :
    Twist (t + 1) h c = 0 := by
  unfold Twist
  have hsum : (∑ r ∈ Finset.range (2 * 3 ^ (t + 1)),
        Complex.exp (2 * Real.pi * Complex.I
          * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ))
        * (F (t + 1) (r + h) * star (F (t + 1) r))) = 0 := by
    have hN : 2 * 3 ^ (t + 1) = 3 * (2 * 3 ^ t) := by
      rw [pow_succ']; ring
    rw [hN, sum_range_triple (2 * 3 ^ t)
      (fun r => Complex.exp (2 * Real.pi * Complex.I
          * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ))
        * (F (t + 1) (r + h) * star (F (t + 1) r)))]
    apply Finset.sum_eq_zero
    intro r _
    set M := 2 * 3 ^ t with hM
    have hMeven : Even M := ⟨3 ^ t, by rw [hM]; ring⟩
    set zeta := omega ^ ((c + h % 2) * parExp r) with hzeta
    have htermM := twist_term_shift t h c r
    have hterm2M : Complex.exp (2 * Real.pi * Complex.I
            * (((c : ℝ) * (2 : ℝ) ^ (r + 2 * M) / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ))
          * (F (t + 1) (r + 2 * M + h) * star (F (t + 1) (r + 2 * M)))
        = zeta ^ 2
          * (Complex.exp (2 * Real.pi * Complex.I
                * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ))
              * (F (t + 1) (r + h) * star (F (t + 1) r))) := by
      have e1 : r + 2 * M = (r + M) + M := by ring
      have hstep := twist_term_shift t h c (r + M)
      rw [hM] at hstep
      rw [parExp_add_even hMeven] at hstep
      have e2 : r + M + M = r + 2 * M := by ring
      rw [e2] at hstep
      rw [hstep, htermM]
      rw [hzeta]
      ring
    rw [htermM, hterm2M, ← hzeta]
    have hzeta_cases : zeta = omega ∨ zeta = omega ^ 2 := by
      have hpar : parExp r = 1 ∨ parExp r = 2 := by
        unfold parExp
        by_cases hr : Even r
        · exact Or.inl (if_pos hr)
        · exact Or.inr (if_neg hr)
      have hmod : ((c + h % 2) * parExp r) % 3 = 1
          ∨ ((c + h % 2) * parExp r) % 3 = 2 := by
        rcases hpar with hp | hp <;> rw [hp]
        · have h1 : (c + h % 2) % 3 ≠ 0 := by
            intro h0
            exact hc (Nat.dvd_of_mod_eq_zero h0)
          omega
        · have h1 : (c + h % 2) % 3 ≠ 0 := by
            intro h0
            exact hc (Nat.dvd_of_mod_eq_zero h0)
          omega
      rw [hzeta, omega_pow_mod]
      rcases hmod with hm | hm
      · exact Or.inl (by rw [hm, pow_one])
      · exact Or.inr (by rw [hm])
    rcases hzeta_cases with hz | hz
    · rw [hz]
      have h3 := one_add_omega_add_omega_sq
      linear_combination
        (Complex.exp (2 * Real.pi * Complex.I
            * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ))
          * (F (t + 1) (r + h) * star (F (t + 1) r))) * h3
    · rw [hz]
      have h3 := one_add_omega_sq_add_omega_sq_sq
      linear_combination
        (Complex.exp (2 * Real.pi * Complex.I
            * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (t + 1 + 1) : ℝ) : ℂ))
          * (F (t + 1) (r + h) * star (F (t + 1) r))) * h3
  rw [hsum, zero_div]

/-! ### Dyadic-orbit recursion (stage 12)

Formalization of jackrichardson's section 1 recursion in
n-3e40b701ef, in the encoding `F s = f_{s+1}`: for even `h`,
`Corr (s+1) h = (Bmean s / Bmean (s+1)) * sum_{i,j} alpha_i alpha_j
TwistZ s (h + j - i) (2^(j+1) * ((2^h - 1) / 3))` (real part), where
`TwistZ` is the twisted value at integer shift.  Also the
sparse-parity vanishing: at level `s >= 1` only one parity class of
`(i, j)` contributes, of total alpha-weight `12/49` (or `25/49` when
`6 ∣ h`).  The uniform orbit-sum bound `S_s(h) <= 1/20` (the
corrected threshold) remains open; neither callback is discharged
and Collatz is not proved. -/

/-- Twist phase `exp (2*pi*i * c * 2^r / 3^(s+1))`. -/
noncomputable def phase (s c r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I
    * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) : ℝ) : ℂ))

theorem norm_phase (s c r : ℕ) : ‖phase s c r‖ = 1 :=
  norm_exp_two_pi_I_mul _

/-- The phase has period `2 * 3^s` in `r`. -/
theorem phase_add_period (s c r : ℕ) :
    phase s c (r + 2 * 3 ^ s) = phase s c r := by
  obtain ⟨u, hu⟩ := three_pow_dvd s
  have ha : (2 : ℕ) ^ (2 * 3 ^ s) = 1 + 3 ^ (s + 1) * u := by
    have h1 : 1 ≤ 2 ^ (2 * 3 ^ s) := Nat.one_le_two_pow
    omega
  unfold phase
  have harg : 2 * Real.pi * Complex.I
        * (((c : ℝ) * (2 : ℝ) ^ (r + 2 * 3 ^ s) / (3 : ℝ) ^ (s + 1) : ℝ) : ℂ)
      = 2 * Real.pi * Complex.I
          * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) : ℝ) : ℂ)
        + ((c * 2 ^ r * u : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
    have h2 : (2 : ℝ) ^ (r + 2 * 3 ^ s)
        = (2 : ℝ) ^ r + (2 : ℝ) ^ r * (3 : ℝ) ^ (s + 1) * u := by
      rw [pow_add]
      have hac : ((2 : ℕ) ^ (2 * 3 ^ s) : ℝ)
          = 1 + (3 : ℝ) ^ (s + 1) * u := by
        exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) ha
      have hpow : (2 : ℝ) ^ (2 * 3 ^ s) = ((2 : ℕ) ^ (2 * 3 ^ s) : ℝ) := by
        push_cast; ring
      rw [hpow, hac]; ring
    have hreal : (c : ℝ) * (2 : ℝ) ^ (r + 2 * 3 ^ s) / (3 : ℝ) ^ (s + 1)
        = (c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) + c * (2 : ℝ) ^ r * u := by
      rw [h2]
      have hne : (3 : ℝ) ^ (s + 1) ≠ 0 := by positivity
      field_simp
    have hrealc : (((c : ℝ) * (2 : ℝ) ^ (r + 2 * 3 ^ s)
          / (3 : ℝ) ^ (s + 1) : ℝ) : ℂ)
        = ((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) : ℝ)
          + c * (2 : ℝ) ^ r * u := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hreal
    push_cast at hrealc
    push_cast
    linear_combination (2 * Real.pi * Complex.I) * hrealc
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Shifting `r` by `j + 1` multiplies the twist by `2^(j+1)`. -/
theorem phase_shift (s K r j : ℕ) :
    phase s K (r + (j + 1)) = phase s (2 ^ (j + 1) * K) r := by
  unfold phase
  congr 1
  congr 1
  have hreal : (K : ℝ) * (2 : ℝ) ^ (r + (j + 1)) / (3 : ℝ) ^ (s + 1)
      = ((2 ^ (j + 1) * K : ℕ) : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) := by
    rw [pow_add]
    push_cast
    ring
  exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hreal

/-- jackrichardson's twisted value at integer shift `d`:
`t_{s+1}(d, c)` in n-3e40b701ef, with the shift read mod `2 * 3^s`. -/
noncomputable def TwistZ (s : ℕ) (d : ℤ) (c : ℕ) : ℂ :=
  (∑ r ∈ Finset.range (2 * 3 ^ s),
      phase s c r
        * (F s (r + (d % ((2 * 3 ^ s : ℕ) : ℤ)).toNat) * star (F s r)))
    / (Bsum (fZ s) : ℂ)

/-- At natural shift, `TwistZ` is the stage-11 `Twist`. -/
theorem TwistZ_natCast (s h c : ℕ) : TwistZ s (h : ℤ) c = Twist s h c := by
  unfold TwistZ Twist phase
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  congr 2
  apply F_modEq
  have h1 : (((h : ℤ) % ((2 * 3 ^ s : ℕ) : ℤ)).toNat)
      = h % (2 * 3 ^ s) := by omega
  rw [h1]
  exact Nat.ModEq.add_left r (Nat.mod_modEq h (2 * 3 ^ s))

/-- Twisted values at integer shift are contractions. -/
theorem norm_TwistZ_le_one (s : ℕ) (d : ℤ) (c : ℕ) :
    ‖TwistZ s d c‖ ≤ 1 := by
  set a := (d % ((2 * 3 ^ s : ℕ) : ℤ)).toNat with ha
  have hBpos : 0 < Bsum (fZ s) := Bsum_fZ_pos s
  have hsum : ‖∑ r ∈ Finset.range (2 * 3 ^ s),
        phase s c r * (F s (r + a) * star (F s r))‖ ≤ Bsum (fZ s) := by
    calc ‖∑ r ∈ Finset.range (2 * 3 ^ s),
            phase s c r * (F s (r + a) * star (F s r))‖
        ≤ ∑ r ∈ Finset.range (2 * 3 ^ s), ‖F s (r + a)‖ * ‖F s r‖ := by
          refine le_trans (norm_sum_le _ _) ?_
          apply Finset.sum_le_sum
          intro r _
          rw [norm_mul, norm_mul, norm_star, norm_phase, one_mul]
      _ ≤ ∑ r ∈ Finset.range (2 * 3 ^ s),
            (‖F s (r + a)‖ ^ 2 + ‖F s r‖ ^ 2) / 2 := by
          apply Finset.sum_le_sum
          intro r _
          have h2 := two_mul_le_add_sq ‖F s (r + a)‖ ‖F s r‖
          linarith
      _ = Bsum (fZ s) := by
          have hdiv : ∑ r ∈ Finset.range (2 * 3 ^ s),
                (‖F s (r + a)‖ ^ 2 + ‖F s r‖ ^ 2) / 2
              = (1 / 2) * ∑ r ∈ Finset.range (2 * 3 ^ s),
                  (‖F s (r + a)‖ ^ 2 + ‖F s r‖ ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            ring
          rw [hdiv, Finset.sum_add_distrib]
          have e1 : ∑ r ∈ Finset.range (2 * 3 ^ s), ‖F s (r + a)‖ ^ 2
              = Bsum (fZ s) := by
            rw [← sum_range_normSq_F_shift s a]
            apply Finset.sum_congr rfl
            intro r _
            rw [Complex.normSq_eq_norm_sq]
          have e2 : ∑ r ∈ Finset.range (2 * 3 ^ s), ‖F s r‖ ^ 2
              = Bsum (fZ s) := by
            have h0 := sum_range_normSq_F_shift s 0
            simp only [add_zero] at h0
            rw [← h0]
            apply Finset.sum_congr rfl
            intro r _
            rw [Complex.normSq_eq_norm_sq]
          rw [e1, e2]
          ring
  unfold TwistZ
  rw [← ha, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hBpos]
  exact div_le_one_of_le₀ hsum (le_of_lt hBpos)

/-- Vanishing criterion at integer shift: at level `t + 1`,
`TwistZ (t+1) d c = 0` unless `3 ∣ c + (d % 2).toNat`, i.e. unless
`c + 2^d - 1 = 0 mod 3` (n-3e40b701ef section 1). -/
theorem TwistZ_eq_zero_of_not_dvd (t : ℕ) (d : ℤ) (c : ℕ)
    (hc : ¬ 3 ∣ c + (d % 2).toNat) : TwistZ (t + 1) d c = 0 := by
  set a := (d % ((2 * 3 ^ (t + 1) : ℕ) : ℤ)).toNat with ha
  have hTwist : TwistZ (t + 1) d c = Twist (t + 1) a c := by
    unfold TwistZ Twist phase
    rw [← ha]
  rw [hTwist]
  apply Twist_eq_zero_of_not_dvd
  intro hdvd
  apply hc
  have hpar : a % 2 = (d % 2).toNat := by
    have hmodEq : (d % ((2 * 3 ^ (t + 1) : ℕ) : ℤ)) ≡ d [ZMOD 2] :=
      (Int.mod_modEq d _).of_dvd (by
        refine ⟨(3 ^ (t + 1) : ℤ), ?_⟩
        push_cast
        ring)
    have h2 : (d % ((2 * 3 ^ (t + 1) : ℕ) : ℤ)) % 2 = d % 2 := hmodEq
    have hnn : 0 ≤ d % ((2 * 3 ^ (t + 1) : ℕ) : ℤ) :=
      Int.emod_nonneg _ (by positivity)
    omega
  rwa [hpar] at hdvd

/-- Shifting a periodic summand over one period. -/
theorem sum_range_shift_periodic {N : ℕ} (g : ℕ → ℂ)
    (hg : ∀ r, g (r + N) = g r) (a : ℕ) :
    ∑ r ∈ Finset.range N, g (r + a) = ∑ r ∈ Finset.range N, g r := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep : ∑ r ∈ Finset.range N, g (r + (a + 1))
        = ∑ r ∈ Finset.range N, g (r + a) := by
      have h1 := Finset.sum_range_succ' (fun r => g (r + a)) N
      have h2 := Finset.sum_range_succ (fun r => g (r + a)) N
      have hgN : g (N + a) = g a := by
        have h := hg a
        rwa [add_comm a N] at h
      rw [hgN] at h2
      have heq : ∀ r : ℕ, g (r + 1 + a) = g (r + (a + 1)) := fun r => by
        congr 1; ring
      rw [Finset.sum_congr rfl (fun r _ => heq r)] at h1
      simp only [zero_add] at h1
      linear_combination h2 - h1
    rw [hstep, ih]

/-- The shifted `Aop` index, read at integer shift `h + j - i`. -/
theorem F_shift_index (s r h i j : ℕ) :
    F s ((r + (j + 1) + h + 2 * 3 ^ s - (i + 1) % (2 * 3 ^ s))
        % (2 * 3 ^ s))
      = F s (r + (((h : ℤ) + j - i) % ((2 * 3 ^ s : ℕ) : ℤ)).toNat) := by
  apply F_modEq
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [ZMod.natCast_mod]
  have hNpos : 0 < 2 * 3 ^ s := by positivity
  have hle : (i + 1) % (2 * 3 ^ s)
      ≤ r + (j + 1) + h + 2 * 3 ^ s := by
    have hlt := Nat.mod_lt (i + 1) hNpos
    omega
  rw [Nat.cast_sub hle]
  have hto : ((((h : ℤ) + j - i)
        % ((2 * 3 ^ s : ℕ) : ℤ) : ℤ) : ZMod (2 * 3 ^ s))
      = (((h : ℤ) + j - i : ℤ) : ZMod (2 * 3 ^ s)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.mod_modEq _ _)
  push_cast
  push_cast at hto
  rw [ZMod.natCast_mod,
    ZMod.natCast_toNat _ (Int.emod_nonneg _ (by positivity)), hto]
  have hN0 : ((2 * 3 ^ s : ℕ) : ZMod (2 * 3 ^ s)) = 0 :=
    ZMod.natCast_self _
  push_cast at hN0
  rw [hN0]
  push_cast
  ring

/-- The conjugate `Aop` index after shifting by `j + 1` is `r`. -/
theorem F_shift_index_self (s r j : ℕ) :
    F s ((r + (j + 1) + 2 * 3 ^ s - (j + 1) % (2 * 3 ^ s))
        % (2 * 3 ^ s))
      = F s r := by
  apply F_modEq
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [ZMod.natCast_mod]
  have hNpos : 0 < 2 * 3 ^ s := by positivity
  have hle : (j + 1) % (2 * 3 ^ s) ≤ r + (j + 1) + 2 * 3 ^ s := by
    have hlt := Nat.mod_lt (j + 1) hNpos
    omega
  rw [Nat.cast_sub hle]
  push_cast
  rw [ZMod.natCast_mod]
  have hN0 : ((2 * 3 ^ s : ℕ) : ZMod (2 * 3 ^ s)) = 0 :=
    ZMod.natCast_self _
  push_cast at hN0
  rw [hN0]
  push_cast
  ring

/-- Inner orbit sum: expanding both `Aop` factors and shifting the
period sum by `j + 1` produces the dyadic twist `2^(j+1) * K`. -/
theorem orbit_inner_sum (s h i j : ℕ) :
    ∑ r ∈ Finset.range (2 * 3 ^ s),
        phase s ((2 ^ h - 1) / 3) r
          * (((alpha i : ℂ)
              * F s ((r + h + 2 * 3 ^ s - (i + 1) % (2 * 3 ^ s))
                  % (2 * 3 ^ s)))
            * ((alpha j : ℂ)
              * star (F s ((r + 2 * 3 ^ s - (j + 1) % (2 * 3 ^ s))
                  % (2 * 3 ^ s)))))
      = ((alpha i * alpha j : ℝ) : ℂ)
          * ((Bsum (fZ s) : ℂ)
            * TwistZ s ((h : ℤ) + j - i)
                (2 ^ (j + 1) * ((2 ^ h - 1) / 3))) := by
  set N := 2 * 3 ^ s with hN
  set K := (2 ^ h - 1) / 3 with hK
  set g : ℕ → ℂ := fun r =>
    phase s K r
      * (F s ((r + h + N - (i + 1) % N) % N)
        * star (F s ((r + N - (j + 1) % N) % N))) with hg
  have hgper : ∀ r, g (r + N) = g r := by
    intro r
    rw [hg]
    show phase s K (r + N) * _ = phase s K r * _
    rw [phase_add_period]
    congr 2
    · congr 1
      have he : (r + N + h + N - (i + 1) % N) % N
          = (r + h + N - (i + 1) % N) % N := by
        have hlt := Nat.mod_lt (i + 1) (show 0 < N by positivity)
        have heq : r + N + h + N - (i + 1) % N
            = (r + h + N - (i + 1) % N) + N := by omega
        rw [heq, Nat.add_mod_right]
      exact he
    · congr 2
      have he : (r + N + N - (j + 1) % N) % N
          = (r + N - (j + 1) % N) % N := by
        have hlt := Nat.mod_lt (j + 1) (show 0 < N by positivity)
        have heq : r + N + N - (j + 1) % N
            = (r + N - (j + 1) % N) + N := by omega
        rw [heq, Nat.add_mod_right]
      exact he
  have hfactor : ∀ r : ℕ,
      phase s K r
          * (((alpha i : ℂ) * F s ((r + h + N - (i + 1) % N) % N))
            * ((alpha j : ℂ)
              * star (F s ((r + N - (j + 1) % N) % N))))
        = ((alpha i * alpha j : ℝ) : ℂ) * g r := by
    intro r
    rw [hg]
    show _ = ((alpha i * alpha j : ℝ) : ℂ)
      * (phase s K r * (F s ((r + h + N - (i + 1) % N) % N)
        * star (F s ((r + N - (j + 1) % N) % N))))
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun r _ => hfactor r), ← Finset.mul_sum,
    ← sum_range_shift_periodic g hgper (j + 1)]
  congr 1
  have hterm : ∀ r : ℕ, g (r + (j + 1))
      = phase s (2 ^ (j + 1) * K) r
        * (F s (r + (((h : ℤ) + j - i) % ((N : ℕ) : ℤ)).toNat)
          * star (F s r)) := by
    intro r
    rw [hg]
    show phase s K (r + (j + 1)) * _ = _
    have e1 : r + (j + 1) + h + N - (i + 1) % N
        = r + (j + 1) + h + 2 * 3 ^ s - (i + 1) % (2 * 3 ^ s) := by
      rw [hN]
    have e2 : r + (j + 1) + N - (j + 1) % N
        = r + (j + 1) + 2 * 3 ^ s - (j + 1) % (2 * 3 ^ s) := by
      rw [hN]
    rw [phase_shift, e1, e2, F_shift_index, F_shift_index_self, hN]
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  unfold TwistZ
  rw [hN]
  field_simp [ne_of_gt (Bsum_fZ_pos s)]

/-- Summability of the expanded `Aop` product terms at fixed `r`. -/
theorem summable_orbit_terms (s h r : ℕ) :
    Summable fun p : ℕ × ℕ =>
      phase s ((2 ^ h - 1) / 3) r
        * (((alpha p.1 : ℂ)
            * F s ((r + h + 2 * 3 ^ s - (p.1 + 1) % (2 * 3 ^ s))
                % (2 * 3 ^ s)))
          * ((alpha p.2 : ℂ)
            * star (F s ((r + 2 * 3 ^ s - (p.2 + 1) % (2 * 3 ^ s))
                % (2 * 3 ^ s))))) := by
  apply Summable.of_norm_bounded
    (by simpa using summable_alpha_prod_mul (1 : ℝ) (by norm_num))
  intro p
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_phase, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (alpha_nonneg p.1),
    abs_of_nonneg (alpha_nonneg p.2), norm_star]
  calc alpha p.1 * ‖F s ((r + h + 2 * 3 ^ s
          - (p.1 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))‖
        * (alpha p.2 * ‖F s ((r + 2 * 3 ^ s
          - (p.2 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))‖)
      ≤ alpha p.1 * 1 * (alpha p.2 * 1) := by
        apply mul_le_mul _ _
          (mul_nonneg (alpha_nonneg p.2) (norm_nonneg _))
          (mul_nonneg (alpha_nonneg p.1) (by norm_num))
        · exact mul_le_mul_of_nonneg_left (norm_F_le_one s _)
            (alpha_nonneg p.1)
        · exact mul_le_mul_of_nonneg_left (norm_F_le_one s _)
            (alpha_nonneg p.2)
    _ = alpha p.1 * alpha p.2 := by ring

/-- Expanding both `Aop` factors in the period sum gives the
dyadic-orbit double series. -/
theorem phase_Aop_prod_sum (s h : ℕ) :
    ∑ r ∈ Finset.range (2 * 3 ^ s),
        phase s ((2 ^ h - 1) / 3) r
          * (Aop (2 * 3 ^ s) (F s) (r + h)
            * star (Aop (2 * 3 ^ s) (F s) r))
      = ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
          * ((Bsum (fZ s) : ℂ)
            * TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))) := by
  have hexpand : ∀ r : ℕ,
      phase s ((2 ^ h - 1) / 3) r
          * (Aop (2 * 3 ^ s) (F s) (r + h)
            * star (Aop (2 * 3 ^ s) (F s) r))
        = ∑' p : ℕ × ℕ,
            phase s ((2 ^ h - 1) / 3) r
              * (((alpha p.1 : ℂ)
                  * F s ((r + h + 2 * 3 ^ s
                      - (p.1 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s)))
                * ((alpha p.2 : ℂ)
                  * star (F s ((r + 2 * 3 ^ s
                      - (p.2 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))))) := by
    intro r
    have hstar : star (Aop (2 * 3 ^ s) (F s) r)
        = ∑' j : ℕ, (alpha j : ℂ)
            * star (F s ((r + 2 * 3 ^ s - (j + 1) % (2 * 3 ^ s))
                % (2 * 3 ^ s))) := by
      unfold Aop
      rw [Complex.star_def, Complex.conj_tsum]
      apply tsum_congr
      intro j
      simp only [map_mul, Complex.conj_ofReal, Complex.star_def]
    have hsumm_conj : Summable fun j : ℕ =>
        (alpha j : ℂ)
          * star (F s ((r + 2 * 3 ^ s - (j + 1) % (2 * 3 ^ s))
              % (2 * 3 ^ s))) := by
      apply Summable.of_norm_bounded summable_alpha
      intro j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (alpha_nonneg j), norm_star]
      calc alpha j * ‖F s ((r + 2 * 3 ^ s - (j + 1) % (2 * 3 ^ s))
              % (2 * 3 ^ s))‖
          ≤ alpha j * 1 :=
            mul_le_mul_of_nonneg_left (norm_F_le_one s _)
              (alpha_nonneg j)
        _ = alpha j := mul_one _
    have hsumm_prod : Summable fun p : ℕ × ℕ =>
        ((alpha p.1 : ℂ)
            * F s ((r + h + 2 * 3 ^ s - (p.1 + 1) % (2 * 3 ^ s))
                % (2 * 3 ^ s)))
          * ((alpha p.2 : ℂ)
            * star (F s ((r + 2 * 3 ^ s - (p.2 + 1) % (2 * 3 ^ s))
                % (2 * 3 ^ s)))) := by
      apply Summable.of_norm_bounded
        (by simpa using summable_alpha_prod_mul (1 : ℝ) (by norm_num))
      intro p
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (alpha_nonneg p.1),
        abs_of_nonneg (alpha_nonneg p.2), norm_star]
      calc alpha p.1 * ‖F s ((r + h + 2 * 3 ^ s
              - (p.1 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))‖
            * (alpha p.2 * ‖F s ((r + 2 * 3 ^ s
              - (p.2 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))‖)
          ≤ alpha p.1 * 1 * (alpha p.2 * 1) := by
            apply mul_le_mul _ _
              (mul_nonneg (alpha_nonneg p.2) (norm_nonneg _))
              (mul_nonneg (alpha_nonneg p.1) (by norm_num))
            · exact mul_le_mul_of_nonneg_left (norm_F_le_one s _)
                (alpha_nonneg p.1)
            · exact mul_le_mul_of_nonneg_left (norm_F_le_one s _)
                (alpha_nonneg p.2)
        _ = alpha p.1 * alpha p.2 := by ring
    rw [hstar]
    unfold Aop
    rw [(summable_Aop_terms_F s (r + h)).tsum_mul_tsum hsumm_conj
      hsumm_prod, tsum_mul_left]
  rw [Finset.sum_congr rfl (fun r _ => hexpand r),
    ← Summable.tsum_finsetSum]
  · apply tsum_congr
    intro p
    exact orbit_inner_sum s h p.1 p.2
  · intro r _
    exact summable_orbit_terms s h r

/-- Pointwise level-`(s+1)` autocorrelation summand at even shift:
the Gauss phase is the dyadic twist phase. -/
theorem F_succ_autocorr_term (s r h : ℕ) (hh : Even h) :
    F (s + 1) (r + h) * star (F (s + 1) r)
      = phase s ((2 ^ h - 1) / 3) r
        * (Aop (2 * 3 ^ s) (F s) (r + h)
          * star (Aop (2 * 3 ^ s) (F s) r)) := by
  have hK : 3 * ((2 ^ h - 1) / 3) = 2 ^ h - 1 := by
    obtain ⟨q, hq⟩ := hh
    have hdvd : 3 ∣ 2 ^ h - 1 := by
      rw [hq]
      have h4 : (2 : ℕ) ^ (q + q) = 4 ^ q := by
        rw [show q + q = 2 * q from by ring, pow_mul]
        norm_num
      rw [h4]
      have hmod : 4 ^ q % 3 = 1 := by
        have h := Nat.ModEq.pow q (show 4 ≡ 1 [MOD 3] by decide)
        simpa [Nat.ModEq] using h
      omega
    exact Nat.mul_div_cancel' hdvd
  rw [F_succ, F_succ, star_mul]
  have hphase : gauss (s + 1) (r + h) * star (gauss (s + 1) r)
      = phase s ((2 ^ h - 1) / 3) r := by
    rw [show star (gauss (s + 1) r) = starRingEnd ℂ (gauss (s + 1) r)
      from rfl, gauss_autocorr_summand]
    unfold phase
    congr 2
    have hreal : (2 : ℝ) ^ r * ((2 : ℝ) ^ h - 1) / (3 : ℝ) ^ (s + 1 + 1)
        = (((2 ^ h - 1) / 3 : ℕ) : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1) := by
      have hKreal : ((2 : ℝ) ^ h - 1)
          = 3 * (((2 ^ h - 1) / 3 : ℕ) : ℝ) := by
        have hcast : ((2 ^ h - 1 : ℕ) : ℝ) = (2 : ℝ) ^ h - 1 := by
          have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
          rw [Nat.cast_sub h1]
          push_cast
          ring
        have hcastK := congrArg (fun n : ℕ => (n : ℝ)) hK
        push_cast at hcastK
        rw [hcast] at hcastK
        linarith
      rw [hKreal]
      have h3 : (3 : ℝ) ^ (s + 1 + 1) = 3 * (3 : ℝ) ^ (s + 1) := by
        rw [pow_succ]; ring
      rw [h3]
      field_simp
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hreal
  calc gauss (s + 1) (r + h) * Aop (2 * 3 ^ s) (F s) (r + h)
        * (star (Aop (2 * 3 ^ s) (F s) r) * star (gauss (s + 1) r))
      = (gauss (s + 1) (r + h) * star (gauss (s + 1) r))
          * (Aop (2 * 3 ^ s) (F s) (r + h)
            * star (Aop (2 * 3 ^ s) (F s) r)) := by ring
    _ = phase s ((2 ^ h - 1) / 3) r
          * (Aop (2 * 3 ^ s) (F s) (r + h)
            * star (Aop (2 * 3 ^ s) (F s) r)) := by rw [hphase]

/-- Dyadic-orbit recursion, unnormalized form (n-3e40b701ef
section 1): the level-`(s+1)` autocorrelation at even shift `h` is
`3` times the orbit double series at level `s`. -/
theorem autocorr_succ_eq_orbit (s h : ℕ) (hh : Even h) :
    autocorr (fZ (s + 1)) (h : ℤ)
      = 3 * ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
          * ((Bsum (fZ s) : ℂ)
            * TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))) := by
  rw [autocorr_fZ_eq_sum_range]
  have hN : 2 * 3 ^ (s + 1) = 3 * (2 * 3 ^ s) := by
    rw [pow_succ']; ring
  rw [hN, sum_range_triple (2 * 3 ^ s)
    (fun r => F (s + 1) (r + h) * star (F (s + 1) r))]
  have hper : ∀ r : ℕ,
      F (s + 1) (r + 2 * 3 ^ s + h) * star (F (s + 1) (r + 2 * 3 ^ s))
        = F (s + 1) (r + h) * star (F (s + 1) r) := by
    intro r
    have e1 : r + 2 * 3 ^ s + h = (r + 2 * 3 ^ s) + h := by ring
    rw [e1, F_succ_autocorr_term s (r + 2 * 3 ^ s) h hh,
      F_succ_autocorr_term s r h hh, phase_add_period]
    congr 1
    have e2 : r + 2 * 3 ^ s + h = (r + h) + 2 * 3 ^ s := by ring
    rw [e2, Aop_add_period, Aop_add_period]
  have hterm : ∀ r : ℕ,
      F (s + 1) (r + h) * star (F (s + 1) r)
        + F (s + 1) (r + 2 * 3 ^ s + h)
            * star (F (s + 1) (r + 2 * 3 ^ s))
        + F (s + 1) (r + 2 * (2 * 3 ^ s) + h)
            * star (F (s + 1) (r + 2 * (2 * 3 ^ s)))
      = 3 * (phase s ((2 ^ h - 1) / 3) r
          * (Aop (2 * 3 ^ s) (F s) (r + h)
            * star (Aop (2 * 3 ^ s) (F s) r))) := by
    intro r
    have h2per : F (s + 1) (r + 2 * (2 * 3 ^ s) + h)
          * star (F (s + 1) (r + 2 * (2 * 3 ^ s)))
        = F (s + 1) (r + h) * star (F (s + 1) r) := by
      have e1 : r + 2 * (2 * 3 ^ s) = (r + 2 * 3 ^ s) + 2 * 3 ^ s := by
        ring
      rw [e1]
      exact hper (r + 2 * 3 ^ s) |>.trans (hper r)
    rw [hper r, h2per, F_succ_autocorr_term s r h hh]
    ring
  rw [Finset.sum_congr rfl (fun r _ => hterm r), ← Finset.mul_sum,
    phase_Aop_prod_sum]

/-- `Twist s h 0` is the normalized autocorrelation. -/
theorem Twist_zero_eq_autocorr_div (s h : ℕ) :
    Twist s h 0 = autocorr (fZ s) (h : ℤ) / (Bsum (fZ s) : ℂ) := by
  unfold Twist
  congr 1
  rw [autocorr_fZ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r _
  simp

/-- Summability of the orbit double series. -/
theorem summable_orbit_series (s h : ℕ) :
    Summable fun p : ℕ × ℕ => ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
      * ((Bsum (fZ s) : ℂ)
        * TwistZ s ((h : ℤ) + p.2 - p.1)
            (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))) := by
  apply Summable.of_norm_bounded
    (summable_alpha_prod_mul (Bsum (fZ s)) (Bsum_nonneg _))
  intro p
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2)),
    abs_of_nonneg (Bsum_nonneg _)]
  calc alpha p.1 * alpha p.2
        * (Bsum (fZ s)
          * ‖TwistZ s ((h : ℤ) + p.2 - p.1)
              (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))‖)
      ≤ alpha p.1 * alpha p.2 * (Bsum (fZ s) * 1) := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
        exact mul_le_mul_of_nonneg_left (norm_TwistZ_le_one s _ _)
          (Bsum_nonneg _)
    _ = (alpha p.1 * Bsum (fZ s)) * alpha p.2 := by ring

/-- Dyadic-orbit recursion for the correlation (n-3e40b701ef
section 1, encoding indices): for even `h`,
`Corr (s+1) h = (Bmean s / Bmean (s+1)) * sum_{i,j} alpha_i alpha_j
Re TwistZ s (h + j - i) (2^(j+1) * ((2^h - 1) / 3))`. -/
theorem Corr_succ_eq_orbit (s h : ℕ) (hh : Even h) :
    Corr (s + 1) h
      = (Bmean s / Bmean (s + 1))
        * ∑' p : ℕ × ℕ, alpha p.1 * alpha p.2
            * (TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))).re := by
  have hB1 : (0 : ℝ) < Bsum (fZ (s + 1)) := Bsum_fZ_pos _
  have hB0 : (0 : ℝ) < Bsum (fZ s) := Bsum_fZ_pos s
  have hre : (autocorr (fZ (s + 1)) (h : ℤ)).re
      = 3 * (Bsum (fZ s)
          * ∑' p : ℕ × ℕ, alpha p.1 * alpha p.2
              * (TwistZ s ((h : ℤ) + p.2 - p.1)
                  (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))).re) := by
    rw [autocorr_succ_eq_orbit s h hh]
    have hsum := summable_orbit_series s h
    have hterm : ∀ p : ℕ × ℕ,
        (((alpha p.1 * alpha p.2 : ℝ) : ℂ)
          * ((Bsum (fZ s) : ℂ)
            * TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3)))).re
        = Bsum (fZ s) * (alpha p.1 * alpha p.2
            * (TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))).re) := by
      intro p
      simp [Complex.mul_re, Complex.mul_im]
      ring
    calc (3 * ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
            * ((Bsum (fZ s) : ℂ)
              * TwistZ s ((h : ℤ) + p.2 - p.1)
                  (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3)))).re
        = 3 * (∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
            * ((Bsum (fZ s) : ℂ)
              * TwistZ s ((h : ℤ) + p.2 - p.1)
                  (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3)))).re := by
          simp [Complex.mul_re, Complex.mul_im]
      _ = 3 * ∑' p : ℕ × ℕ,
            (((alpha p.1 * alpha p.2 : ℝ) : ℂ)
              * ((Bsum (fZ s) : ℂ)
                * TwistZ s ((h : ℤ) + p.2 - p.1)
                    (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3)))).re := by
          rw [← Complex.reCLM_apply, ContinuousLinearMap.map_tsum _ hsum]
          rfl
      _ = 3 * (Bsum (fZ s)
            * ∑' p : ℕ × ℕ, alpha p.1 * alpha p.2
                * (TwistZ s ((h : ℤ) + p.2 - p.1)
                    (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))).re) := by
          congr 1
          rw [tsum_congr hterm, tsum_mul_left]
  unfold Corr Bmean
  rw [hre]
  have hpow : (2 * 3 ^ (s + 1) : ℝ) = 3 * (2 * 3 ^ s) := by
    rw [pow_succ']; push_cast; ring
  field_simp [ne_of_gt hB1, ne_of_gt hB0]
  rw [pow_succ]
  ring

/-- Absolute orbit sum `S_s(h)` of n-3e40b701ef section 3, without
the prefactor: `sum_{i,j} alpha_i alpha_j |TwistZ s (h+j-i)
(2^(j+1) K_h)|`. -/
noncomputable def OrbitSum (s h : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ, alpha p.1 * alpha p.2
    * ‖TwistZ s ((h : ℤ) + p.2 - p.1)
        (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))‖

theorem summable_orbitSum_terms (s h : ℕ) :
    Summable fun p : ℕ × ℕ => alpha p.1 * alpha p.2
      * ‖TwistZ s ((h : ℤ) + p.2 - p.1)
          (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))‖ := by
  apply Summable.of_norm_bounded
    (by simpa using summable_alpha_prod_mul (1 : ℝ) (by norm_num))
  intro p
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg
      (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
      (norm_nonneg _))]
  calc alpha p.1 * alpha p.2
        * ‖TwistZ s ((h : ℤ) + p.2 - p.1)
            (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))‖
      ≤ alpha p.1 * alpha p.2 * 1 :=
        mul_le_mul_of_nonneg_left (norm_TwistZ_le_one s _ _)
          (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
    _ = alpha p.1 * alpha p.2 := by ring

/-- The orbit sum is at most `1` (total alpha weight). -/
theorem OrbitSum_le_one (s h : ℕ) : OrbitSum s h ≤ 1 := by
  have hsumm_prod : Summable fun p : ℕ × ℕ => alpha p.1 * alpha p.2 := by
    simpa using summable_alpha_prod_mul (1 : ℝ) (by norm_num)
  calc OrbitSum s h
      ≤ ∑' p : ℕ × ℕ, alpha p.1 * alpha p.2 := by
        apply Summable.tsum_le_tsum _ (summable_orbitSum_terms s h)
          hsumm_prod
        intro p
        calc alpha p.1 * alpha p.2
              * ‖TwistZ s ((h : ℤ) + p.2 - p.1)
                  (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))‖
            ≤ alpha p.1 * alpha p.2 * 1 :=
              mul_le_mul_of_nonneg_left (norm_TwistZ_le_one s _ _)
                (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
          _ = alpha p.1 * alpha p.2 := mul_one _
    _ = 1 := by
        have h := summable_alpha.tsum_mul_tsum summable_alpha hsumm_prod
        rw [tsum_alpha] at h
        simpa using h.symm

/-- Orbit-sum bound for the correlation: the prefactor times the
absolute orbit sum.  Proving `OrbitSum s h` small uniformly (the
`s >= 7` head bound) is the remaining open step. -/
theorem abs_Corr_succ_le_orbitSum (s h : ℕ) (hh : Even h) :
    |Corr (s + 1) h| ≤ (Bmean s / Bmean (s + 1)) * OrbitSum s h := by
  rw [Corr_succ_eq_orbit s h hh, abs_mul,
    abs_of_pos (div_pos (Bmean_pos s) (Bmean_pos (s + 1)))]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt
    (div_pos (Bmean_pos s) (Bmean_pos (s + 1))))
  calc |∑' p : ℕ × ℕ, alpha p.1 * alpha p.2
          * (TwistZ s ((h : ℤ) + p.2 - p.1)
              (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))).re|
      ≤ ∑' p : ℕ × ℕ, ‖alpha p.1 * alpha p.2
          * (TwistZ s ((h : ℤ) + p.2 - p.1)
              (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))).re‖ := by
        rw [← Real.norm_eq_abs]
        apply norm_tsum_le_tsum_norm
        apply Summable.of_norm_bounded (summable_orbitSum_terms s h)
        intro p
        rw [norm_norm, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (alpha_nonneg p.1)
            (alpha_nonneg p.2))]
        exact mul_le_mul_of_nonneg_left
          (Complex.abs_re_le_norm _)
          (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
    _ ≤ OrbitSum s h := by
        apply Summable.tsum_le_tsum _ _ (summable_orbitSum_terms s h)
        · intro p
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (mul_nonneg (alpha_nonneg p.1)
              (alpha_nonneg p.2))]
          exact mul_le_mul_of_nonneg_left
            (Complex.abs_re_le_norm _)
            (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
        · apply Summable.of_norm_bounded (summable_orbitSum_terms s h)
          intro p
          rw [norm_norm, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (mul_nonneg (alpha_nonneg p.1)
              (alpha_nonneg p.2))]
          exact mul_le_mul_of_nonneg_left
            (Complex.abs_re_le_norm _)
            (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))

/-- Sparse parity, general form: an orbit term at level `t + 1`
vanishes unless `3 ∣ 2^(j+1) K_h + (h + j + i) % 2`. -/
theorem TwistZ_orbit_eq_zero_of_parity (t h i j : ℕ)
    (hbad : ¬ 3 ∣ 2 ^ (j + 1) * ((2 ^ h - 1) / 3) + (h + j + i) % 2) :
    TwistZ (t + 1) ((h : ℤ) + j - i)
        (2 ^ (j + 1) * ((2 ^ h - 1) / 3)) = 0 := by
  apply TwistZ_eq_zero_of_not_dvd
  have hbit : (((h : ℤ) + j - i) % 2).toNat = (h + j + i) % 2 := by
    omega
  rwa [hbit]

/-- `K_h = (2^h - 1) / 3` mod `3` for even `h`, by `h mod 6`. -/
theorem K_mod_three {h : ℕ} (hh : Even h) :
    ((2 ^ h - 1) / 3) % 3
      = if h % 6 = 2 then 1 else if h % 6 = 4 then 2 else 0 := by
  have hK : 3 * ((2 ^ h - 1) / 3) = 2 ^ h - 1 := by
    obtain ⟨q, hq⟩ := hh
    have hdvd : 3 ∣ 2 ^ h - 1 := by
      rw [hq]
      have h4 : (2 : ℕ) ^ (q + q) = 4 ^ q := by
        rw [show q + q = 2 * q from by ring, pow_mul]
        norm_num
      rw [h4]
      have hmod : 4 ^ q % 3 = 1 := by
        have h := Nat.ModEq.pow q (show 4 ≡ 1 [MOD 3] by decide)
        simpa [Nat.ModEq] using h
      omega
    exact Nat.mul_div_cancel' hdvd
  have h9 : 2 ^ h % 9 = 2 ^ (h % 6) % 9 := by
    conv_lhs => rw [← Nat.div_add_mod h 6]
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h6 : h % 6 = 0 ∨ h % 6 = 2 ∨ h % 6 = 4 := by
    obtain ⟨q, hq⟩ := hh
    omega
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  rcases h6 with h6 | h6 | h6 <;> rw [h6] at h9 ⊢ <;> norm_num at h9 ⊢
  · omega
  · omega
  · omega

/-- `2^(j+1) mod 3` by parity of `j`. -/
theorem two_pow_succ_mod_three (j : ℕ) :
    (2 ^ (j + 1)) % 3 = if Even j then 2 else 1 := by
  rcases Nat.even_or_odd j with hj | hj
  · obtain ⟨q, hq⟩ := hj
    rw [if_pos ⟨q, hq⟩]
    have he : 2 ^ (j + 1) = 2 * 4 ^ q := by
      rw [hq]
      rw [show q + q + 1 = 2 * q + 1 from by ring, pow_succ, pow_mul]
      ring
    rw [he, Nat.mul_mod]
    have hmod : 4 ^ q % 3 = 1 := by
      have h := Nat.ModEq.pow q (show 4 ≡ 1 [MOD 3] by decide)
      simpa [Nat.ModEq] using h
    rw [hmod]
  · obtain ⟨q, hq⟩ := hj
    have hne : ¬ Even j := by
      rintro ⟨a, ha⟩
      omega
    rw [if_neg hne]
    have he : 2 ^ (j + 1) = 4 ^ (q + 1) := by
      rw [hq]
      rw [show 2 * q + 1 + 1 = 2 * (q + 1) from by ring, pow_mul]
      ring
    rw [he]
    have h := Nat.ModEq.pow (q + 1) (show 4 ≡ 1 [MOD 3] by decide)
    simpa [Nat.ModEq] using h

/-- Sparse parity, `h = 2 mod 6`: only `i` odd, `j` even contribute
(alpha-weight `(3/7)(4/7) = 12/49`). -/
theorem TwistZ_orbit_eq_zero_h2 (t h i j : ℕ) (h6 : h % 6 = 2)
    (hbad : Even i ∨ Odd j) :
    TwistZ (t + 1) ((h : ℤ) + j - i)
        (2 ^ (j + 1) * ((2 ^ h - 1) / 3)) = 0 := by
  apply TwistZ_orbit_eq_zero_of_parity
  have hh : Even h := ⟨h / 2, by omega⟩
  have hK : ((2 ^ h - 1) / 3) % 3 = 1 := by
    rw [K_mod_three hh, if_pos h6]
  have hprod : (2 ^ (j + 1) * ((2 ^ h - 1) / 3)) % 3
      = (2 ^ (j + 1)) % 3 := by
    rw [Nat.mul_mod, hK, mul_one, Nat.mod_mod]
  rcases Nat.even_or_odd i with hi | hi <;>
    rcases Nat.even_or_odd j with hj | hj
  · have hbit : (h + j + i) % 2 = 0 := by
      obtain ⟨a, ha⟩ := hh
      obtain ⟨b, hb⟩ := hj
      obtain ⟨c, hc⟩ := hi
      omega
    have hjmod : (2 ^ (j + 1)) % 3 = 2 := by
      rw [two_pow_succ_mod_three, if_pos hj]
    rintro ⟨k, hk⟩
    omega
  · have hbit : (h + j + i) % 2 = 1 := by
      obtain ⟨a, ha⟩ := hh
      obtain ⟨b, hb⟩ := hj
      obtain ⟨c, hc⟩ := hi
      omega
    have hjmod : (2 ^ (j + 1)) % 3 = 1 := by
      rw [two_pow_succ_mod_three, if_neg (fun hev => by
        obtain ⟨a, ha⟩ := hev
        obtain ⟨b, hb⟩ := hj
        omega)]
    rintro ⟨k, hk⟩
    omega
  · exfalso
    rcases hbad with hbad | hbad
    · obtain ⟨a, ha⟩ := hi
      obtain ⟨b, hb⟩ := hbad
      omega
    · obtain ⟨a, ha⟩ := hj
      obtain ⟨b, hb⟩ := hbad
      omega
  · have hbit : (h + j + i) % 2 = 0 := by
      obtain ⟨a, ha⟩ := hh
      obtain ⟨b, hb⟩ := hj
      obtain ⟨c, hc⟩ := hi
      omega
    have hjmod : (2 ^ (j + 1)) % 3 = 1 := by
      rw [two_pow_succ_mod_three, if_neg (fun hev => by
        obtain ⟨a, ha⟩ := hev
        obtain ⟨b, hb⟩ := hj
        omega)]
    rintro ⟨k, hk⟩
    omega

/-- Sparse parity, `h = 4 mod 6`: only `i` even, `j` odd contribute
(alpha-weight `12/49`). -/
theorem TwistZ_orbit_eq_zero_h4 (t h i j : ℕ) (h6 : h % 6 = 4)
    (hbad : Odd i ∨ Even j) :
    TwistZ (t + 1) ((h : ℤ) + j - i)
        (2 ^ (j + 1) * ((2 ^ h - 1) / 3)) = 0 := by
  apply TwistZ_orbit_eq_zero_of_parity
  have hh : Even h := ⟨h / 2, by omega⟩
  have hK : ((2 ^ h - 1) / 3) % 3 = 2 := by
    rw [K_mod_three hh, if_neg (by omega), if_pos h6]
  have hprod : (2 ^ (j + 1) * ((2 ^ h - 1) / 3)) % 3
      = ((2 ^ (j + 1)) % 3 * 2) % 3 := by
    rw [Nat.mul_mod, hK]
  rcases Nat.even_or_odd i with hi | hi <;>
    rcases Nat.even_or_odd j with hj | hj
  · have hbit : (h + j + i) % 2 = 0 := by
      obtain ⟨a, ha⟩ := hh
      obtain ⟨b, hb⟩ := hj
      obtain ⟨c, hc⟩ := hi
      omega
    have hjmod : (2 ^ (j + 1)) % 3 = 2 := by
      rw [two_pow_succ_mod_three, if_pos hj]
    rw [hjmod] at hprod
    norm_num at hprod
    rintro ⟨k, hk⟩
    omega
  · exfalso
    rcases hbad with hbad | hbad
    · obtain ⟨a, ha⟩ := hi
      obtain ⟨b, hb⟩ := hbad
      omega
    · obtain ⟨a, ha⟩ := hj
      obtain ⟨b, hb⟩ := hbad
      omega
  · have hbit : (h + j + i) % 2 = 1 := by
      obtain ⟨a, ha⟩ := hh
      obtain ⟨b, hb⟩ := hj
      obtain ⟨c, hc⟩ := hi
      omega
    have hjmod : (2 ^ (j + 1)) % 3 = 2 := by
      rw [two_pow_succ_mod_three, if_pos hj]
    rw [hjmod] at hprod
    norm_num at hprod
    rintro ⟨k, hk⟩
    omega
  · have hbit : (h + j + i) % 2 = 0 := by
      obtain ⟨a, ha⟩ := hh
      obtain ⟨b, hb⟩ := hj
      obtain ⟨c, hc⟩ := hi
      omega
    have hjmod : (2 ^ (j + 1)) % 3 = 1 := by
      rw [two_pow_succ_mod_three, if_neg (fun hev => by
        obtain ⟨a, ha⟩ := hev
        obtain ⟨b, hb⟩ := hj
        omega)]
    rw [hjmod] at hprod
    norm_num at hprod
    rintro ⟨k, hk⟩
    omega

/-- Sparse parity, `h = 0 mod 6`: only same-parity `(i, j)`
contribute (alpha-weight `(3/7)^2 + (4/7)^2 = 25/49`). -/
theorem TwistZ_orbit_eq_zero_h0 (t h i j : ℕ) (h6 : h % 6 = 0)
    (hbad : (i + j) % 2 = 1) :
    TwistZ (t + 1) ((h : ℤ) + j - i)
        (2 ^ (j + 1) * ((2 ^ h - 1) / 3)) = 0 := by
  apply TwistZ_orbit_eq_zero_of_parity
  have hh : Even h := ⟨h / 2, by omega⟩
  have hK : ((2 ^ h - 1) / 3) % 3 = 0 := by
    rw [K_mod_three hh, if_neg (by omega), if_neg (by omega)]
  have hprod : (2 ^ (j + 1) * ((2 ^ h - 1) / 3)) % 3 = 0 := by
    rw [Nat.mul_mod, hK, mul_zero, Nat.zero_mod]
  have hbit : (h + j + i) % 2 = 1 := by
    obtain ⟨a, ha⟩ := hh
    omega
  rintro ⟨k, hk⟩
  omega



/-! ### Stage 13: sparse-parity OrbitSum weights

The stage-12 sparse-parity vanishing says that at level `t + 1`
only one parity rectangle of `(i, j)` contributes to
`OrbitSum (t+1) h` when `h % 6 = 2` or `4` (alpha-weight
`(3/7)(4/7) = 12/49`), and only the two same-parity rectangles
when `h % 6 = 0` (weight `(4/7)^2 + (3/7)^2 = 25/49`).  This
section proves those weights as `OrbitSum` bounds, in
particular `OrbitSum (t+1) h <= 12/49` for head shifts
`h = 2, 4, 8, 10` and `<= 25/49` for `h = 6`, at every level
`t + 1 >= 1`.  These bounds alone do NOT give the `1/20` head
bound: the prefactor `Bmean t / Bmean (t+1)` in
`abs_Corr_succ_le_orbitSum` is about `7`, so what is needed is
`OrbitSum t h` small because the twisted values themselves are
small, not merely sparse.  The exact consumer hypothesis is
isolated in `head_le_of_orbitSum`: for `t >= 6` (so the
correlation level `t + 1 >= 7`, where stage 11 found the head
bound first holds numerically), `OrbitSum t h <=
(1/20) * Bmean (t+1) / Bmean t` implies `|Corr (t+1) h| <=
1/20`.  Proving that orbit-sum smallness uniformly in `t`
remains the open step. -/

theorem summable_alpha_indicator (P : ℕ → Prop) [DecidablePred P] :
    Summable fun i => if P i then alpha i else 0 := by
  apply Summable.of_norm_bounded summable_alpha
  intro i
  rw [Real.norm_eq_abs]
  split
  · rw [abs_of_nonneg (alpha_nonneg i)]
  · simp [alpha_nonneg i]

theorem alpha_indicator_nonneg (P : ℕ → Prop) [DecidablePred P] (i : ℕ) :
    0 ≤ (if P i then alpha i else 0) := by
  split
  · exact alpha_nonneg i
  · exact le_refl 0

/-- Even-index alpha weights, as an indicator sum, total `4/7`. -/
theorem tsum_alpha_even_indicator :
    ∑' i : ℕ, (if Even i then alpha i else 0) = 4 / 7 := by
  have h := tsum_even_add_odd (f := fun i => if Even i then alpha i else 0)
    (by
      apply Summable.of_norm_bounded
        (g := fun k => alpha (2 * k))
        (by
          simp only [alpha_even_eq]
          exact (summable_geometric_of_lt_one (by norm_num)
            (by norm_num)).mul_left _)
      intro k
      rw [Real.norm_eq_abs, if_pos ⟨k, by ring⟩,
        abs_of_nonneg (alpha_nonneg _)])
    (by
      simp only [show ∀ k : ℕ, ¬ Even (2 * k + 1) from fun k => by
        rintro ⟨a, ha⟩; omega, if_false]
      exact summable_zero)
  rw [← h]
  simp only [show ∀ k : ℕ, Even (2 * k) from fun k => ⟨k, by ring⟩, if_true,
    show ∀ k : ℕ, ¬ Even (2 * k + 1) from fun k => by
      rintro ⟨a, ha⟩; omega,
    if_false, tsum_zero, add_zero]
  exact tsum_alpha_even

/-- Odd-index alpha weights, as an indicator sum, total `3/7`. -/
theorem tsum_alpha_odd_indicator :
    ∑' i : ℕ, (if Odd i then alpha i else 0) = 3 / 7 := by
  have h := tsum_even_add_odd (f := fun i => if Odd i then alpha i else 0)
    (by
      simp only [show ∀ k : ℕ, ¬ Odd (2 * k) from fun k => by
        rintro ⟨a, ha⟩; omega, if_false]
      exact summable_zero)
    (by
      apply Summable.of_norm_bounded
        (g := fun k => alpha (2 * k + 1))
        (by
          simp only [alpha_odd_eq]
          exact (summable_geometric_of_lt_one (by norm_num)
            (by norm_num)).mul_left _)
      intro k
      rw [Real.norm_eq_abs, if_pos ⟨k, by ring⟩,
        abs_of_nonneg (alpha_nonneg _)])
  rw [← h]
  simp only [show ∀ k : ℕ, ¬ Odd (2 * k) from fun k => by
    rintro ⟨a, ha⟩; omega,
    if_false, tsum_zero, zero_add,
    show ∀ k : ℕ, Odd (2 * k + 1) from fun k => ⟨k, by ring⟩, if_true]
  exact tsum_alpha_odd

/-- Orbit-sum weight bound from vanishing outside one parity
rectangle `P × Q`: `OrbitSum s h` is at most the product of the
two indicator alpha weights. -/
theorem OrbitSum_le_of_vanishing (s h : ℕ)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hvanish : ∀ i j, ¬ (P i ∧ Q j) →
      TwistZ s ((h : ℤ) + j - i) (2 ^ (j + 1) * ((2 ^ h - 1) / 3)) = 0) :
    OrbitSum s h ≤ (∑' i, if P i then alpha i else 0)
      * (∑' j, if Q j then alpha j else 0) := by
  have hsP := summable_alpha_indicator P
  have hsQ := summable_alpha_indicator Q
  have hsPQ : Summable fun p : ℕ × ℕ =>
      (if P p.1 then alpha p.1 else 0)
        * (if Q p.2 then alpha p.2 else 0) :=
    hsP.mul_of_nonneg hsQ (alpha_indicator_nonneg P)
      (alpha_indicator_nonneg Q)
  calc OrbitSum s h
      ≤ ∑' p : ℕ × ℕ,
          (if P p.1 then alpha p.1 else 0)
            * (if Q p.2 then alpha p.2 else 0) := by
        apply Summable.tsum_le_tsum _ (summable_orbitSum_terms s h) hsPQ
        intro p
        by_cases hp : P p.1 ∧ Q p.2
        · rw [if_pos hp.1, if_pos hp.2]
          calc alpha p.1 * alpha p.2
                * ‖TwistZ s ((h : ℤ) + p.2 - p.1)
                    (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))‖
              ≤ alpha p.1 * alpha p.2 * 1 :=
                mul_le_mul_of_nonneg_left (norm_TwistZ_le_one s _ _)
                  (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
            _ = alpha p.1 * alpha p.2 := mul_one _
        · rw [hvanish p.1 p.2 hp]
          simp only [norm_zero, mul_zero]
          exact mul_nonneg (alpha_indicator_nonneg P p.1)
            (alpha_indicator_nonneg Q p.2)
    _ = (∑' i, if P i then alpha i else 0)
          * (∑' j, if Q j then alpha j else 0) :=
        (hsP.tsum_mul_tsum hsQ hsPQ).symm

/-- Orbit-sum weight bound from vanishing outside a union of two
parity rectangles. -/
theorem OrbitSum_le_of_vanishing_union (s h : ℕ)
    (P₁ Q₁ P₂ Q₂ : ℕ → Prop)
    [DecidablePred P₁] [DecidablePred Q₁]
    [DecidablePred P₂] [DecidablePred Q₂]
    (hvanish : ∀ i j, ¬ ((P₁ i ∧ Q₁ j) ∨ (P₂ i ∧ Q₂ j)) →
      TwistZ s ((h : ℤ) + j - i) (2 ^ (j + 1) * ((2 ^ h - 1) / 3)) = 0) :
    OrbitSum s h ≤ (∑' i, if P₁ i then alpha i else 0)
        * (∑' j, if Q₁ j then alpha j else 0)
      + (∑' i, if P₂ i then alpha i else 0)
        * (∑' j, if Q₂ j then alpha j else 0) := by
  have hs₁ : Summable fun p : ℕ × ℕ =>
      (if P₁ p.1 then alpha p.1 else 0)
        * (if Q₁ p.2 then alpha p.2 else 0) :=
    (summable_alpha_indicator P₁).mul_of_nonneg
      (summable_alpha_indicator Q₁) (alpha_indicator_nonneg P₁)
      (alpha_indicator_nonneg Q₁)
  have hs₂ : Summable fun p : ℕ × ℕ =>
      (if P₂ p.1 then alpha p.1 else 0)
        * (if Q₂ p.2 then alpha p.2 else 0) :=
    (summable_alpha_indicator P₂).mul_of_nonneg
      (summable_alpha_indicator Q₂) (alpha_indicator_nonneg P₂)
      (alpha_indicator_nonneg Q₂)
  calc OrbitSum s h
      ≤ ∑' p : ℕ × ℕ,
          ((if P₁ p.1 then alpha p.1 else 0)
              * (if Q₁ p.2 then alpha p.2 else 0)
            + (if P₂ p.1 then alpha p.1 else 0)
              * (if Q₂ p.2 then alpha p.2 else 0)) := by
        apply Summable.tsum_le_tsum _ (summable_orbitSum_terms s h)
          (hs₁.add hs₂)
        intro p
        by_cases hp : (P₁ p.1 ∧ Q₁ p.2) ∨ (P₂ p.1 ∧ Q₂ p.2)
        · have hterm : alpha p.1 * alpha p.2
                * ‖TwistZ s ((h : ℤ) + p.2 - p.1)
                    (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))‖
              ≤ alpha p.1 * alpha p.2 := by
            calc alpha p.1 * alpha p.2
                  * ‖TwistZ s ((h : ℤ) + p.2 - p.1)
                      (2 ^ (p.2 + 1) * ((2 ^ h - 1) / 3))‖
                ≤ alpha p.1 * alpha p.2 * 1 :=
                  mul_le_mul_of_nonneg_left (norm_TwistZ_le_one s _ _)
                    (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
              _ = alpha p.1 * alpha p.2 := mul_one _
          rcases hp with hp | hp
          · rw [if_pos hp.1, if_pos hp.2]
            exact le_trans hterm (le_add_of_nonneg_right
              (mul_nonneg (alpha_indicator_nonneg P₂ p.1)
                (alpha_indicator_nonneg Q₂ p.2)))
          · rw [if_pos hp.1, if_pos hp.2]
            exact le_trans hterm (le_add_of_nonneg_left
              (mul_nonneg (alpha_indicator_nonneg P₁ p.1)
                (alpha_indicator_nonneg Q₁ p.2)))
        · rw [hvanish p.1 p.2 hp]
          simp only [norm_zero, mul_zero]
          exact add_nonneg
            (mul_nonneg (alpha_indicator_nonneg P₁ p.1)
              (alpha_indicator_nonneg Q₁ p.2))
            (mul_nonneg (alpha_indicator_nonneg P₂ p.1)
              (alpha_indicator_nonneg Q₂ p.2))
    _ = (∑' i, if P₁ i then alpha i else 0)
          * (∑' j, if Q₁ j then alpha j else 0)
        + (∑' i, if P₂ i then alpha i else 0)
          * (∑' j, if Q₂ j then alpha j else 0) := by
        rw [Summable.tsum_add hs₁ hs₂,
          ((summable_alpha_indicator P₁).tsum_mul_tsum
            (summable_alpha_indicator Q₁) hs₁).symm,
          ((summable_alpha_indicator P₂).tsum_mul_tsum
            (summable_alpha_indicator Q₂) hs₂).symm]

/-- Sparse-parity weight, `h = 2 mod 6`: only `i` odd, `j` even
contribute, so `OrbitSum (t+1) h ≤ (3/7)(4/7) = 12/49`. -/
theorem OrbitSum_le_twelve_div_49_of_h2 (t h : ℕ) (h6 : h % 6 = 2) :
    OrbitSum (t + 1) h ≤ 12 / 49 := by
  have hbound := OrbitSum_le_of_vanishing (t + 1) h Odd Even (fun i j hij => by
    apply TwistZ_orbit_eq_zero_h2 t h i j h6
    rcases Nat.even_or_odd i with hi | hi
    · exact Or.inl hi
    · rcases Nat.even_or_odd j with hj | hj
      · exact absurd ⟨hi, hj⟩ hij
      · exact Or.inr hj)
  rw [tsum_alpha_odd_indicator, tsum_alpha_even_indicator] at hbound
  norm_num at hbound ⊢
  exact hbound

/-- Sparse-parity weight, `h = 4 mod 6`: only `i` even, `j` odd
contribute, so `OrbitSum (t+1) h ≤ (4/7)(3/7) = 12/49`. -/
theorem OrbitSum_le_twelve_div_49_of_h4 (t h : ℕ) (h6 : h % 6 = 4) :
    OrbitSum (t + 1) h ≤ 12 / 49 := by
  have hbound := OrbitSum_le_of_vanishing (t + 1) h Even Odd (fun i j hij => by
    apply TwistZ_orbit_eq_zero_h4 t h i j h6
    rcases Nat.even_or_odd i with hi | hi
    · rcases Nat.even_or_odd j with hj | hj
      · exact Or.inr hj
      · exact absurd ⟨hi, hj⟩ hij
    · exact Or.inl hi)
  rw [tsum_alpha_even_indicator, tsum_alpha_odd_indicator] at hbound
  norm_num at hbound ⊢
  exact hbound

/-- Sparse-parity weight, `h = 0 mod 6`: only same-parity `(i, j)`
contribute, so `OrbitSum (t+1) h ≤ (4/7)^2 + (3/7)^2 = 25/49`. -/
theorem OrbitSum_le_twentyfive_div_49_of_h0 (t h : ℕ) (h6 : h % 6 = 0) :
    OrbitSum (t + 1) h ≤ 25 / 49 := by
  have hbound := OrbitSum_le_of_vanishing_union (t + 1) h
    Even Even Odd Odd (fun i j hij => by
      apply TwistZ_orbit_eq_zero_h0 t h i j h6
      rcases Nat.even_or_odd i with hi | hi <;>
        rcases Nat.even_or_odd j with hj | hj
      · exact absurd (Or.inl ⟨hi, hj⟩) hij
      · obtain ⟨a, ha⟩ := hi
        obtain ⟨b, hb⟩ := hj
        omega
      · obtain ⟨a, ha⟩ := hi
        obtain ⟨b, hb⟩ := hj
        omega
      · exact absurd (Or.inr ⟨hi, hj⟩) hij)
  rw [tsum_alpha_even_indicator, tsum_alpha_odd_indicator] at hbound
  norm_num at hbound ⊢
  exact hbound

/-- Head shifts `h = 2, 4, 8, 10` (all `2` or `4 mod 6`):
`OrbitSum (t+1) h ≤ 12/49` at every level `t + 1 ≥ 1`. -/
theorem OrbitSum_head_le_twelve_div_49 (t h : ℕ)
    (hh : h = 2 ∨ h = 4 ∨ h = 8 ∨ h = 10) :
    OrbitSum (t + 1) h ≤ 12 / 49 := by
  rcases hh with rfl | rfl | rfl | rfl
  · exact OrbitSum_le_twelve_div_49_of_h2 t 2 (by norm_num)
  · exact OrbitSum_le_twelve_div_49_of_h4 t 4 (by norm_num)
  · exact OrbitSum_le_twelve_div_49_of_h2 t 8 (by norm_num)
  · exact OrbitSum_le_twelve_div_49_of_h4 t 10 (by norm_num)

/-- Head shift `h = 6`: `OrbitSum (t+1) 6 ≤ 25/49` at every
level `t + 1 ≥ 1`. -/
theorem OrbitSum_six_le_twentyfive_div_49 (t : ℕ) :
    OrbitSum (t + 1) 6 ≤ 25 / 49 :=
  OrbitSum_le_twentyfive_div_49_of_h0 t 6 (by norm_num)

/-- Exact consumer for the `s ≥ 7` head bound: at correlation
level `t + 1 ≥ 7`, orbit-sum smallness
`OrbitSum t h ≤ (1/20) * Bmean (t+1) / Bmean t` at a head shift
implies `|Corr (t+1) h| ≤ 1/20`.  The orbit-sum smallness
itself is the remaining open input; the sparse-parity weights
above (`12/49`, `25/49`) do not supply it, since the prefactor
`Bmean t / Bmean (t+1)` is about `7`. -/
theorem head_le_of_orbitSum (t h : ℕ) (_ht : 6 ≤ t)
    (hh : h = 2 ∨ h = 4 ∨ h = 6 ∨ h = 8 ∨ h = 10)
    (hbound : OrbitSum t h ≤ (1 / 20) * (Bmean (t + 1) / Bmean t)) :
    |Corr (t + 1) h| ≤ 1 / 20 := by
  have heven : Even h := by
    rcases hh with rfl | rfl | rfl | rfl | rfl <;> decide
  have hpos : (0:ℝ) < Bmean t / Bmean (t + 1) :=
    div_pos (Bmean_pos t) (Bmean_pos (t + 1))
  calc |Corr (t + 1) h|
      ≤ (Bmean t / Bmean (t + 1)) * OrbitSum t h :=
        abs_Corr_succ_le_orbitSum t h heven
    _ ≤ (Bmean t / Bmean (t + 1))
          * ((1 / 20) * (Bmean (t + 1) / Bmean t)) :=
        mul_le_mul_of_nonneg_left hbound (le_of_lt hpos)
    _ = 1 / 20 := by
        field_simp [ne_of_gt (Bmean_pos t), ne_of_gt (Bmean_pos (t + 1))]


/-! ### Stage 14: general twisted recursion

jackrichardson's general twisted recursion (n-ab3a3c42fd section 1):
for `3 ∣ c + (2^h - 1)`, with `K = (c + (2^h - 1)) / 3`,

  `Twist (s+1) h c = (Bmean s / Bmean (s+1)) *
    sum_{i,j} alpha_i alpha_j TwistZ s (h+j-i) (2^(j+1) * K)`.

The stage-12 correlation recursion is the case `c = 0`, `h` even.
The absolute form bounds `‖Twist (s+1) h c‖` by the prefactor
times the generalized orbit sum `GenOrbitSum s h K`.  As
jackrichardson noted, sup-norm iteration of this recursion
amplifies by about `12/7` per step after sparse parity, so this
does NOT prove orbit-sum smallness; it is the exact recursion a
smallness proof must beat, and it shows precisely which twists
are sampled (positive dyadic multiples `2^(j+1) * K`, never the
near-diagonal twist). -/

/-- Generalized absolute orbit sum at twist base `K`:
`sum_{i,j} alpha_i alpha_j |TwistZ s (h+j-i) (2^(j+1) * K)|`.
`OrbitSum s h` is the case `K = (2^h - 1) / 3`. -/
noncomputable def GenOrbitSum (s h K : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ, alpha p.1 * alpha p.2
    * ‖TwistZ s ((h : ℤ) + p.2 - p.1) (2 ^ (p.2 + 1) * K)‖

theorem OrbitSum_eq_genOrbitSum (s h : ℕ) :
    OrbitSum s h = GenOrbitSum s h ((2 ^ h - 1) / 3) := rfl

theorem summable_genOrbitSum_terms (s h K : ℕ) :
    Summable fun p : ℕ × ℕ => alpha p.1 * alpha p.2
      * ‖TwistZ s ((h : ℤ) + p.2 - p.1) (2 ^ (p.2 + 1) * K)‖ := by
  apply Summable.of_norm_bounded
    (by simpa using summable_alpha_prod_mul (1 : ℝ) (by norm_num))
  intro p
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg
      (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
      (norm_nonneg _))]
  calc alpha p.1 * alpha p.2
        * ‖TwistZ s ((h : ℤ) + p.2 - p.1) (2 ^ (p.2 + 1) * K)‖
      ≤ alpha p.1 * alpha p.2 * 1 :=
        mul_le_mul_of_nonneg_left (norm_TwistZ_le_one s _ _)
          (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
    _ = alpha p.1 * alpha p.2 := by ring

theorem GenOrbitSum_nonneg (s h K : ℕ) : 0 ≤ GenOrbitSum s h K :=
  tsum_nonneg fun p => mul_nonneg
    (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2)) (norm_nonneg _)

/-- The generalized orbit sum is at most `1` (total alpha weight). -/
theorem GenOrbitSum_le_one (s h K : ℕ) : GenOrbitSum s h K ≤ 1 := by
  have hsumm_prod : Summable fun p : ℕ × ℕ => alpha p.1 * alpha p.2 := by
    simpa using summable_alpha_prod_mul (1 : ℝ) (by norm_num)
  calc GenOrbitSum s h K
      ≤ ∑' p : ℕ × ℕ, alpha p.1 * alpha p.2 := by
        apply Summable.tsum_le_tsum _ (summable_genOrbitSum_terms s h K)
          hsumm_prod
        intro p
        calc alpha p.1 * alpha p.2
              * ‖TwistZ s ((h : ℤ) + p.2 - p.1) (2 ^ (p.2 + 1) * K)‖
            ≤ alpha p.1 * alpha p.2 * 1 :=
              mul_le_mul_of_nonneg_left (norm_TwistZ_le_one s _ _)
                (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
          _ = alpha p.1 * alpha p.2 := mul_one _
    _ = 1 := by
        have h := summable_alpha.tsum_mul_tsum summable_alpha hsumm_prod
        rw [tsum_alpha] at h
        simpa using h.symm

/-- Inner orbit sum: expanding both `Aop` factors and shifting the
period sum by `j + 1` produces the dyadic twist `2^(j+1) * K`. -/
theorem orbit_inner_sum_gen (s h K i j : ℕ) :
    ∑ r ∈ Finset.range (2 * 3 ^ s),
        phase s K r
          * (((alpha i : ℂ)
              * F s ((r + h + 2 * 3 ^ s - (i + 1) % (2 * 3 ^ s))
                  % (2 * 3 ^ s)))
            * ((alpha j : ℂ)
              * star (F s ((r + 2 * 3 ^ s - (j + 1) % (2 * 3 ^ s))
                  % (2 * 3 ^ s)))))
      = ((alpha i * alpha j : ℝ) : ℂ)
          * ((Bsum (fZ s) : ℂ)
            * TwistZ s ((h : ℤ) + j - i)
                (2 ^ (j + 1) * K)) := by
  set N := 2 * 3 ^ s with hN
  set g : ℕ → ℂ := fun r =>
    phase s K r
      * (F s ((r + h + N - (i + 1) % N) % N)
        * star (F s ((r + N - (j + 1) % N) % N))) with hg
  have hgper : ∀ r, g (r + N) = g r := by
    intro r
    rw [hg]
    show phase s K (r + N) * _ = phase s K r * _
    rw [phase_add_period]
    congr 2
    · congr 1
      have he : (r + N + h + N - (i + 1) % N) % N
          = (r + h + N - (i + 1) % N) % N := by
        have hlt := Nat.mod_lt (i + 1) (show 0 < N by positivity)
        have heq : r + N + h + N - (i + 1) % N
            = (r + h + N - (i + 1) % N) + N := by omega
        rw [heq, Nat.add_mod_right]
      exact he
    · congr 2
      have he : (r + N + N - (j + 1) % N) % N
          = (r + N - (j + 1) % N) % N := by
        have hlt := Nat.mod_lt (j + 1) (show 0 < N by positivity)
        have heq : r + N + N - (j + 1) % N
            = (r + N - (j + 1) % N) + N := by omega
        rw [heq, Nat.add_mod_right]
      exact he
  have hfactor : ∀ r : ℕ,
      phase s K r
          * (((alpha i : ℂ) * F s ((r + h + N - (i + 1) % N) % N))
            * ((alpha j : ℂ)
              * star (F s ((r + N - (j + 1) % N) % N))))
        = ((alpha i * alpha j : ℝ) : ℂ) * g r := by
    intro r
    rw [hg]
    show _ = ((alpha i * alpha j : ℝ) : ℂ)
      * (phase s K r * (F s ((r + h + N - (i + 1) % N) % N)
        * star (F s ((r + N - (j + 1) % N) % N))))
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun r _ => hfactor r), ← Finset.mul_sum,
    ← sum_range_shift_periodic g hgper (j + 1)]
  congr 1
  have hterm : ∀ r : ℕ, g (r + (j + 1))
      = phase s (2 ^ (j + 1) * K) r
        * (F s (r + (((h : ℤ) + j - i) % ((N : ℕ) : ℤ)).toNat)
          * star (F s r)) := by
    intro r
    rw [hg]
    show phase s K (r + (j + 1)) * _ = _
    have e1 : r + (j + 1) + h + N - (i + 1) % N
        = r + (j + 1) + h + 2 * 3 ^ s - (i + 1) % (2 * 3 ^ s) := by
      rw [hN]
    have e2 : r + (j + 1) + N - (j + 1) % N
        = r + (j + 1) + 2 * 3 ^ s - (j + 1) % (2 * 3 ^ s) := by
      rw [hN]
    rw [phase_shift, e1, e2, F_shift_index, F_shift_index_self, hN]
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  unfold TwistZ
  rw [hN]
  field_simp [ne_of_gt (Bsum_fZ_pos s)]

/-- Summability of the expanded `Aop` product terms at fixed `r`. -/
theorem summable_orbit_terms_gen (s h K r : ℕ) :
    Summable fun p : ℕ × ℕ =>
      phase s K r
        * (((alpha p.1 : ℂ)
            * F s ((r + h + 2 * 3 ^ s - (p.1 + 1) % (2 * 3 ^ s))
                % (2 * 3 ^ s)))
          * ((alpha p.2 : ℂ)
            * star (F s ((r + 2 * 3 ^ s - (p.2 + 1) % (2 * 3 ^ s))
                % (2 * 3 ^ s))))) := by
  apply Summable.of_norm_bounded
    (by simpa using summable_alpha_prod_mul (1 : ℝ) (by norm_num))
  intro p
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_phase, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (alpha_nonneg p.1),
    abs_of_nonneg (alpha_nonneg p.2), norm_star]
  calc alpha p.1 * ‖F s ((r + h + 2 * 3 ^ s
          - (p.1 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))‖
        * (alpha p.2 * ‖F s ((r + 2 * 3 ^ s
          - (p.2 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))‖)
      ≤ alpha p.1 * 1 * (alpha p.2 * 1) := by
        apply mul_le_mul _ _
          (mul_nonneg (alpha_nonneg p.2) (norm_nonneg _))
          (mul_nonneg (alpha_nonneg p.1) (by norm_num))
        · exact mul_le_mul_of_nonneg_left (norm_F_le_one s _)
            (alpha_nonneg p.1)
        · exact mul_le_mul_of_nonneg_left (norm_F_le_one s _)
            (alpha_nonneg p.2)
    _ = alpha p.1 * alpha p.2 := by ring

/-- Expanding both `Aop` factors in the period sum gives the
dyadic-orbit double series. -/
theorem phase_Aop_prod_sum_gen (s h K : ℕ) :
    ∑ r ∈ Finset.range (2 * 3 ^ s),
        phase s K r
          * (Aop (2 * 3 ^ s) (F s) (r + h)
            * star (Aop (2 * 3 ^ s) (F s) r))
      = ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
          * ((Bsum (fZ s) : ℂ)
            * TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * K)) := by
  have hexpand : ∀ r : ℕ,
      phase s K r
          * (Aop (2 * 3 ^ s) (F s) (r + h)
            * star (Aop (2 * 3 ^ s) (F s) r))
        = ∑' p : ℕ × ℕ,
            phase s K r
              * (((alpha p.1 : ℂ)
                  * F s ((r + h + 2 * 3 ^ s
                      - (p.1 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s)))
                * ((alpha p.2 : ℂ)
                  * star (F s ((r + 2 * 3 ^ s
                      - (p.2 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))))) := by
    intro r
    have hstar : star (Aop (2 * 3 ^ s) (F s) r)
        = ∑' j : ℕ, (alpha j : ℂ)
            * star (F s ((r + 2 * 3 ^ s - (j + 1) % (2 * 3 ^ s))
                % (2 * 3 ^ s))) := by
      unfold Aop
      rw [Complex.star_def, Complex.conj_tsum]
      apply tsum_congr
      intro j
      simp only [map_mul, Complex.conj_ofReal, Complex.star_def]
    have hsumm_conj : Summable fun j : ℕ =>
        (alpha j : ℂ)
          * star (F s ((r + 2 * 3 ^ s - (j + 1) % (2 * 3 ^ s))
              % (2 * 3 ^ s))) := by
      apply Summable.of_norm_bounded summable_alpha
      intro j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (alpha_nonneg j), norm_star]
      calc alpha j * ‖F s ((r + 2 * 3 ^ s - (j + 1) % (2 * 3 ^ s))
              % (2 * 3 ^ s))‖
          ≤ alpha j * 1 :=
            mul_le_mul_of_nonneg_left (norm_F_le_one s _)
              (alpha_nonneg j)
        _ = alpha j := mul_one _
    have hsumm_prod : Summable fun p : ℕ × ℕ =>
        ((alpha p.1 : ℂ)
            * F s ((r + h + 2 * 3 ^ s - (p.1 + 1) % (2 * 3 ^ s))
                % (2 * 3 ^ s)))
          * ((alpha p.2 : ℂ)
            * star (F s ((r + 2 * 3 ^ s - (p.2 + 1) % (2 * 3 ^ s))
                % (2 * 3 ^ s)))) := by
      apply Summable.of_norm_bounded
        (by simpa using summable_alpha_prod_mul (1 : ℝ) (by norm_num))
      intro p
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (alpha_nonneg p.1),
        abs_of_nonneg (alpha_nonneg p.2), norm_star]
      calc alpha p.1 * ‖F s ((r + h + 2 * 3 ^ s
              - (p.1 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))‖
            * (alpha p.2 * ‖F s ((r + 2 * 3 ^ s
              - (p.2 + 1) % (2 * 3 ^ s)) % (2 * 3 ^ s))‖)
          ≤ alpha p.1 * 1 * (alpha p.2 * 1) := by
            apply mul_le_mul _ _
              (mul_nonneg (alpha_nonneg p.2) (norm_nonneg _))
              (mul_nonneg (alpha_nonneg p.1) (by norm_num))
            · exact mul_le_mul_of_nonneg_left (norm_F_le_one s _)
                (alpha_nonneg p.1)
            · exact mul_le_mul_of_nonneg_left (norm_F_le_one s _)
                (alpha_nonneg p.2)
        _ = alpha p.1 * alpha p.2 := by ring
    rw [hstar]
    unfold Aop
    rw [(summable_Aop_terms_F s (r + h)).tsum_mul_tsum hsumm_conj
      hsumm_prod, tsum_mul_left]
  rw [Finset.sum_congr rfl (fun r _ => hexpand r),
    ← Summable.tsum_finsetSum]
  · apply tsum_congr
    intro p
    exact orbit_inner_sum_gen s h K p.1 p.2
  · intro r _
    exact summable_orbit_terms_gen s h K r



/-- Pointwise twisted summand at level `s + 1`: the twist phase
times the Gauss autocorrelation phase is the level-`s` phase at
`K = (c + (2^h - 1)) / 3`, when `3 ∣ c + (2^h - 1)`. -/
theorem Twist_succ_term (s r h c : ℕ)
    (hc : 3 ∣ c + (2 ^ h - 1)) :
    phase (s + 1) c r
        * (F (s + 1) (r + h) * star (F (s + 1) r))
      = phase s ((c + (2 ^ h - 1)) / 3) r
        * (Aop (2 * 3 ^ s) (F s) (r + h)
          * star (Aop (2 * 3 ^ s) (F s) r)) := by
  have hK : 3 * ((c + (2 ^ h - 1)) / 3) = c + (2 ^ h - 1) :=
    Nat.mul_div_cancel' hc
  rw [F_succ, F_succ, star_mul]
  have hphase : phase (s + 1) c r
        * (gauss (s + 1) (r + h) * star (gauss (s + 1) r))
      = phase s ((c + (2 ^ h - 1)) / 3) r := by
    rw [show star (gauss (s + 1) r)
        = starRingEnd ℂ (gauss (s + 1) r) from rfl,
      gauss_autocorr_summand]
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    have hKreal : (c : ℝ) + ((2 : ℝ) ^ h - 1)
        = 3 * (((c + (2 ^ h - 1)) / 3 : ℕ) : ℝ) := by
      have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      have hcast : ((c + (2 ^ h - 1) : ℕ) : ℝ)
          = (c : ℝ) + ((2 : ℝ) ^ h - 1) := by
        rw [Nat.cast_add, Nat.cast_sub h1]
        push_cast
        ring
      have hcastK : (3 : ℝ) * (((c + (2 ^ h - 1)) / 3 : ℕ) : ℝ)
          = ((c + (2 ^ h - 1) : ℕ) : ℝ) := by
        exact_mod_cast hK
      rw [hcast] at hcastK
      exact hcastK.symm
    have hreal : (c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1 + 1)
          + (2 : ℝ) ^ r * ((2 : ℝ) ^ h - 1) / (3 : ℝ) ^ (s + 1 + 1)
        = (((c + (2 ^ h - 1)) / 3 : ℕ) : ℝ) * (2 : ℝ) ^ r
            / (3 : ℝ) ^ (s + 1) := by
      have h3 : (3 : ℝ) ^ (s + 1 + 1) = 3 * (3 : ℝ) ^ (s + 1) := by
        rw [pow_succ]; ring
      rw [h3, ← add_div,
        div_eq_div_iff (by positivity) (by positivity)]
      linear_combination ((2 : ℝ) ^ r * (3 : ℝ) ^ (s + 1)) * hKreal
    have hrealc := congrArg (fun x : ℝ => (x : ℂ)) hreal
    push_cast at hrealc
    push_cast
    linear_combination (2 * Real.pi * Complex.I) * hrealc
  calc phase (s + 1) c r
        * (gauss (s + 1) (r + h) * Aop (2 * 3 ^ s) (F s) (r + h)
          * (star (Aop (2 * 3 ^ s) (F s) r)
            * star (gauss (s + 1) r)))
      = (phase (s + 1) c r
          * (gauss (s + 1) (r + h) * star (gauss (s + 1) r)))
        * (Aop (2 * 3 ^ s) (F s) (r + h)
          * star (Aop (2 * 3 ^ s) (F s) r)) := by ring
    _ = phase s ((c + (2 ^ h - 1)) / 3) r
        * (Aop (2 * 3 ^ s) (F s) (r + h)
          * star (Aop (2 * 3 ^ s) (F s) r)) := by rw [hphase]

/-- Summability of the generalized orbit double series. -/
theorem summable_gen_orbit_series (s h K : ℕ) :
    Summable fun p : ℕ × ℕ => ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
      * ((Bsum (fZ s) : ℂ)
        * TwistZ s ((h : ℤ) + p.2 - p.1) (2 ^ (p.2 + 1) * K)) := by
  apply Summable.of_norm_bounded
    (summable_alpha_prod_mul (Bsum (fZ s)) (Bsum_nonneg _))
  intro p
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2)),
    abs_of_nonneg (Bsum_nonneg _)]
  calc alpha p.1 * alpha p.2
        * (Bsum (fZ s)
          * ‖TwistZ s ((h : ℤ) + p.2 - p.1) (2 ^ (p.2 + 1) * K)‖)
      ≤ alpha p.1 * alpha p.2 * (Bsum (fZ s) * 1) := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
        exact mul_le_mul_of_nonneg_left (norm_TwistZ_le_one s _ _)
          (Bsum_nonneg _)
    _ = (alpha p.1 * Bsum (fZ s)) * alpha p.2 := by ring

/-- General twisted recursion (n-ab3a3c42fd section 1, encoding
indices): for `3 ∣ c + (2^h - 1)`,
`Twist (s+1) h c = (Bmean s / Bmean (s+1)) * sum_{i,j}
alpha_i alpha_j TwistZ s (h+j-i) (2^(j+1) * ((c + (2^h-1))/3))`.
The stage-12 correlation recursion is `c = 0`, `h` even. -/
theorem Twist_succ_eq_orbit (s h c : ℕ)
    (hc : 3 ∣ c + (2 ^ h - 1)) :
    Twist (s + 1) h c
      = ((Bmean s / Bmean (s + 1) : ℝ) : ℂ)
        * ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
            * TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * ((c + (2 ^ h - 1)) / 3)) := by
  have hB1 : (0 : ℝ) < Bsum (fZ (s + 1)) := Bsum_fZ_pos _
  have hB0 : (0 : ℝ) < Bsum (fZ s) := Bsum_fZ_pos s
  have hsum_eq : (∑ r ∈ Finset.range (2 * 3 ^ (s + 1)),
        phase (s + 1) c r
          * (F (s + 1) (r + h) * star (F (s + 1) r)))
      = 3 * ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
          * ((Bsum (fZ s) : ℂ)
            * TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * ((c + (2 ^ h - 1)) / 3))) := by
    have hN : 2 * 3 ^ (s + 1) = 3 * (2 * 3 ^ s) := by
      rw [pow_succ']; ring
    rw [hN, sum_range_triple]
    have hper : ∀ r : ℕ,
        phase (s + 1) c (r + 2 * 3 ^ s)
            * (F (s + 1) (r + 2 * 3 ^ s + h)
              * star (F (s + 1) (r + 2 * 3 ^ s)))
          = phase (s + 1) c r
            * (F (s + 1) (r + h) * star (F (s + 1) r)) := by
      intro r
      have e1 : r + 2 * 3 ^ s + h = (r + 2 * 3 ^ s) + h := by ring
      rw [e1, Twist_succ_term s (r + 2 * 3 ^ s) h c hc,
        Twist_succ_term s r h c hc, phase_add_period]
      congr 1
      have e2 : r + 2 * 3 ^ s + h = (r + h) + 2 * 3 ^ s := by ring
      rw [e2, Aop_add_period, Aop_add_period]
    have hterm : ∀ r : ℕ,
        phase (s + 1) c r * (F (s + 1) (r + h) * star (F (s + 1) r))
          + phase (s + 1) c (r + 2 * 3 ^ s)
            * (F (s + 1) (r + 2 * 3 ^ s + h)
              * star (F (s + 1) (r + 2 * 3 ^ s)))
          + phase (s + 1) c (r + 2 * (2 * 3 ^ s))
            * (F (s + 1) (r + 2 * (2 * 3 ^ s) + h)
              * star (F (s + 1) (r + 2 * (2 * 3 ^ s))))
        = 3 * (phase s ((c + (2 ^ h - 1)) / 3) r
            * (Aop (2 * 3 ^ s) (F s) (r + h)
              * star (Aop (2 * 3 ^ s) (F s) r))) := by
      intro r
      have h2per : phase (s + 1) c (r + 2 * (2 * 3 ^ s))
            * (F (s + 1) (r + 2 * (2 * 3 ^ s) + h)
              * star (F (s + 1) (r + 2 * (2 * 3 ^ s))))
          = phase (s + 1) c r
            * (F (s + 1) (r + h) * star (F (s + 1) r)) := by
        have e1 : r + 2 * (2 * 3 ^ s) = (r + 2 * 3 ^ s) + 2 * 3 ^ s := by
          ring
        rw [e1]
        exact (hper (r + 2 * 3 ^ s)).trans (hper r)
      rw [hper r, h2per, Twist_succ_term s r h c hc]
      ring
    rw [Finset.sum_congr rfl (fun r _ => hterm r), ← Finset.mul_sum,
      phase_Aop_prod_sum_gen]
  unfold Twist
  have hphase_eq : ∀ r : ℕ,
      Complex.exp (2 * Real.pi * Complex.I
          * (((c : ℝ) * (2 : ℝ) ^ r / (3 : ℝ) ^ (s + 1 + 1) : ℝ) : ℂ))
        = phase (s + 1) c r := fun r => rfl
  rw [Finset.sum_congr rfl (fun r _ => by rw [hphase_eq r]), hsum_eq]
  have hseries : (∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
        * ((Bsum (fZ s) : ℂ)
          * TwistZ s ((h : ℤ) + p.2 - p.1)
              (2 ^ (p.2 + 1) * ((c + (2 ^ h - 1)) / 3))))
      = (Bsum (fZ s) : ℂ)
        * ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
            * TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * ((c + (2 ^ h - 1)) / 3)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro p
    ring
  rw [hseries]
  unfold Bmean
  have hpow : (2 * 3 ^ (s + 1) : ℝ) = 3 * (2 * 3 ^ s) := by
    rw [pow_succ']; push_cast; ring
  have hcoef : (3 : ℂ) * (Bsum (fZ s) : ℂ) / (Bsum (fZ (s + 1)) : ℂ)
      = ((Bsum (fZ s) / (2 * 3 ^ s)
          / (Bsum (fZ (s + 1)) / (2 * 3 ^ (s + 1))) : ℝ) : ℂ) := by
    rw [hpow]
    push_cast
    field_simp [ne_of_gt hB1, ne_of_gt hB0]
  calc 3 * ((Bsum (fZ s) : ℂ)
        * ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
            * TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * ((c + (2 ^ h - 1)) / 3)))
        / (Bsum (fZ (s + 1)) : ℂ)
      = ((3 : ℂ) * (Bsum (fZ s) : ℂ) / (Bsum (fZ (s + 1)) : ℂ))
        * ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
            * TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * ((c + (2 ^ h - 1)) / 3)) := by ring
    _ = ((Bsum (fZ s) / (2 * 3 ^ s)
          / (Bsum (fZ (s + 1)) / (2 * 3 ^ (s + 1))) : ℝ) : ℂ)
        * ∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
            * TwistZ s ((h : ℤ) + p.2 - p.1)
                (2 ^ (p.2 + 1) * ((c + (2 ^ h - 1)) / 3)) := by rw [hcoef]

/-- Absolute form of the twisted recursion: the prefactor times
the generalized orbit sum.  Sup-norm iteration amplifies
(jackrichardson n-ab3a3c42fd), so this is a barrier statement,
not a smallness proof. -/
theorem norm_Twist_succ_le_genOrbitSum (s h c : ℕ)
    (hc : 3 ∣ c + (2 ^ h - 1)) :
    ‖Twist (s + 1) h c‖
      ≤ (Bmean s / Bmean (s + 1))
        * GenOrbitSum s h ((c + (2 ^ h - 1)) / 3) := by
  rw [Twist_succ_eq_orbit s h c hc, norm_mul, Complex.norm_real,
    Real.norm_eq_abs,
    abs_of_pos (div_pos (Bmean_pos s) (Bmean_pos (s + 1)))]
  apply mul_le_mul_of_nonneg_left _
    (le_of_lt (div_pos (Bmean_pos s) (Bmean_pos (s + 1))))
  calc ‖∑' p : ℕ × ℕ, ((alpha p.1 * alpha p.2 : ℝ) : ℂ)
          * TwistZ s ((h : ℤ) + p.2 - p.1)
              (2 ^ (p.2 + 1) * ((c + (2 ^ h - 1)) / 3))‖
      ≤ ∑' p : ℕ × ℕ, alpha p.1 * alpha p.2
          * ‖TwistZ s ((h : ℤ) + p.2 - p.1)
              (2 ^ (p.2 + 1) * ((c + (2 ^ h - 1)) / 3))‖ := by
        refine le_trans (norm_tsum_le_tsum_norm ?_) ?_
        · apply Summable.of_norm_bounded
            (summable_genOrbitSum_terms s h ((c + (2 ^ h - 1)) / 3))
          intro p
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg
              (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2)),
            abs_of_nonneg (mul_nonneg
              (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))
              (norm_nonneg _))]
        · apply Summable.tsum_le_tsum _ _
            (summable_genOrbitSum_terms s h ((c + (2 ^ h - 1)) / 3))
          · intro p
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg
                (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))]
          · apply Summable.of_norm_bounded
              (summable_genOrbitSum_terms s h ((c + (2 ^ h - 1)) / 3))
            intro p
            rw [norm_norm, norm_mul, Complex.norm_real,
              Real.norm_eq_abs,
              abs_of_nonneg
                (mul_nonneg (alpha_nonneg p.1) (alpha_nonneg p.2))]
    _ = GenOrbitSum s h ((c + (2 ^ h - 1)) / 3) := rfl

/-- Orbit twists are positive dyadic multiples, bounded below by
`2` at head shifts: the recursion never samples the
near-diagonal twist `-(2^h - 1)` (n-ab3a3c42fd section 4
positivity, initial orbit). -/
theorem two_le_orbit_twist {h j : ℕ} (hh : 2 ≤ h) :
    2 ≤ 2 ^ (j + 1) * ((2 ^ h - 1) / 3) := by
  have hK : 1 ≤ (2 ^ h - 1) / 3 := by
    apply Nat.one_le_div_iff (by norm_num) |>.mpr
    have : 4 ≤ 2 ^ h := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
    omega
  calc (2 : ℕ) = 2 ^ 1 * 1 := by norm_num
    _ ≤ 2 ^ (j + 1) * ((2 ^ h - 1) / 3) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hK


end Instantiate


#print axioms Corr_one_two
#print axioms not_head_bound_one
#print axioms norm_Twist_le_one
#print axioms Twist_eq_zero_of_not_dvd
#print axioms Twist_zero_re
#print axioms seven_mul_Bmean_succ_div_eq_Eof
#print axioms seven_mul_Bmean_succ_div_le_of_head
#print axioms Bmean_pos
#print axioms autocorr_fZ_odd

#print axioms Corr_succ_eq_orbit
#print axioms abs_Corr_succ_le_orbitSum
#print axioms TwistZ_orbit_eq_zero_h2
#print axioms TwistZ_orbit_eq_zero_h4
#print axioms TwistZ_orbit_eq_zero_h0
#print axioms OrbitSum_le_one
#print axioms OrbitSum_le_twelve_div_49_of_h2
#print axioms OrbitSum_le_twelve_div_49_of_h4
#print axioms OrbitSum_le_twentyfive_div_49_of_h0
#print axioms OrbitSum_head_le_twelve_div_49
#print axioms OrbitSum_six_le_twentyfive_div_49
#print axioms head_le_of_orbitSum
#print axioms GenOrbitSum_le_one
#print axioms orbit_inner_sum_gen
#print axioms phase_Aop_prod_sum_gen
#print axioms Twist_succ_term
#print axioms Twist_succ_eq_orbit
#print axioms norm_Twist_succ_le_genOrbitSum
#print axioms two_le_orbit_twist

end FlatGaussTwistRecursion
