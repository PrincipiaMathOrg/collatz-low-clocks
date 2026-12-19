import Mathlib

/-!
# Convexity, kernel weights, and criticality of the twisted recursion

Standalone formalization of the proved mechanisms in think107
(`worker-w10a-think107/REPORT.md`, §§2–4), for Principia Collatz Lean part
`lean-6028cd420b20` "Formalize convexity kernel criticality".

Setting (think92–107): `b = log 2 / log 3`, `a = 1 - b`,
`γ = log (b/a) / log 3`, `r = √(a/b)`, and `B_t` is a nonnegative kernel
combination `∑_j W_j Φ_j` of Fourier magnitudes `Φ_j = |S_t(j/512)|` of the
Psi-weighted pair measure, where `S_t(ξ) = E[e^{2πiξE}]` is linear in the
distribution.  What is proved here:

* **Convexity / extreme points (§2).**  For any finite state space, kernel
  weights `W_j ≥ 0` and complex component values `z_{j,i}`, the quantity
  `B(μ) = ∑_j W_j ‖∑_i μ_i z_{j,i}‖` satisfies
  `B(μ) ≤ ∑_i μ_i B(δ_i)` for every distribution `μ`; hence some single
  state attains the maximum over all distributions:
  `sup_μ B(μ) = sup_i B(δ_i)`.  So no finite-block transfer-operator norm
  bound uniform over abstract states can beat the worst single state; the
  reachable distribution's inter-component phase cancellation is essential.
  A two-state example shows the inequality is strict in general
  (complete cancellation: `B(μ) = 0` while `∑ μ_i B(δ_i) = 1`).
* **Kernel floor and Parseval collision bound (§4).**  `B ≥ W_0` (since
  `Φ_0 = 1`), so `B_t` cannot decay to `0`.  For a distribution `p` on
  `Fin 512` with Fourier transform `Φ_j = ∑_e p_e ω^{je}`,
  `ω = e^{2πi/512}`, Parseval holds exactly:
  `∑_j ‖Φ_j‖² = 512 ∑_e p_e²`.  Combined with Cauchy–Schwarz and the
  numerically audited kernel bounds `W_0 ≤ 0.002214`,
  `∑_{j≠0} W_j² ≤ 0.047296²` (think107 `kernel.txt`: `W_0 ≈ 0.0022135`,
  `√(∑_{j≠0} W_j²) ≈ 0.0472960`), a collision bound
  `∑_e p_e² ≤ 0.00394` implies `B ≤ 0.05`.  (The rounded constant
  `0.00395` in think107 is marginally insufficient at these kernel bounds;
  `0.00394` is used.)  The kernel bounds themselves are hypotheses here:
  they are a finite numerical audit of `g(x) = (1-x²)²₊`, not proved in
  this file.
* **Criticality (§3).**  With `λ = 1/(a·2^γ)`, the large-`|z|` branch
  weights are exactly critical: even-`E` branches have weights
  `λb²(2/3)^γ = b` and `λa²2^γ = a` (total `a + b = 1`), odd-`E` branches
  have equal weights `λab(2/3)^γ/r = λab2^γ r = √(ab)` (total
  `2√(ab) < 1`).  The even-branch log-frequency drift is exactly zero,
  `b·log(3/2) - a·log 2 = 0`, and the odd-branch drift
  `(log(3/2) - log 2)/2` is negative (toward `ξ = 0`, where `S = 1`).
  Hence there is no frequency-drift contraction to exploit.

What is NOT proved: `sup_t B_t ≤ 0.05` for the actual reachable measure
(numerics only, think107 §5), the collision bound `∑_e p_e² ≤ 0.00394`,
the kernel-weight audit, entry-spread bounds for the slow state classes,
and consequently neither `noDivergentOrbit` nor `noNontrivialCycle` is
discharged.  No callback claim is made.
-/

namespace CollatzConjecture.ConvexityKernel

open Finset Complex

/-! ## 1. Convexity and extreme points -/

/-- `B(μ) = ∑_j W_j ‖∑_i μ_i z_{j,i}‖`: a nonnegative kernel combination of
Fourier magnitudes, where the complex Fourier value is linear in `μ`. -/
noncomputable def Bval {ι J : Type*} [Fintype ι] [Fintype J]
    (W : J → ℝ) (z : J → ι → ℂ) (μ : ι → ℝ) : ℝ :=
  ∑ j, W j * ‖∑ i, (μ i : ℂ) * z j i‖

/-- `B(δ_i) = ∑_j W_j ‖z_{j,i}‖`, the value at a single state. -/
noncomputable def Bsingle {ι J : Type*} [Fintype J]
    (W : J → ℝ) (z : J → ι → ℂ) (i : ι) : ℝ :=
  ∑ j, W j * ‖z j i‖

/-- Convexity: `B(μ) ≤ ∑_i μ_i B(δ_i)` for nonnegative weights `W` and
nonnegative `μ`.  This is the triangle inequality applied frequency by
frequency; it discards exactly the inter-component phase cancellation. -/
theorem Bval_le_sum {ι J : Type*} [Fintype ι] [Fintype J]
    {W : J → ℝ} {z : J → ι → ℂ} {μ : ι → ℝ}
    (hW : ∀ j, 0 ≤ W j) (hμ : ∀ i, 0 ≤ μ i) :
    Bval W z μ ≤ ∑ i, μ i * Bsingle W z i := by
  have hterm : ∀ j, W j * ‖∑ i, (μ i : ℂ) * z j i‖
      ≤ ∑ i, μ i * (W j * ‖z j i‖) := by
    intro j
    have htri : ‖∑ i, (μ i : ℂ) * z j i‖ ≤ ∑ i, μ i * ‖z j i‖ := by
      refine le_trans (norm_sum_le _ _) (sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      simp [abs_of_nonneg (hμ i)]
    calc W j * ‖∑ i, (μ i : ℂ) * z j i‖
        ≤ W j * ∑ i, μ i * ‖z j i‖ :=
          mul_le_mul_of_nonneg_left htri (hW j)
      _ = ∑ i, μ i * (W j * ‖z j i‖) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
  calc Bval W z μ ≤ ∑ j, ∑ i, μ i * (W j * ‖z j i‖) :=
        sum_le_sum fun j _ => hterm j
    _ = ∑ i, μ i * Bsingle W z i := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by
          rw [Bsingle, mul_sum]

/-- `B` at a point mass is the single-state value. -/
theorem Bval_delta {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]
    (W : J → ℝ) (z : J → ι → ℂ) (i : ι) :
    Bval W z (fun k => if k = i then 1 else 0) = Bsingle W z i := by
  unfold Bval Bsingle
  refine sum_congr rfl fun j _ => ?_
  congr 1
  rw [sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- Extreme-point identity: some single state attains the maximum of `B`
over all distributions.  Hence `sup_μ B(μ) = sup_i B(δ_i)`, and no block
operator-norm bound uniform over abstract states can do better than the
worst single state (think107 §2). -/
theorem exists_state_max {ι J : Type*} [Fintype ι] [Fintype J] [Nonempty ι]
    [DecidableEq ι] {W : J → ℝ} {z : J → ι → ℂ} (hW : ∀ j, 0 ≤ W j) :
    ∃ i : ι, (∀ μ : ι → ℝ, (∀ k, 0 ≤ μ k) → ∑ k, μ k = 1 →
        Bval W z μ ≤ Bsingle W z i) ∧
      Bval W z (fun k => if k = i then 1 else 0) = Bsingle W z i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (Bsingle W z)
    ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
  refine ⟨i, fun μ hμ hsum => ?_, Bval_delta W z i⟩
  refine le_trans (Bval_le_sum hW hμ) ?_
  calc ∑ k, μ k * Bsingle W z k
      ≤ ∑ k, μ k * Bsingle W z i :=
        sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hi k (Finset.mem_univ k)) (hμ k)
    _ = Bsingle W z i := by rw [← sum_mul, hsum, one_mul]

/-- Phase cancellation is real: two states with opposite phases give
`B(μ) = 0` for the equal mixture while `∑_i μ_i B(δ_i) = 1`.  Any
componentwise (absolute-value) propagation of `B` over a block loses this
cancellation entirely. -/
theorem phase_cancellation_example :
    Bval (fun _ : Unit => (1 : ℝ))
        (fun (_ : Unit) (b : Bool) => if b then (1 : ℂ) else -1)
        (fun _ : Bool => (1 / 2 : ℝ)) = 0 ∧
    ∑ b : Bool, (1 / 2 : ℝ) *
        Bsingle (fun _ : Unit => (1 : ℝ))
          (fun (_ : Unit) (b : Bool) => if b then (1 : ℂ) else -1) b = 1 := by
  refine ⟨?_, ?_⟩ <;> simp [Bval, Bsingle] <;> norm_num

/-! ## 2. Kernel floor, Parseval, and the collision sufficient condition -/

/-- The primitive 512th root of unity `ω = e^{2πi/512}`. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (512 : ℕ))

/-- Fourier transform of a distribution `p` on `Fin 512`:
`Φ_j = ∑_e p_e ω^{je}`. -/
noncomputable def Phi (p : Fin 512 → ℝ) (j : Fin 512) : ℂ :=
  ∑ e, (p e : ℂ) * ω ^ ((j.val * e.val : ℕ) : ℤ)

theorem isPrimitiveRoot_ω : IsPrimitiveRoot ω 512 :=
  Complex.isPrimitiveRoot_exp 512 (by norm_num)

theorem ω_pow_512 : ω ^ ((512 : ℕ) : ℤ) = 1 :=
  (isPrimitiveRoot_ω.zpow_eq_one_iff_dvd _).mpr (dvd_refl _)

theorem norm_ω : ‖ω‖ = 1 := by
  unfold ω
  rw [Complex.norm_exp]
  simp

theorem conj_ω : (starRingEnd ℂ) ω = ω⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ω]
  norm_num

theorem conj_ω_zpow (k : ℤ) : (starRingEnd ℂ) (ω ^ k) = ω ^ (-k) := by
  have h : (starRingEnd ℂ) (ω ^ k) = ((starRingEnd ℂ) ω) ^ k :=
    map_zpow₀ (starRingEnd ℂ) ω k
  rw [h, conj_ω, inv_zpow, ← zpow_neg]

set_option maxRecDepth 4000 in
/-- Orthogonality: `∑_{j<512} (ω^d)^j = 512` if `512 ∣ d`, else `0`. -/
theorem sum_ω_pow (d : ℤ) :
    ∑ j : Fin 512, (ω ^ d) ^ (j.val : ℤ) = if 512 ∣ d then 512 else 0 := by
  by_cases hd : (512 : ℤ) ∣ d
  · rw [if_pos hd]
    have hωd : ω ^ d = 1 := (isPrimitiveRoot_ω.zpow_eq_one_iff_dvd d).mpr hd
    simp [hωd]
  · rw [if_neg hd]
    have hωd : ω ^ d ≠ 1 := by
      intro h1
      exact hd ((isPrimitiveRoot_ω.zpow_eq_one_iff_dvd d).mp h1)
    have hgeom : ∑ j : Fin 512, (ω ^ d) ^ j.val
        = ((ω ^ d) ^ 512 - 1) / (ω ^ d - 1) := by
      rw [Finset.sum_fin_eq_sum_range]
      exact geom_sum_eq hωd 512
    have hpow : (ω ^ d) ^ 512 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, ω_pow_512, one_zpow]
    have hcast : ∀ j : Fin 512, (ω ^ d) ^ (j.val : ℤ) = (ω ^ d) ^ j.val :=
      fun j => by rw [zpow_natCast]
    rw [sum_congr rfl (fun j _ => hcast j), hgeom, hpow]
    simp

/-- Parseval: `∑_j ‖Φ_j‖² = 512 ∑_e p_e²`.  The right side is `512` times
the collision probability `∑_e p_e² = Prob(E = E' mod 512)`. -/
theorem parseval (p : Fin 512 → ℝ) :
    ∑ j, ‖Phi p j‖ ^ 2 = 512 * ∑ e, (p e) ^ 2 := by
  have hcomplex : ((∑ j, ‖Phi p j‖ ^ 2 : ℝ) : ℂ)
      = ((512 * ∑ e, (p e) ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ j : Fin 512, ((‖Phi p j‖ ^ 2 : ℝ) : ℂ)
        = Phi p j * (starRingEnd ℂ) (Phi p j) := by
      intro j
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum]
    simp_rw [hnorm]
    -- Expand the product and collect the geometric sum over `j`.
    have hexpand : ∀ j : Fin 512, Phi p j * (starRingEnd ℂ) (Phi p j)
        = ∑ e, ∑ f, ((p e * p f : ℝ) : ℂ)
            * (ω ^ ((e.val : ℤ) - (f.val : ℤ))) ^ (j.val : ℤ) := by
      intro j
      unfold Phi
      rw [map_sum, Finset.sum_mul_sum]
      refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_ω_zpow]
      have hωne : ω ≠ 0 := by
        intro hω0
        have hnorm := norm_ω
        rw [hω0] at hnorm
        simp at hnorm
      push_cast
      rw [show (ω ^ ((e.val : ℤ) - (f.val : ℤ))) ^ (j.val : ℤ)
            = ω ^ ((j.val : ℤ) * (e.val : ℤ)
              + -((j.val : ℤ) * (f.val : ℤ))) by
          rw [← zpow_mul]
          congr 1
          ring]
      have hkey : ω ^ ((j.val : ℤ) * (e.val : ℤ))
            * ω ^ (-((j.val : ℤ) * (f.val : ℤ)))
          = ω ^ ((j.val : ℤ) * (e.val : ℤ)
              + -((j.val : ℤ) * (f.val : ℤ))) :=
        (zpow_add₀ hωne _ _).symm
      calc (p e : ℂ) * ω ^ ((j.val : ℤ) * (e.val : ℤ))
            * ((p f : ℂ) * ω ^ (-((j.val : ℤ) * (f.val : ℤ))))
          = ((p e : ℂ) * (p f : ℂ))
              * (ω ^ ((j.val : ℤ) * (e.val : ℤ))
                * ω ^ (-((j.val : ℤ) * (f.val : ℤ)))) := by ring
        _ = (p e : ℂ) * (p f : ℂ)
              * ω ^ ((j.val : ℤ) * (e.val : ℤ)
                + -((j.val : ℤ) * (f.val : ℤ))) := by
            rw [hkey]
    simp_rw [hexpand]
    rw [sum_comm]
    have hswap : (∑ e, ∑ j : Fin 512, ∑ f, ((p e * p f : ℝ) : ℂ)
          * (ω ^ ((e.val : ℤ) - (f.val : ℤ))) ^ (j.val : ℤ))
        = ∑ e, ∑ f, ((p e * p f : ℝ) : ℂ)
            * ∑ j : Fin 512,
              (ω ^ ((e.val : ℤ) - (f.val : ℤ))) ^ (j.val : ℤ) := by
      refine sum_congr rfl fun e _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun f _ => (Finset.mul_sum ..).symm
    rw [hswap]
    simp_rw [sum_ω_pow]
    have hdiag : ∀ e f : Fin 512,
        ((p e * p f : ℝ) : ℂ)
            * (if (512 : ℤ) ∣ (e.val : ℤ) - (f.val : ℤ) then 512 else 0)
        = if e = f then ((p e * p e : ℝ) : ℂ) * 512 else 0 := by
      intro e f
      by_cases hef : e = f
      · subst hef
        simp
      · have hndvd : ¬ (512 : ℤ) ∣ (e.val : ℤ) - (f.val : ℤ) := by
          rintro ⟨k, hk⟩
          have he := e.isLt
          have hf := f.isLt
          have hval : e.val = f.val := by omega
          exact hef (Fin.ext hval)
        simp [hef, hndvd]
    simp_rw [hdiag]
    have hcollapse : ∀ e : Fin 512,
        (∑ f, if e = f then ((p e * p e : ℝ) : ℂ) * 512 else 0)
        = ((p e * p e : ℝ) : ℂ) * 512 := by
      intro e
      rw [sum_eq_single e]
      · simp
      · intro f _ hf
        simp [Ne.symm hf]
      · simp
    simp_rw [hcollapse]
    push_cast
    rw [Finset.mul_sum]
    refine sum_congr rfl fun e _ => ?_
    ring
  exact_mod_cast hcomplex

/-- `Φ_0 = 1` for a distribution `p`. -/
theorem Phi_zero {p : Fin 512 → ℝ} (hp : ∑ e, p e = 1) : Phi p 0 = 1 := by
  unfold Phi
  simp only [Fin.val_zero, zero_mul, Nat.cast_zero, zpow_zero, mul_one]
  rw [← Complex.ofReal_sum, hp, Complex.ofReal_one]

/-- Kernel floor: `W_0 ≤ B`, since `Φ_0 = 1` and all terms are
nonnegative.  In particular `B_t` cannot decay to `0` (think107 §4). -/
theorem kernel_floor {p : Fin 512 → ℝ} {W : Fin 512 → ℝ}
    (hp : ∑ e, p e = 1) (hW : ∀ j, 0 ≤ W j) :
    W 0 ≤ ∑ j, W j * ‖Phi p j‖ := by
  have h0 : W 0 * ‖Phi p 0‖ = W 0 := by rw [Phi_zero hp]; simp
  rw [← h0]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hW j) (norm_nonneg _))
    (Finset.mem_univ 0)

set_option maxRecDepth 4000 in
/-- Collision sufficient condition (think107 §4): given the audited kernel
bounds `W_0 ≤ 0.002214` and `∑_{j≠0} W_j² ≤ 0.047296²` as hypotheses, a
collision bound `∑_e p_e² ≤ 0.00394` implies `B = ∑_j W_j ‖Φ_j‖ ≤ 0.05`,
by Parseval and Cauchy–Schwarz.  The kernel bounds and the collision
bound for the reachable measure are not proved here. -/
theorem B_le_of_collision {p : Fin 512 → ℝ} {W : Fin 512 → ℝ}
    (hp : ∑ e, p e = 1) (hW : ∀ j, 0 ≤ W j)
    (hW0 : W 0 ≤ 2214 / 1000000)
    (hWsq : ∑ j ∈ Finset.univ.erase 0, (W j) ^ 2 ≤ (47296 / 1000000) ^ 2)
    (hcoll : ∑ e, (p e) ^ 2 ≤ 394 / 100000) :
    ∑ j, W j * ‖Phi p j‖ ≤ 1 / 20 := by
  have hsplit : ∑ j, W j * ‖Phi p j‖
      = W 0 + ∑ j ∈ Finset.univ.erase 0, W j * ‖Phi p j‖ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
      Phi_zero hp]
    simp
  -- Parseval bound on the nonzero frequencies.
  have hparse := parseval p
  have hPhi0 : ‖Phi p 0‖ ^ 2 = 1 := by rw [Phi_zero hp]; simp
  have hsplit_sq : ∑ j, ‖Phi p j‖ ^ 2
      = 1 + ∑ j ∈ Finset.univ.erase 0, ‖Phi p j‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), hPhi0]
  have htail_sq : ∑ j ∈ Finset.univ.erase 0, ‖Phi p j‖ ^ 2
      ≤ 101728 / 100000 := by
    rw [hsplit_sq] at hparse
    linarith
  -- Cauchy–Schwarz on the tail.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase 0) W
    (fun j => ‖Phi p j‖)
  have htail_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase 0, W j * ‖Phi p j‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hW j) (norm_nonneg _)
  have htail_le : ∑ j ∈ Finset.univ.erase 0, W j * ‖Phi p j‖
      ≤ 47786 / 1000000 := by
    by_contra hgt
    push Not at hgt
    have hsq_gt : (47786 / 1000000 : ℝ) ^ 2
        < (∑ j ∈ Finset.univ.erase 0, W j * ‖Phi p j‖) ^ 2 := by
      have hmul := mul_lt_mul'' hgt hgt
        (by positivity : (0 : ℝ) ≤ 47786 / 1000000)
        (by positivity : (0 : ℝ) ≤ 47786 / 1000000)
      rwa [sq, sq]
    have hbound : (∑ j ∈ Finset.univ.erase 0, (W j) ^ 2)
          * ∑ j ∈ Finset.univ.erase 0, ‖Phi p j‖ ^ 2
        ≤ (47296 / 1000000 : ℝ) ^ 2 * (101728 / 100000) := by
      apply mul_le_mul hWsq htail_sq
        (Finset.sum_nonneg fun j _ => sq_nonneg _)
        (le_trans (Finset.sum_nonneg fun j _ => sq_nonneg _) hWsq)
    have hnum : (47296 / 1000000 : ℝ) ^ 2 * (101728 / 100000)
        < (47786 / 1000000) ^ 2 := by norm_num
    linarith [le_trans hcs hbound]
  rw [hsplit]
  linarith

/-! ## 3. Criticality of the twisted recursion -/

/-- `b = log 2 / log 3 ≈ 0.63093`. -/
noncomputable def b : ℝ := Real.log 2 / Real.log 3

/-- `a = 1 - b ≈ 0.36907`. -/
noncomputable def a : ℝ := 1 - b

/-- `γ = log (b/a) / log 3 ≈ 0.48808`, so `3^γ = b/a`. -/
noncomputable def gamma : ℝ := Real.log (b / a) / Real.log 3

/-- `r = √(a/b) ≈ 0.76483`. -/
noncomputable def r : ℝ := Real.sqrt (a / b)

/-- `λ = 1/(a·2^γ) ≈ 1.93181`, the common branch-weight normalization. -/
noncomputable def lam : ℝ := 1 / (a * (2 : ℝ) ^ gamma)

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem b_pos : 0 < b := div_pos log2_pos log3_pos

theorem b_lt_one : b < 1 := by
  unfold b
  rw [div_lt_one log3_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem a_pos : 0 < a := by unfold a; linarith [b_lt_one]

theorem a_add_b : a + b = 1 := by unfold a; ring

/-- `b > 1/2`, i.e. `a < b`: since `2 log 2 = log 4 > log 3`. -/
theorem half_lt_b : 1 / 2 < b := by
  unfold b
  rw [lt_div_iff₀ log3_pos]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : Real.log ((2 : ℝ) ^ 2) = 2 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    norm_num at this
    linarith
  have h34 : Real.log 3 < Real.log 4 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

theorem a_lt_b : a < b := by
  have := half_lt_b
  unfold a
  linarith

/-- The design identity `3^γ = b/a`. -/
theorem three_rpow_gamma : (3 : ℝ) ^ gamma = b / a := by
  unfold gamma
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3)]
  have h : Real.log 3 * (Real.log (b / a) / Real.log 3) = Real.log (b / a) := by
    field_simp
  rw [h, Real.exp_log (div_pos b_pos a_pos)]

theorem two_rpow_gamma_pos : (0 : ℝ) < (2 : ℝ) ^ gamma :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Even-`E` halving branch weight: `λa²2^γ = a`. -/
theorem even_halving_weight : lam * a ^ 2 * (2 : ℝ) ^ gamma = a := by
  unfold lam
  field_simp [a_pos.ne', two_rpow_gamma_pos.ne']

/-- Even-`E` tripling branch weight: `λb²(2/3)^γ = b`. -/
theorem even_tripling_weight :
    lam * b ^ 2 * ((2 / 3 : ℝ)) ^ gamma = b := by
  have hdiv : ((2 / 3 : ℝ)) ^ gamma
      = (2 : ℝ) ^ gamma / (b / a) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), three_rpow_gamma]
  rw [hdiv]
  unfold lam
  field_simp [a_pos.ne', b_pos.ne', two_rpow_gamma_pos.ne']

/-- Even branches are exactly critical: total weight `a + b = 1`. -/
theorem even_total_weight :
    lam * b ^ 2 * ((2 / 3 : ℝ)) ^ gamma
      + lam * a ^ 2 * (2 : ℝ) ^ gamma = 1 := by
  rw [even_tripling_weight, even_halving_weight]
  have hsum := a_add_b
  linarith

/-- Odd-`E` halving branch weight: `λab2^γ r = √(ab)`. -/
theorem odd_halving_weight :
    lam * a * b * (2 : ℝ) ^ gamma * r = Real.sqrt (a * b) := by
  have hlam : lam * a * b * (2 : ℝ) ^ gamma = b := by
    unfold lam
    field_simp [a_pos.ne', b_pos.ne', two_rpow_gamma_pos.ne']
  calc lam * a * b * (2 : ℝ) ^ gamma * r
      = b * r := by
        have hrw : lam * a * b * (2 : ℝ) ^ gamma * r
            = (lam * a * b * (2 : ℝ) ^ gamma) * r := by ring
        rw [hrw, hlam]
    _ = Real.sqrt (b ^ 2) * Real.sqrt (a / b) := by
        unfold r
        rw [Real.sqrt_sq (le_of_lt b_pos)]
    _ = Real.sqrt (a * b) := by
        rw [← Real.sqrt_mul (sq_nonneg b)]
        congr 1
        field_simp [b_pos.ne']

/-- Odd-`E` tripling branch weight equals the halving weight:
`λab(2/3)^γ/r = √(ab)`.  The odd split is exactly equal. -/
theorem odd_tripling_weight :
    lam * a * b * ((2 / 3 : ℝ)) ^ gamma / r = Real.sqrt (a * b) := by
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos a_pos b_pos)
  have hkey : ((2 / 3 : ℝ)) ^ gamma = (2 : ℝ) ^ gamma * r ^ 2 := by
    rw [Real.div_rpow (by norm_num) (by norm_num), three_rpow_gamma]
    unfold r
    rw [Real.sq_sqrt (le_of_lt (div_pos a_pos b_pos))]
    field_simp [a_pos.ne', b_pos.ne']
  rw [hkey]
  calc lam * a * b * ((2 : ℝ) ^ gamma * r ^ 2) / r
      = lam * a * b * (2 : ℝ) ^ gamma * r := by
        rw [div_eq_iff hr_pos.ne']
        ring
    _ = Real.sqrt (a * b) := odd_halving_weight

/-- Odd branches total `2√(ab) < 1`: strictly subcritical in mass, with an
exactly equal split. -/
theorem odd_total_lt_one :
    lam * a * b * ((2 / 3 : ℝ)) ^ gamma / r
      + lam * a * b * (2 : ℝ) ^ gamma * r < 1 := by
  rw [odd_tripling_weight, odd_halving_weight]
  have hab : a * b < 1 / 4 := by
    have hsq : 0 < (a - b) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt a_lt_b))
    have hsum := a_add_b
    nlinarith
  have hsqrt : Real.sqrt (a * b) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1 / 2)]
    nlinarith
  linarith

/-- Zero even-branch log-frequency drift:
`b·log(3/2) - a·log 2 = 0` exactly.  Tripling multiplies frequency by
`3/2`, halving by `1/2`, with weights `b` and `a`; there is no drift of
`ξ` toward a region where decay is known. -/
theorem even_drift_zero : b * Real.log (3 / 2) - a * Real.log 2 = 0 := by
  have hlog : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hb : b * Real.log 3 = Real.log 2 := by
    unfold b
    field_simp
  unfold a
  rw [hlog]
  linarith [hb]

/-- Odd-branch log-frequency drift is negative: the equal split drifts
toward `ξ = 0`, where `S = 1`, not away from it. -/
theorem odd_drift_neg : (Real.log (3 / 2 : ℝ) - Real.log 2) / 2 < 0 := by
  have h : Real.log (3 / 2 : ℝ) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

#print axioms CollatzConjecture.ConvexityKernel.exists_state_max
#print axioms CollatzConjecture.ConvexityKernel.parseval
#print axioms CollatzConjecture.ConvexityKernel.B_le_of_collision
#print axioms CollatzConjecture.ConvexityKernel.even_total_weight
#print axioms CollatzConjecture.ConvexityKernel.even_drift_zero


end CollatzConjecture.ConvexityKernel
