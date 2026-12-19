import Mathlib
import Collatz.Community.Ledger.IPMContraction

/-!
# IPM centre corollary and the Möbius γ recursion

Source: thinking-f n-d67bd4fed8 §3 and n-feb4d00384 §2–3; part lean-43adeaf5cb6b, amending the
corollary of lean-98e7938c41a4 (`Collatz.Community.Ledger.IPMContraction`, whose `push` and
`contraction` are used here).

Setting as in `IPMContraction`: finite `X`, kernel `K : X → X → ℝ`, `push K μ y = ∑ x, μ x K x y`,
a class `F` of observables with approximate adjoint invariance (factor `η`, defect `δ`). An
`F`-bound `D` for `(μ, ν)` means `|∑ (μ - ν) h| ≤ D` for every `h ∈ F`.

**(1) Centre corollary.** With centre defect `|∑ (push K c - c) f| ≤ ε_c` on `F`:
* `centre_step`: an `F`-bound `D` for `(μ, c)` gives the bound `η D + 2δ + ε_c` for `(Kμ, c)`.
* `centre_iterate` (sub-stochastic `K`, `η < 1`): `(Kⁿμ, c)` has `F`-bound
  `ηⁿ D₀ + R (1 - ηⁿ)` with `R = (2δ + ε_c)/(1 - η)`;
  `centre_eventually`: for every `ε > 0`, eventually `≤ R + ε` (the `limsup ≤ R` form);
  `centre_ball`: every radius `R' ≥ R` with `D₀ ≤ R'` is invariant.
* `diameter_iterate`: without a centre, `(Kⁿμ, Kⁿν)` has `F`-bound
  `ηⁿ D₀ + (2δ/(1-η)) (1 - ηⁿ)` (the centre-free diameter form).

**(2) Möbius recursion.** For `g, s : X → ℝ` with
`|(K g)(x) - (a_g g x + b_g s x)| ≤ δ_g` and `|(K s)(x) - (a_s g x + b_s s x)| ≤ δ_s`, a
sub-probability `μ`, `γ = μ(g)/μ(s)` and `γ' = (Kμ)(g)/(Kμ)(s)`:
* `mobius_identity` (exact): `γ' - (a_g γ + b_g)/(a_s γ + b_s) = (e_g - γ' e_s)/(μ(s)(a_s γ + b_s))`
  with `e_g = ∑ μ r_g`, `e_s = ∑ μ r_s` the averaged residuals;
* `mobius_bound`: `|γ' - (a_g γ + b_g)/(a_s γ + b_s)| ≤ (δ_g + |γ'| δ_s)/(μ(s) |a_s γ + b_s|)`
  (the part's denominator, confirmed); `mobius_bound_S`: the same with `μ(s) ≥ S > 0`;
* `gamma'_mem_Icc` and `mobius_bound_of_le`: if `K ≥ 0`, `μ ≥ 0`, `0 ≤ g ≤ s` then `0 ≤ γ' ≤ 1`,
  so the bound is at most `(δ_g + δ_s)/(μ(s) |a_s γ + b_s|)`.
-/

namespace IPMCentreMobius

open Finset IPMContraction

variable {X : Type*} [Fintype X]

/-- Sub-stochastic kernels preserve nonnegativity. -/
theorem push_nonneg {K : X → X → ℝ} (hK : ∀ x y, 0 ≤ K x y) {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) : ∀ y, 0 ≤ push K μ y :=
  fun y => sum_nonneg (fun x _ => mul_nonneg (hμ x) (hK x y))

/-- Sub-stochastic kernels preserve total mass `≤ 1`. -/
theorem push_sum_le {K : X → X → ℝ} (hK1 : ∀ x, ∑ y, K x y ≤ 1)
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x ≤ 1) : ∑ y, push K μ y ≤ 1 := by
  unfold push
  rw [sum_comm]
  calc ∑ x, ∑ y, μ x * K x y = ∑ x, μ x * ∑ y, K x y := by simp only [mul_sum]
    _ ≤ ∑ x, μ x * 1 := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hK1 x) (hμ x))
    _ = ∑ x, μ x := by simp only [mul_one]
    _ ≤ 1 := hμ1

/-- **(1) Centre step.** `d(Kμ, c) ≤ η d(μ, c) + 2δ + ε_c`. -/
theorem centre_step {F : Set (X → ℝ)} {K : X → X → ℝ} {η δ εc D : ℝ} {μ c : X → ℝ}
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hμ : ∀ x, 0 ≤ μ x) (hc : ∀ x, 0 ≤ c x)
    (hμ1 : ∑ x, μ x ≤ 1) (hc1 : ∑ x, c x ≤ 1)
    (hD : ∀ h ∈ F, |∑ x, (μ x - c x) * h x| ≤ D)
    (happrox : ∀ f ∈ F, ∃ h ∈ F, ∃ r : X → ℝ,
      (∀ x, (∑ y, K x y * f y) = η * h x + r x) ∧ ∀ x, |r x| ≤ δ)
    (hcentre : ∀ f ∈ F, |∑ y, (push K c y - c y) * f y| ≤ εc) :
    ∀ f ∈ F, |∑ y, (push K μ y - c y) * f y| ≤ η * D + 2 * δ + εc := by
  intro f hf
  have h1 := contraction hη hδ hμ hc hμ1 hc1 hD happrox f hf
  have h2 := hcentre f hf
  have hsplit : ∑ y, (push K μ y - c y) * f y =
      ∑ y, (push K μ y - push K c y) * f y + ∑ y, (push K c y - c y) * f y := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun y _ => by ring)
  rw [hsplit]
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **(1) Iterated centre bound.** -/
theorem centre_iterate {F : Set (X → ℝ)} {K : X → X → ℝ} {η δ εc D₀ : ℝ} {μ c : X → ℝ}
    (hη : 0 ≤ η) (hη1 : η < 1) (hδ : 0 ≤ δ) (hK : ∀ x y, 0 ≤ K x y)
    (hK1 : ∀ x, ∑ y, K x y ≤ 1) (hμ : ∀ x, 0 ≤ μ x) (hc : ∀ x, 0 ≤ c x)
    (hμ1 : ∑ x, μ x ≤ 1) (hc1 : ∑ x, c x ≤ 1)
    (hD : ∀ h ∈ F, |∑ x, (μ x - c x) * h x| ≤ D₀)
    (happrox : ∀ f ∈ F, ∃ h ∈ F, ∃ r : X → ℝ,
      (∀ x, (∑ y, K x y * f y) = η * h x + r x) ∧ ∀ x, |r x| ≤ δ)
    (hcentre : ∀ f ∈ F, |∑ y, (push K c y - c y) * f y| ≤ εc) (n : ℕ) :
    ∀ f ∈ F, |∑ y, ((push K)^[n] μ y - c y) * f y| ≤
      η ^ n * D₀ + (2 * δ + εc) / (1 - η) * (1 - η ^ n) := by
  have h1η : (1 - η) ≠ 0 := by linarith
  have hR : (1 - η) * ((2 * δ + εc) / (1 - η)) = 2 * δ + εc := by field_simp
  suffices H : (∀ x, 0 ≤ (push K)^[n] μ x) ∧ ∑ x, (push K)^[n] μ x ≤ 1 ∧
      ∀ f ∈ F, |∑ y, ((push K)^[n] μ y - c y) * f y| ≤
        η ^ n * D₀ + (2 * δ + εc) / (1 - η) * (1 - η ^ n) from H.2.2
  induction n with
  | zero => exact ⟨hμ, hμ1, by simpa using hD⟩
  | succ n ih =>
    obtain ⟨hn0, hn1, hnD⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨push_nonneg hK hn0, push_sum_le hK1 hn0 hn1, fun f hf => ?_⟩
    refine (centre_step hη hδ hn0 hc hn1 hc1 hnD happrox hcentre f hf).trans (le_of_eq ?_)
    rw [pow_succ]
    linear_combination (-1 : ℝ) * hR

/-- **(1) limsup form.** For every `ε > 0`, eventually the `F`-bound is at most `R + ε`. -/
theorem centre_eventually {F : Set (X → ℝ)} {K : X → X → ℝ} {η δ εc D₀ : ℝ} {μ c : X → ℝ}
    (hη : 0 ≤ η) (hη1 : η < 1) (hδ : 0 ≤ δ) (hK : ∀ x y, 0 ≤ K x y)
    (hK1 : ∀ x, ∑ y, K x y ≤ 1) (hμ : ∀ x, 0 ≤ μ x) (hc : ∀ x, 0 ≤ c x)
    (hμ1 : ∑ x, μ x ≤ 1) (hc1 : ∑ x, c x ≤ 1)
    (hD : ∀ h ∈ F, |∑ x, (μ x - c x) * h x| ≤ D₀)
    (happrox : ∀ f ∈ F, ∃ h ∈ F, ∃ r : X → ℝ,
      (∀ x, (∑ y, K x y * f y) = η * h x + r x) ∧ ∀ x, |r x| ≤ δ)
    (hcentre : ∀ f ∈ F, |∑ y, (push K c y - c y) * f y| ≤ εc) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ f ∈ F, |∑ y, ((push K)^[n] μ y - c y) * f y| ≤
      (2 * δ + εc) / (1 - η) + ε := by
  set R := (2 * δ + εc) / (1 - η)
  have hA : 0 < |D₀ - R| + 1 := by positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hη hη1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (div_pos hε hA)))
  refine ⟨N, fun n hn f hf => ?_⟩
  have hb := centre_iterate hη hη1 hδ hK hK1 hμ hc hμ1 hc1 hD happrox hcentre n f hf
  have hpow := hN n hn
  have hpow0 : 0 ≤ η ^ n := pow_nonneg hη n
  have h1 : η ^ n * (D₀ - R) ≤ η ^ n * |D₀ - R| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hpow0
  have h2 : η ^ n * |D₀ - R| ≤ ε / (|D₀ - R| + 1) * |D₀ - R| :=
    mul_le_mul_of_nonneg_right hpow.le (abs_nonneg _)
  have h3 : ε / (|D₀ - R| + 1) * |D₀ - R| ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    nlinarith [abs_nonneg (D₀ - R)]
  have h4 : η ^ n * D₀ + R * (1 - η ^ n) = R + η ^ n * (D₀ - R) := by ring
  linarith

/-- **(1) Invariant ball.** Every radius `R' ≥ (2δ + ε_c)/(1 - η)` with `D₀ ≤ R'` is invariant. -/
theorem centre_ball {F : Set (X → ℝ)} {K : X → X → ℝ} {η δ εc D₀ R' : ℝ} {μ c : X → ℝ}
    (hη : 0 ≤ η) (hη1 : η < 1) (hδ : 0 ≤ δ) (hK : ∀ x y, 0 ≤ K x y)
    (hK1 : ∀ x, ∑ y, K x y ≤ 1) (hμ : ∀ x, 0 ≤ μ x) (hc : ∀ x, 0 ≤ c x)
    (hμ1 : ∑ x, μ x ≤ 1) (hc1 : ∑ x, c x ≤ 1)
    (hD : ∀ h ∈ F, |∑ x, (μ x - c x) * h x| ≤ D₀)
    (happrox : ∀ f ∈ F, ∃ h ∈ F, ∃ r : X → ℝ,
      (∀ x, (∑ y, K x y * f y) = η * h x + r x) ∧ ∀ x, |r x| ≤ δ)
    (hcentre : ∀ f ∈ F, |∑ y, (push K c y - c y) * f y| ≤ εc)
    (hR' : (2 * δ + εc) / (1 - η) ≤ R') (hD₀ : D₀ ≤ R') (n : ℕ) :
    ∀ f ∈ F, |∑ y, ((push K)^[n] μ y - c y) * f y| ≤ R' := by
  intro f hf
  have hb := centre_iterate hη hη1 hδ hK hK1 hμ hc hμ1 hc1 hD happrox hcentre n f hf
  have hp0 : 0 ≤ η ^ n := pow_nonneg hη n
  have hp1 : η ^ n ≤ 1 := pow_le_one₀ hη hη1.le
  have e1 : η ^ n * D₀ ≤ η ^ n * R' := mul_le_mul_of_nonneg_left hD₀ hp0
  have e2 : (2 * δ + εc) / (1 - η) * (1 - η ^ n) ≤ R' * (1 - η ^ n) :=
    mul_le_mul_of_nonneg_right hR' (by linarith)
  nlinarith

/-- **(1) Diameter form** (no centre). -/
theorem diameter_iterate {F : Set (X → ℝ)} {K : X → X → ℝ} {η δ D₀ : ℝ} {μ ν : X → ℝ}
    (hη : 0 ≤ η) (hη1 : η < 1) (hδ : 0 ≤ δ) (hK : ∀ x y, 0 ≤ K x y)
    (hK1 : ∀ x, ∑ y, K x y ≤ 1) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x)
    (hμ1 : ∑ x, μ x ≤ 1) (hν1 : ∑ x, ν x ≤ 1)
    (hD : ∀ h ∈ F, |∑ x, (μ x - ν x) * h x| ≤ D₀)
    (happrox : ∀ f ∈ F, ∃ h ∈ F, ∃ r : X → ℝ,
      (∀ x, (∑ y, K x y * f y) = η * h x + r x) ∧ ∀ x, |r x| ≤ δ) (n : ℕ) :
    ∀ f ∈ F, |∑ y, ((push K)^[n] μ y - (push K)^[n] ν y) * f y| ≤
      η ^ n * D₀ + 2 * δ / (1 - η) * (1 - η ^ n) := by
  have h1η : (1 - η) ≠ 0 := by linarith
  have hR : (1 - η) * (2 * δ / (1 - η)) = 2 * δ := by field_simp
  suffices H : (∀ x, 0 ≤ (push K)^[n] μ x) ∧ ∑ x, (push K)^[n] μ x ≤ 1 ∧
      (∀ x, 0 ≤ (push K)^[n] ν x) ∧ ∑ x, (push K)^[n] ν x ≤ 1 ∧
      ∀ f ∈ F, |∑ y, ((push K)^[n] μ y - (push K)^[n] ν y) * f y| ≤
        η ^ n * D₀ + 2 * δ / (1 - η) * (1 - η ^ n) from H.2.2.2.2
  induction n with
  | zero => exact ⟨hμ, hμ1, hν, hν1, by simpa using hD⟩
  | succ n ih =>
    obtain ⟨hm0, hm1, hn0, hn1, hnD⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨push_nonneg hK hm0, push_sum_le hK1 hm0 hm1, push_nonneg hK hn0,
      push_sum_le hK1 hn0 hn1, fun f hf => ?_⟩
    refine (contraction hη hδ hm0 hn0 hm1 hn1 hnD happrox f hf).trans (le_of_eq ?_)
    rw [pow_succ]
    linear_combination (-1 : ℝ) * hR

/-- `(Kμ)(f) = μ(K f)`. -/
theorem push_pair (K : X → X → ℝ) (μ f : X → ℝ) :
    ∑ y, push K μ y * f y = ∑ x, μ x * ∑ y, K x y * f y := by
  unfold push
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by ring))

/-- Exact Möbius algebra: with `Pg = a_g Mg + b_g Ms + e_g` and `Ps = a_s Mg + b_s Ms + e_s`,
`Pg/Ps - (a_g γ + b_g)/(a_s γ + b_s) = (e_g - (Pg/Ps) e_s)/(Ms (a_s γ + b_s))`, `γ = Mg/Ms`. -/
theorem mobius_alg {Mg Ms Pg Ps eg es ag bg as bs : ℝ}
    (hPg : Pg = ag * Mg + bg * Ms + eg) (hPs : Ps = as * Mg + bs * Ms + es) (hMs : Ms ≠ 0)
    (hPs0 : Ps ≠ 0) (hA : as * (Mg / Ms) + bs ≠ 0) :
    Pg / Ps - (ag * (Mg / Ms) + bg) / (as * (Mg / Ms) + bs) =
      (eg - Pg / Ps * es) / (Ms * (as * (Mg / Ms) + bs)) := by
  have hden : Ms * (as * (Mg / Ms) + bs) = Ps - es := by
    rw [hPs]; field_simp; ring
  have hnum : Ms * (ag * (Mg / Ms) + bg) = Pg - eg := by
    rw [hPg]; field_simp; ring
  have hden0 : Ps - es ≠ 0 := by rw [← hden]; exact mul_ne_zero hMs hA
  rw [← mul_div_mul_left (ag * (Mg / Ms) + bg) (as * (Mg / Ms) + bs) hMs, hnum, hden]
  field_simp
  ring

/-- A sub-probability average of a residual bounded by `δ` is bounded by `δ`. -/
theorem abs_avg_le {μ r : X → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hμ : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x ≤ 1) (hr : ∀ x, |r x| ≤ δ) : |∑ x, μ x * r x| ≤ δ := by
  calc |∑ x, μ x * r x| ≤ ∑ x, |μ x * r x| := abs_sum_le_sum_abs _ _
    _ = ∑ x, μ x * |r x| := sum_congr rfl (fun x _ => by rw [abs_mul, abs_of_nonneg (hμ x)])
    _ ≤ ∑ x, μ x * δ := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hr x) (hμ x))
    _ = (∑ x, μ x) * δ := by rw [sum_mul]
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hμ1 hδ
    _ = δ := one_mul δ

section Mobius

variable (K : X → X → ℝ) (g s μ : X → ℝ) (ag bg as bs : ℝ)

/-- `γ = μ(g)/μ(s)`. -/
noncomputable def gam : ℝ := (∑ x, μ x * g x) / (∑ x, μ x * s x)

/-- `γ' = (Kμ)(g)/(Kμ)(s)`. -/
noncomputable def gam' : ℝ := (∑ y, push K μ y * g y) / (∑ y, push K μ y * s y)

/-- Averaged residuals `e_g = μ(K g - (a_g g + b_g s))`, `e_s = μ(K s - (a_s g + b_s s))`. -/
noncomputable def eg : ℝ := ∑ x, μ x * ((∑ y, K x y * g y) - (ag * g x + bg * s x))

noncomputable def es : ℝ := ∑ x, μ x * ((∑ y, K x y * s y) - (as * g x + bs * s x))

/-- **(2) Exact Möbius identity.** -/
theorem mobius_identity (hMs : (∑ x, μ x * s x) ≠ 0) (hPs : (∑ y, push K μ y * s y) ≠ 0)
    (hA : as * gam g s μ + bs ≠ 0) :
    gam' K g s μ - (ag * gam g s μ + bg) / (as * gam g s μ + bs) =
      (eg K g s μ ag bg - gam' K g s μ * es K g s μ as bs) /
        ((∑ x, μ x * s x) * (as * gam g s μ + bs)) := by
  unfold gam gam' at *
  refine mobius_alg ?_ ?_ hMs hPs hA
  · rw [push_pair]; unfold eg
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by ring)
  · rw [push_pair]; unfold es
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by ring)

/-- **(2) Möbius bound** with the part's denominator `μ(s) |a_s γ + b_s|`. -/
theorem mobius_bound {δg δs : ℝ} (hδg : 0 ≤ δg) (hδs : 0 ≤ δs) (hμ : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x ≤ 1)
    (hg : ∀ x, |(∑ y, K x y * g y) - (ag * g x + bg * s x)| ≤ δg)
    (hs : ∀ x, |(∑ y, K x y * s y) - (as * g x + bs * s x)| ≤ δs)
    (hMs : 0 < ∑ x, μ x * s x) (hPs : (∑ y, push K μ y * s y) ≠ 0)
    (hA : as * gam g s μ + bs ≠ 0) :
    |gam' K g s μ - (ag * gam g s μ + bg) / (as * gam g s μ + bs)| ≤
      (δg + |gam' K g s μ| * δs) / ((∑ x, μ x * s x) * |as * gam g s μ + bs|) := by
  rw [mobius_identity K g s μ ag bg as bs hMs.ne' hPs hA, abs_div, abs_mul,
    abs_of_pos hMs]
  have heg : |eg K g s μ ag bg| ≤ δg := abs_avg_le hδg hμ hμ1 hg
  have hes : |es K g s μ as bs| ≤ δs := abs_avg_le hδs hμ hμ1 hs
  have hpos : 0 < (∑ x, μ x * s x) * |as * gam g s μ + bs| :=
    mul_pos hMs (abs_pos.mpr hA)
  apply div_le_div_of_nonneg_right _ hpos.le
  calc |eg K g s μ ag bg - gam' K g s μ * es K g s μ as bs|
      ≤ |eg K g s μ ag bg| + |gam' K g s μ * es K g s μ as bs| := abs_sub _ _
    _ ≤ δg + |gam' K g s μ| * δs := by
        rw [abs_mul]
        gcongr

/-- (2) with `μ(s) ≥ S > 0`. -/
theorem mobius_bound_S {δg δs S : ℝ} (hδg : 0 ≤ δg) (hδs : 0 ≤ δs) (hμ : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x ≤ 1)
    (hg : ∀ x, |(∑ y, K x y * g y) - (ag * g x + bg * s x)| ≤ δg)
    (hs : ∀ x, |(∑ y, K x y * s y) - (as * g x + bs * s x)| ≤ δs)
    (hS : 0 < S) (hMs : S ≤ ∑ x, μ x * s x) (hPs : (∑ y, push K μ y * s y) ≠ 0)
    (hA : as * gam g s μ + bs ≠ 0) :
    |gam' K g s μ - (ag * gam g s μ + bg) / (as * gam g s μ + bs)| ≤
      (δg + |gam' K g s μ| * δs) / (S * |as * gam g s μ + bs|) := by
  refine (mobius_bound K g s μ ag bg as bs hδg hδs hμ hμ1 hg hs (hS.trans_le hMs) hPs hA).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos hS (abs_pos.mpr hA))
  exact mul_le_mul_of_nonneg_right hMs (abs_nonneg _)

/-- With `K ≥ 0`, `μ ≥ 0` and `0 ≤ g ≤ s`: `0 ≤ γ' ≤ 1` when `(Kμ)(s) > 0`. -/
theorem gam'_mem_Icc (hK : ∀ x y, 0 ≤ K x y) (hμ : ∀ x, 0 ≤ μ x) (hg0 : ∀ x, 0 ≤ g x)
    (hgs : ∀ x, g x ≤ s x) (hPs : 0 < ∑ y, push K μ y * s y) :
    0 ≤ gam' K g s μ ∧ gam' K g s μ ≤ 1 := by
  have hp := push_nonneg hK hμ
  have h0 : 0 ≤ ∑ y, push K μ y * g y := sum_nonneg (fun y _ => mul_nonneg (hp y) (hg0 y))
  have h1 : ∑ y, push K μ y * g y ≤ ∑ y, push K μ y * s y :=
    sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hgs y) (hp y))
  unfold gam'
  exact ⟨div_nonneg h0 hPs.le, (div_le_one hPs).mpr h1⟩

/-- (2) with `0 ≤ g ≤ s`, `K ≥ 0`: the bound `(δ_g + δ_s)/(μ(s) |a_s γ + b_s|)`. -/
theorem mobius_bound_of_le {δg δs : ℝ} (hδg : 0 ≤ δg) (hδs : 0 ≤ δs)
    (hK : ∀ x y, 0 ≤ K x y) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hgs : ∀ x, g x ≤ s x)
    (hg : ∀ x, |(∑ y, K x y * g y) - (ag * g x + bg * s x)| ≤ δg)
    (hs : ∀ x, |(∑ y, K x y * s y) - (as * g x + bs * s x)| ≤ δs)
    (hMs : 0 < ∑ x, μ x * s x) (hPs : 0 < ∑ y, push K μ y * s y)
    (hA : as * gam g s μ + bs ≠ 0) :
    |gam' K g s μ - (ag * gam g s μ + bg) / (as * gam g s μ + bs)| ≤
      (δg + δs) / ((∑ x, μ x * s x) * |as * gam g s μ + bs|) := by
  refine (mobius_bound K g s μ ag bg as bs hδg hδs hμ hμ1 hg hs hMs hPs.ne' hA).trans ?_
  obtain ⟨h0, h1⟩ := gam'_mem_Icc K g s μ hK hμ hg0 hgs hPs
  apply div_le_div_of_nonneg_right _ (mul_pos hMs (abs_pos.mpr hA)).le
  rw [abs_of_nonneg h0]
  nlinarith

end Mobius

#print axioms centre_step
#print axioms centre_iterate
#print axioms centre_eventually
#print axioms centre_ball
#print axioms diameter_iterate
#print axioms mobius_identity
#print axioms mobius_bound
#print axioms mobius_bound_S
#print axioms gam'_mem_Icc
#print axioms mobius_bound_of_le

end IPMCentreMobius
