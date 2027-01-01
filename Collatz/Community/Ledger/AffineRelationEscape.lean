import Collatz.Community.Ledger.FewEvenBlockRecursion

/-!
# Relations among orbit points: affine structure, escape lemma, chain model

Formalises the confirmed core of `sign-change.md` (§1.1–1.2, §2.2–2.3) as corrected by
`critic-371.md`, and the structural facts of the chain model (critic-371 §5.2, critic-372 B′).
`T = Td 1` (`x/2`, `(3x+1)/2`) on `ℤ`; `u_t = T^t x + 1`.

## Part 1. Affine structure
* `gw w = 3^{#odd w}/2^{|w|}`, `sw w = (c_w + 2^{|w|} − 3^{#odd w})/3^{#odd w}` (`c_w = cw w`).
* `orbit_affine`: `u_t = g_t·(u_0 + σ_t)` with `g_t = gw (pw 1 x t)`, `σ_t = sw (pw 1 x t)`
  (every integer `x`). `sw_nil`, `sw_snoc` (`σ_{t+1} = σ_t + [letter t even]·2^t/3^{o(t)}`),
  `sw_le_append`, `sw_nonneg`: `σ` is `0` at `t = 0` and non-decreasing.
* A relation: coefficients `c : Fin n → ℤ` at dates `τ : Fin n → ℕ`;
  `Λ c τ x = Σ_k c_k·(T^{τ_k} x + 1)`. For a word `W` with `τ_k ≤ |W|`:
  `alphaC W c τ = Σ c_k g_k`, `betaC W c τ = Σ c_k g_k σ_k` (`g_k, σ_k` of the prefix `W.take τ_k`).
* `lambda_affine`: every follower `x` of `W` (`pw 1 x N = W`) has `Λ = α_c·(x+1) + β_c`.
  `lambda_eq_zero_iff` (α_c ≠ 0: `Λ = 0 ↔ x + 1 = −β_c/α_c`), `lambda_zero_unique`
  (α_c ≠ 0: at most one follower with `Λ = 0`), `lambda_const` (α_c = 0: `Λ` constant on followers).
* `orbit_recurrence`: at monotone dates the values `u_k = T^{τ_k}x + 1` satisfy
  `u_{k+1} = ρ_{k+1} u_k + φ_{k+1}`, `ρ = g_{k+1}/g_k > 0`, `φ = g_{k+1}(σ_{k+1} − σ_k) ≥ 0`.

## Part 2. Escape lemma (abstract; any linearly ordered field)
Data `u, ρs, φ, c, H : ℕ → 𝕜`, `u (j+1) = ρs (j+1)·u j + φ (j+1)`, `H D = c D`,
`H j = c j + ρs (j+1)·H (j+1)` (`j < D`), `Λ = Σ_{j ≤ D} c_j u_j`.
* `abel`: `Λ = H_0 u_0 + Σ_{0 < j ≤ D} H_j φ_j`.
* `abel_descartes`: all `H_j ≥ 0`, `H_0 > 0`, `u_0 > 0`, `φ ≥ 0` ⇒ `Λ > 0`.
* `escape_step` (2.3(a)): `|c_j| ≤ K`, `ρs_{j+1} ≥ ρ > 1`, `H_{j+1} ≥ B := 2K/(ρ−1)` ⇒
  `H_j ≥ ((ρ+1)/2)·H_{j+1}`; `escape_step_neg` the mirror image.
* **`escape`** (2.3(b) with critic-371's repair): `|H_{j*}| ≥ 2K/(ρ−1)` and
  `Σ_{j*<j≤D} |H_j|φ_j < u_0·|H_{j*}|·((ρ+1)/2)^{j*}` ⇒ `Λ ≠ 0` (indeed `Λ` has the sign of `H_{j*}`:
  `escape_pos`, `escape_neg`).
* `escape_original` (2.3(b) as written in sign-change, which is also true): `K > 0`, `u_0 ≥ 2`,
  `0 ≤ φ_j ≤ φmax`, `|H_{j*}| ≥ B`, `|H_j| < B` for `j > j*`, `D·φmax ≤ ((ρ+1)/2)^{j*}` ⇒ `Λ ≠ 0`.
* `orbit_escape`: the escape lemma for an actual orbit, with `ρ_k = g_k/g_{k−1}`, `φ_k` from `σ`.

## Part 3. Chain model (cell level)
* `V h b v = ⌈3^b v/2^h⌉` (`V_eq_ceil`), `two_pow_mul_V`: `2^h V(v) = 3^b v + ((−3^b v) mod 2^h)`.
* `V_gt`: `2^h < 3^b`, `v ≥ 1` ⇒ `V v ≥ v + 1`.
* `chain h b j = V^[j] 2`; `chain_ge`: `chain j ≥ j + 2`; `chain_inClass`: for `φmax ≥ 1 − 2^{−h}`
  the chain is in the class 𝒞 (integers ≥ 2, `2^h v_{j+1} = 3^b v_j + s_j`, `0 ≤ s_j ≤ 2^h φmax`)
  for every length `m`. `chain_floor_fails`: no floor `log₂ v_0 ≥ c·h·m − B` (`c > 0`) holds on 𝒞.
* `cells_h_pred`: `3 ≤ h ⇒ 2^h < 3^{h−1}`; `cells_two_fails`: `¬ 2^2 < 3^1` (the case `h = 2`
  of critic-372's "from h = 2" is false; `(h, h−1)` cells expand from `h = 3`).
-/

namespace CollatzConjecture.Ledger.AffineRelationEscape

open Finset
open CollatzConjecture.Ledger.OffCoherentDecay (Td pw pw_length iterate_identity cw cw_append)
open CollatzConjecture.Ledger.FewEvenBlockRecursion (pw_add)

/-! ## Part 1. Affine structure -/

/-- Growth factor of a word: `3^{#odd}/2^{length}`. -/
def gw (w : List Bool) : ℚ := 3 ^ w.count true / 2 ^ w.length

/-- Shift of a word: `σ = (c_w + 2^{|w|} − 3^{#odd})/3^{#odd}`. -/
def sw (w : List Bool) : ℚ := ((cw w : ℚ) + 2 ^ w.length - 3 ^ w.count true) / 3 ^ w.count true

lemma gw_pos (w : List Bool) : 0 < gw w := by unfold gw; positivity

/-- **Orbit identity** `u_t = g_t·(u_0 + σ_t)`, `u = x + 1`. -/
theorem orbit_affine (x : ℤ) (t : ℕ) :
    (((Td 1)^[t] x + 1 : ℤ) : ℚ) = gw (pw 1 x t) * (((x + 1 : ℤ) : ℚ) + sw (pw 1 x t)) := by
  have h := iterate_identity (d := 1) (by norm_num) t x
  have h' : ((2 : ℚ) ^ t) * (((Td 1)^[t] x : ℤ) : ℚ)
      = 3 ^ (pw 1 x t).count true * (x : ℚ) + (cw (pw 1 x t) : ℚ) := by
    exact_mod_cast (by simpa using h)
  unfold gw sw
  rw [pw_length]
  have h2 : (2 : ℚ) ^ t ≠ 0 := by positivity
  have h3 : (3 : ℚ) ^ (pw 1 x t).count true ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination h'

lemma sw_nil : sw [] = 0 := by simp [sw, cw]

lemma cw_single (b : Bool) : cw [b] = if b then 1 else 0 := by
  cases b <;> simp [cw]

/-- `σ_{t+1} = σ_t + [letter t even]·2^t/3^{o(t)}`. -/
theorem sw_snoc (w : List Bool) (b : Bool) :
    sw (w ++ [b]) = sw w + if b then 0 else 2 ^ w.length / 3 ^ w.count true := by
  unfold sw
  rw [cw_append, cw_single]
  have h3 : (3 : ℚ) ^ w.count true ≠ 0 := by positivity
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, List.count_append, List.count_singleton,
      List.length_append, List.length_singleton]
    simp
    field_simp
    ring
  · simp only [↓reduceIte, List.count_append, List.length_append, List.length_singleton]
    simp [pow_succ]
    field_simp
    ring

lemma sw_le_snoc (w : List Bool) (b : Bool) : sw w ≤ sw (w ++ [b]) := by
  rw [sw_snoc]; split_ifs
  · simp
  · have : (0 : ℚ) ≤ 2 ^ w.length / 3 ^ w.count true := by positivity
    linarith

/-- `σ` is non-decreasing along prefixes. -/
theorem sw_le_append (w v : List Bool) : sw w ≤ sw (w ++ v) := by
  induction v generalizing w with
  | nil => simp
  | cons b v ih =>
    have h1 := sw_le_snoc w b
    have h2 := ih (w ++ [b])
    rw [List.append_assoc] at h2
    simpa using le_trans h1 h2

theorem sw_nonneg (w : List Bool) : 0 ≤ sw w := by
  have := sw_le_append [] w; rwa [sw_nil] at this

/-- Prefixes of the parity word. -/
lemma pw_take {x : ℤ} {N t : ℕ} (ht : t ≤ N) : (pw 1 x N).take t = pw 1 x t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pw_add, List.take_append_of_le_length (by rw [pw_length])]
  simp [pw_length]

/-- The relation functional `Λ_c(x) = Σ_k c_k·(T^{τ_k} x + 1)`. -/
def Λ {n : ℕ} (c : Fin n → ℤ) (τ : Fin n → ℕ) (x : ℤ) : ℤ :=
  ∑ k, c k * ((Td 1)^[τ k] x + 1)

/-- `α_c = Σ c_k g_k` (word-determined). -/
def alphaC {n : ℕ} (W : List Bool) (c : Fin n → ℤ) (τ : Fin n → ℕ) : ℚ :=
  ∑ k, (c k : ℚ) * gw (W.take (τ k))

/-- `β_c = Σ c_k g_k σ_k` (word-determined). -/
def betaC {n : ℕ} (W : List Bool) (c : Fin n → ℤ) (τ : Fin n → ℕ) : ℚ :=
  ∑ k, (c k : ℚ) * gw (W.take (τ k)) * sw (W.take (τ k))

/-- **Affine structure**: for every follower `x` of `W` (`pw 1 x N = W`, dates `≤ N`),
`Λ_c(x) = α_c·(x + 1) + β_c`. -/
theorem lambda_affine {n N : ℕ} (W : List Bool) (c : Fin n → ℤ) (τ : Fin n → ℕ)
    (hτ : ∀ k, τ k ≤ N) {x : ℤ} (hx : pw 1 x N = W) :
    ((Λ c τ x : ℤ) : ℚ) = alphaC W c τ * ((x + 1 : ℤ) : ℚ) + betaC W c τ := by
  unfold Λ alphaC betaC
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := orbit_affine x (τ k)
  rw [← hx, pw_take (hτ k)]
  push_cast at h
  rw [h]; ring

/-- Exact vanishing criterion (follower wording): if `α_c ≠ 0`, a follower `x` of `W` has
`Λ_c(x) = 0` iff `x + 1 = −β_c/α_c`. -/
theorem lambda_eq_zero_iff {n N : ℕ} (W : List Bool) (c : Fin n → ℤ) (τ : Fin n → ℕ)
    (hτ : ∀ k, τ k ≤ N) {x : ℤ} (hx : pw 1 x N = W) (hα : alphaC W c τ ≠ 0) :
    Λ c τ x = 0 ↔ ((x + 1 : ℤ) : ℚ) = -betaC W c τ / alphaC W c τ := by
  have h := lambda_affine W c τ hτ hx
  rw [eq_div_iff hα]
  constructor
  · intro h0; rw [h0] at h; push_cast at h ⊢; linarith
  · intro h1
    have : ((Λ c τ x : ℤ) : ℚ) = 0 := by rw [h]; push_cast at h1 ⊢; linarith
    exact_mod_cast this

/-- If `α_c ≠ 0`, at most one follower of `W` has `Λ_c = 0`. -/
theorem lambda_zero_unique {n N : ℕ} (W : List Bool) (c : Fin n → ℤ) (τ : Fin n → ℕ)
    (hτ : ∀ k, τ k ≤ N) (hα : alphaC W c τ ≠ 0) {x x' : ℤ} (hx : pw 1 x N = W)
    (hx' : pw 1 x' N = W) (h0 : Λ c τ x = 0) (h0' : Λ c τ x' = 0) : x = x' := by
  have a := (lambda_eq_zero_iff W c τ hτ hx hα).1 h0
  have b := (lambda_eq_zero_iff W c τ hτ hx' hα).1 h0'
  rw [← b] at a
  push_cast at a
  exact_mod_cast (by linarith : ((x : ℚ)) = x')

/-- If `α_c = 0`, `Λ_c = β_c` is the same for all followers of `W`. -/
theorem lambda_const {n N : ℕ} (W : List Bool) (c : Fin n → ℤ) (τ : Fin n → ℕ)
    (hτ : ∀ k, τ k ≤ N) (hα : alphaC W c τ = 0) {x : ℤ} (hx : pw 1 x N = W) :
    ((Λ c τ x : ℤ) : ℚ) = betaC W c τ := by
  rw [lambda_affine W c τ hτ hx, hα]; ring

/-- Values at monotone dates satisfy `u_{k+1} = ρ_{k+1} u_k + φ_{k+1}` with `ρ > 0`, `φ ≥ 0`,
`ρ_{k+1} = g_{k+1}/g_k`, `φ_{k+1} = g_{k+1}(σ_{k+1} − σ_k)` (word-determined). -/
theorem orbit_recurrence (W : List Bool) {N : ℕ} {x : ℤ} (hx : pw 1 x N = W)
    {s t : ℕ} (hst : s ≤ t) (htN : t ≤ N) :
    (((Td 1)^[t] x + 1 : ℤ) : ℚ)
      = (gw (W.take t) / gw (W.take s)) * (((Td 1)^[s] x + 1 : ℤ) : ℚ)
        + gw (W.take t) * (sw (W.take t) - sw (W.take s))
    ∧ 0 < gw (W.take t) / gw (W.take s)
    ∧ 0 ≤ gw (W.take t) * (sw (W.take t) - sw (W.take s)) := by
  have hs := orbit_affine x s
  have ht := orbit_affine x t
  rw [← pw_take (le_trans hst htN), hx] at hs
  rw [← pw_take htN, hx] at ht
  have hg := gw_pos (W.take s)
  refine ⟨?_, div_pos (gw_pos _) hg, ?_⟩
  · rw [hs, ht]; field_simp; ring
  · apply mul_nonneg (gw_pos _).le
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    rw [List.take_add]
    linarith [sw_le_append (W.take s) ((W.drop s).take d)]

/-! ## Part 2. Escape lemma (abstract) -/

section Escape

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- **Abel form** `Σ_{j ≤ D} c_j u_j = H_0 u_0 + Σ_{0<j≤D} H_j φ_j`. -/
theorem abel (D : ℕ) (u ρs φ c H : ℕ → 𝕜)
    (hu : ∀ j < D, u (j + 1) = ρs (j + 1) * u j + φ (j + 1))
    (hHD : H D = c D) (hH : ∀ j < D, H j = c j + ρs (j + 1) * H (j + 1)) :
    ∑ j ∈ range (D + 1), c j * u j = H 0 * u 0 + ∑ j ∈ Ioc 0 D, H j * φ j := by
  -- downward induction: `Σ_{m ≤ j ≤ D} c_j u_j = H_m u_m + Σ_{m<j≤D} H_j φ_j`
  have key : ∀ k ≤ D, ∑ j ∈ Icc (D - k) D, c j * u j
      = H (D - k) * u (D - k) + ∑ j ∈ Ioc (D - k) D, H j * φ j := by
    intro k
    induction k with
    | zero => intro _; simp [hHD]
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      set m := D - (k + 1) with hm
      have hm1 : D - k = m + 1 := by omega
      rw [hm1] at ih
      have e1 : Icc m D = insert m (Icc (m + 1) D) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      have e2 : Ioc m D = insert (m + 1) (Ioc (m + 1) D) := by
        ext j; simp only [mem_Ioc, mem_insert]; omega
      rw [e1, e2, sum_insert (by simp), sum_insert (by simp), ih]
      have hu' := hu m (by omega)
      have hH' := hH m (by omega)
      rw [hu', hH']
      ring
  have := key D le_rfl
  simp only [Nat.sub_self] at this
  rw [← this]
  apply sum_congr _ (fun _ _ => rfl)
  ext j; simp only [mem_range, mem_Icc]; omega

/-- **Abel–Descartes**: one-signed Horner sequence with `H_0 > 0` ⇒ `Λ > 0`. -/
theorem abel_descartes (D : ℕ) (u ρs φ c H : ℕ → 𝕜)
    (hu : ∀ j < D, u (j + 1) = ρs (j + 1) * u j + φ (j + 1))
    (hHD : H D = c D) (hH : ∀ j < D, H j = c j + ρs (j + 1) * H (j + 1))
    (hu0 : 0 < u 0) (hφ : ∀ j ∈ Ioc 0 D, 0 ≤ φ j) (hHnn : ∀ j ∈ Ioc 0 D, 0 ≤ H j)
    (hH0 : 0 < H 0) :
    0 < ∑ j ∈ range (D + 1), c j * u j := by
  rw [abel D u ρs φ c H hu hHD hH]
  have : 0 ≤ ∑ j ∈ Ioc 0 D, H j * φ j :=
    sum_nonneg fun j hj => mul_nonneg (hHnn j hj) (hφ j hj)
  have := mul_pos hH0 hu0
  linarith

/-- **Escape step** (2.3(a)): once `H_{j+1} ≥ 2K/(ρ−1)`, `H_j ≥ ((ρ+1)/2)·H_{j+1}`. -/
theorem escape_step {ρ K cj ρj Hj1 : 𝕜} (hρ : 1 < ρ) (hρj : ρ ≤ ρj) (hc : |cj| ≤ K)
    (hB : 2 * K / (ρ - 1) ≤ Hj1) : (ρ + 1) / 2 * Hj1 ≤ cj + ρj * Hj1 := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have hK : 0 ≤ K := le_trans (abs_nonneg _) hc
  have h1 : 2 * K ≤ (ρ - 1) * Hj1 := by
    rw [div_le_iff₀ hρ1] at hB; linarith
  have hH : 0 ≤ Hj1 := le_trans (div_nonneg (by linarith) hρ1.le) hB
  have h2 : ρ * Hj1 ≤ ρj * Hj1 := mul_le_mul_of_nonneg_right hρj hH
  have h3 : -K ≤ cj := by have := neg_abs_le cj; linarith
  nlinarith

/-- Mirror image of `escape_step`. -/
theorem escape_step_neg {ρ K cj ρj Hj1 : 𝕜} (hρ : 1 < ρ) (hρj : ρ ≤ ρj) (hc : |cj| ≤ K)
    (hB : 2 * K / (ρ - 1) ≤ -Hj1) : cj + ρj * Hj1 ≤ (ρ + 1) / 2 * Hj1 := by
  have := escape_step (cj := -cj) hρ hρj (by rwa [abs_neg]) hB
  linarith

/-- **Escape lemma, positive case** (critic-371's corrected 2.3(b)). -/
theorem escape_pos (D : ℕ) (u ρs φ c H : ℕ → 𝕜) {ρ K : 𝕜} {js : ℕ}
    (hu : ∀ j < D, u (j + 1) = ρs (j + 1) * u j + φ (j + 1))
    (hHD : H D = c D) (hH : ∀ j < D, H j = c j + ρs (j + 1) * H (j + 1))
    (hρ : 1 < ρ) (hρs : ∀ j, 1 ≤ j → j ≤ D → ρ ≤ ρs j) (hc : ∀ j ≤ D, |c j| ≤ K)
    (hu0 : 0 < u 0) (hφ : ∀ j ∈ Ioc 0 D, 0 ≤ φ j) (hjs : js ≤ D)
    (hB : 2 * K / (ρ - 1) ≤ H js)
    (hdom : ∑ j ∈ Ioc js D, |H j| * φ j < u 0 * H js * ((ρ + 1) / 2) ^ js) :
    0 < ∑ j ∈ range (D + 1), c j * u j := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (hc 0 (Nat.zero_le _))
  have hB0 : 0 ≤ 2 * K / (ρ - 1) := div_nonneg (by linarith) hρ1.le
  have hq : 1 ≤ (ρ + 1) / 2 := by linarith
  -- iterate the escape step downward from `js`
  have iter : ∀ i ≤ js, ((ρ + 1) / 2) ^ i * H js ≤ H (js - i) ∧ 2 * K / (ρ - 1) ≤ H (js - i) := by
    intro i
    induction i with
    | zero => intro _; simp [hB]
    | succ i ih =>
      intro hi
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have e : js - i = (js - (i + 1)) + 1 := by omega
      rw [e] at ih1 ih2
      have st := escape_step hρ (hρs (js - (i + 1) + 1) (by omega) (by omega))
        (hc (js - (i + 1)) (by omega)) ih2
      rw [← hH _ (by omega)] at st
      have hHn : 0 ≤ H (js - (i + 1) + 1) := le_trans hB0 ih2
      refine ⟨?_, ?_⟩
      · calc ((ρ + 1) / 2) ^ (i + 1) * H js = (ρ + 1) / 2 * (((ρ + 1) / 2) ^ i * H js) := by ring
          _ ≤ (ρ + 1) / 2 * H (js - (i + 1) + 1) :=
            mul_le_mul_of_nonneg_left ih1 (by linarith)
          _ ≤ _ := st
      · calc 2 * K / (ρ - 1) ≤ H (js - (i + 1) + 1) := ih2
          _ = 1 * H (js - (i + 1) + 1) := by ring
          _ ≤ (ρ + 1) / 2 * H (js - (i + 1) + 1) := mul_le_mul_of_nonneg_right hq hHn
          _ ≤ _ := st
  rw [abel D u ρs φ c H hu hHD hH, ← sum_Ioc_consecutive _ (Nat.zero_le js) hjs]
  have hlow : 0 ≤ ∑ j ∈ Ioc 0 js, H j * φ j := by
    refine sum_nonneg fun j hj => ?_
    have hj := mem_Ioc.1 hj
    have := (iter (js - j) (by omega)).2
    rw [show js - (js - j) = j by omega] at this
    exact mul_nonneg (le_trans hB0 this) (hφ j (mem_Ioc.2 ⟨hj.1, by omega⟩))
  have hhigh : -∑ j ∈ Ioc js D, |H j| * φ j ≤ ∑ j ∈ Ioc js D, H j * φ j := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun j hj => ?_
    have hj := mem_Ioc.1 hj
    have hφj := hφ j (mem_Ioc.2 ⟨by omega, hj.2⟩)
    have : -|H j| ≤ H j := neg_abs_le _
    nlinarith
  have h0 := (iter js le_rfl).1
  rw [Nat.sub_self] at h0
  have h0' : u 0 * H js * ((ρ + 1) / 2) ^ js ≤ H 0 * u 0 := by
    have := mul_le_mul_of_nonneg_left h0 hu0.le; linarith
  linarith

/-- **Escape lemma, negative case.** -/
theorem escape_neg (D : ℕ) (u ρs φ c H : ℕ → 𝕜) {ρ K : 𝕜} {js : ℕ}
    (hu : ∀ j < D, u (j + 1) = ρs (j + 1) * u j + φ (j + 1))
    (hHD : H D = c D) (hH : ∀ j < D, H j = c j + ρs (j + 1) * H (j + 1))
    (hρ : 1 < ρ) (hρs : ∀ j, 1 ≤ j → j ≤ D → ρ ≤ ρs j) (hc : ∀ j ≤ D, |c j| ≤ K)
    (hu0 : 0 < u 0) (hφ : ∀ j ∈ Ioc 0 D, 0 ≤ φ j) (hjs : js ≤ D)
    (hB : 2 * K / (ρ - 1) ≤ -H js)
    (hdom : ∑ j ∈ Ioc js D, |H j| * φ j < u 0 * (-H js) * ((ρ + 1) / 2) ^ js) :
    ∑ j ∈ range (D + 1), c j * u j < 0 := by
  have := escape_pos D u ρs φ (fun j => -c j) (fun j => -H j) hu (by simp [hHD])
    (fun j hj => by simp only [hH j hj]; ring) hρ hρs (fun j hj => by simpa using hc j hj)
    hu0 hφ hjs hB (by simpa using hdom)
  simp only [neg_mul, sum_neg_distrib] at this
  linarith

/-- **Escape lemma** (sign-change 2.3(b), corrected by critic-371): if
`|H_{j*}| ≥ 2K/(ρ−1)` and `Σ_{j*<j≤D} |H_j|φ_j < u_0·|H_{j*}|·((ρ+1)/2)^{j*}`, then `Λ ≠ 0`. -/
theorem escape (D : ℕ) (u ρs φ c H : ℕ → 𝕜) {ρ K : 𝕜} {js : ℕ}
    (hu : ∀ j < D, u (j + 1) = ρs (j + 1) * u j + φ (j + 1))
    (hHD : H D = c D) (hH : ∀ j < D, H j = c j + ρs (j + 1) * H (j + 1))
    (hρ : 1 < ρ) (hρs : ∀ j, 1 ≤ j → j ≤ D → ρ ≤ ρs j) (hc : ∀ j ≤ D, |c j| ≤ K)
    (hu0 : 0 < u 0) (hφ : ∀ j ∈ Ioc 0 D, 0 ≤ φ j) (hjs : js ≤ D)
    (hB : 2 * K / (ρ - 1) ≤ |H js|)
    (hdom : ∑ j ∈ Ioc js D, |H j| * φ j < u 0 * |H js| * ((ρ + 1) / 2) ^ js) :
    ∑ j ∈ range (D + 1), c j * u j ≠ 0 := by
  rcases le_or_gt 0 (H js) with h | h
  · rw [abs_of_nonneg h] at hB hdom
    exact (escape_pos D u ρs φ c H hu hHD hH hρ hρs hc hu0 hφ hjs hB hdom).ne'
  · rw [abs_of_neg h] at hB hdom
    exact (escape_neg D u ρs φ c H hu hHD hH hρ hρs hc hu0 hφ hjs hB hdom).ne

/-- sign-change 2.3(b) exactly as written (true; it does not contain dominance, see critic-371):
`K > 0`, `u_0 ≥ 2`, `0 ≤ φ_j ≤ φmax`, `|H_{j*}| ≥ B`, `|H_j| < B` for `j* < j ≤ D`,
`D·φmax ≤ ((ρ+1)/2)^{j*}` ⇒ `Λ ≠ 0`. -/
theorem escape_original (D : ℕ) (u ρs φ c H : ℕ → 𝕜) {ρ K φmax : 𝕜} {js : ℕ}
    (hu : ∀ j < D, u (j + 1) = ρs (j + 1) * u j + φ (j + 1))
    (hHD : H D = c D) (hH : ∀ j < D, H j = c j + ρs (j + 1) * H (j + 1))
    (hρ : 1 < ρ) (hρs : ∀ j, 1 ≤ j → j ≤ D → ρ ≤ ρs j) (hc : ∀ j ≤ D, |c j| ≤ K)
    (hKpos : 0 < K) (hu0 : 2 ≤ u 0) (hφ : ∀ j ∈ Ioc 0 D, 0 ≤ φ j)
    (hφmax : ∀ j ∈ Ioc 0 D, φ j ≤ φmax) (hφmax0 : 0 ≤ φmax) (hjs : js ≤ D)
    (hB : 2 * K / (ρ - 1) ≤ |H js|) (hlast : ∀ j ∈ Ioc js D, |H j| < 2 * K / (ρ - 1))
    (hD : (D : 𝕜) * φmax ≤ ((ρ + 1) / 2) ^ js) :
    ∑ j ∈ range (D + 1), c j * u j ≠ 0 := by
  set B := 2 * K / (ρ - 1) with hBdef
  have hρ1 : 0 < ρ - 1 := by linarith
  have hBpos : 0 < B := div_pos (by linarith) hρ1
  apply escape D u ρs φ c H hu hHD hH hρ hρs hc (by linarith) hφ hjs hB
  have h1 : ∑ j ∈ Ioc js D, |H j| * φ j ≤ ∑ _j ∈ Ioc js D, B * φmax := by
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_Ioc.1 hj
    have hφj := hφ j (mem_Ioc.2 ⟨by omega, hj'.2⟩)
    have hφj' := hφmax j (mem_Ioc.2 ⟨by omega, hj'.2⟩)
    exact mul_le_mul (hlast j hj).le hφj' hφj hBpos.le
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul] at h1
  have h2 : ((D - js : ℕ) : 𝕜) * (B * φmax) ≤ (D : 𝕜) * (B * φmax) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le D js) (mul_nonneg hBpos.le hφmax0)
  have hq : 0 < ((ρ + 1) / 2) ^ js := pow_pos (by linarith) _
  have h3 : (D : 𝕜) * (B * φmax) ≤ B * ((ρ + 1) / 2) ^ js := by
    have := mul_le_mul_of_nonneg_left hD hBpos.le; linarith
  have h4 : B * ((ρ + 1) / 2) ^ js < u 0 * |H js| * ((ρ + 1) / 2) ^ js := by
    have : B < u 0 * |H js| := by nlinarith
    exact mul_lt_mul_of_pos_right this hq
  linarith

end Escape

lemma Td_nonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ Td 1 x := by
  unfold Td; split_ifs <;> omega

lemma iter_nonneg {x : ℤ} (hx : 0 ≤ x) (t : ℕ) : 0 ≤ (Td 1)^[t] x := by
  induction t generalizing x with
  | zero => simpa using hx
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih (Td_nonneg hx)

/-- **Escape lemma on an orbit.** Dates `τ` monotone on `0..D`, `τ D ≤ N`, `x ≥ 0` a follower of
`W`; `ρ_{j+1} = g_{j+1}/g_j`, `φ_j = g_j(σ_j − σ_{j−1})` from the word, `H` the Horner sequence of
integer coefficients `c`. If all `ρ_j ≥ ρ > 1`, `|c_j| ≤ K`, `|H_{j*}| ≥ 2K/(ρ−1)` and
`Σ_{j*<j≤D} |H_j|φ_j < u_0·|H_{j*}|·((ρ+1)/2)^{j*}` (`u_0 = T^{τ_0}x + 1`), then
`Σ_{j ≤ D} c_j·(T^{τ_j} x + 1) ≠ 0`. -/
theorem orbit_escape (W : List Bool) {N : ℕ} {x : ℤ} (hx : pw 1 x N = W) (hx0 : 0 ≤ x)
    (D : ℕ) (τ : ℕ → ℕ) (hτ : ∀ j < D, τ j ≤ τ (j + 1)) (hτN : τ D ≤ N) (c : ℕ → ℤ)
    (H : ℕ → ℚ) {ρ K : ℚ} {js : ℕ}
    (hHD : H D = c D)
    (hH : ∀ j < D, H j = c j + gw (W.take (τ (j + 1))) / gw (W.take (τ j)) * H (j + 1))
    (hρ : 1 < ρ) (hρs : ∀ j < D, ρ ≤ gw (W.take (τ (j + 1))) / gw (W.take (τ j)))
    (hc : ∀ j ≤ D, |(c j : ℚ)| ≤ K) (hjs : js ≤ D) (hB : 2 * K / (ρ - 1) ≤ |H js|)
    (hdom : ∑ j ∈ Ioc js D, |H j| * (gw (W.take (τ j)) * (sw (W.take (τ j))
        - sw (W.take (τ (j - 1))))) < (((Td 1)^[τ 0] x + 1 : ℤ) : ℚ) * |H js| * ((ρ + 1) / 2) ^ js) :
    ∑ j ∈ range (D + 1), c j * ((Td 1)^[τ j] x + 1) ≠ 0 := by
  have mono : ∀ a b, a ≤ b → b ≤ D → τ a ≤ τ b := by
    intro a b hab hbD
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact le_trans (ih (by omega)) (hτ n (by omega))
  have hτle : ∀ j ≤ D, τ j ≤ τ D := fun j hj => mono j D hj le_rfl
  have hesc := escape (𝕜 := ℚ) D (fun j => (((Td 1)^[τ j] x + 1 : ℤ) : ℚ))
    (fun j => gw (W.take (τ j)) / gw (W.take (τ (j - 1))))
    (fun j => gw (W.take (τ j)) * (sw (W.take (τ j)) - sw (W.take (τ (j - 1)))))
    (fun j => (c j : ℚ)) H
    (fun j hj => by
      simpa using (orbit_recurrence W hx (hτ j hj) (le_trans (hτle _ hj) hτN)).1)
    hHD (fun j hj => by simpa using hH j hj) hρ
    (fun j h1 h2 => by
      have := hρs (j - 1) (by omega); rwa [show j - 1 + 1 = j by omega] at this)
    hc (by
      have : (0 : ℚ) ≤ (((Td 1)^[τ 0] x : ℤ) : ℚ) := by exact_mod_cast iter_nonneg hx0 (τ 0)
      push_cast; linarith)
    (fun j hj => by
      have hj' := mem_Ioc.1 hj
      have := (orbit_recurrence W hx (hτ (j - 1) (by omega))
        (le_trans (hτle _ (by omega)) hτN)).2.2
      rwa [show j - 1 + 1 = j by omega] at this)
    hjs hB hdom
  intro h0
  apply hesc
  have : ((∑ j ∈ range (D + 1), c j * ((Td 1)^[τ j] x + 1) : ℤ) : ℚ) = 0 := by
    rw [h0]; simp
  push_cast at this ⊢
  exact this

/-! ## Part 3. The chain model (cell level) -/

/-- `V(v) = ⌈3^b v / 2^h⌉`, written as `−⌊−3^b v/2^h⌋`. -/
def V (h b : ℕ) (v : ℤ) : ℤ := -((-(3 ^ b * v)) / 2 ^ h)

/-- Integrality at cell boundaries: `2^h·V(v) = 3^b v + s`, `s = (−3^b v) mod 2^h ∈ [0, 2^h)`. -/
theorem two_pow_mul_V (h b : ℕ) (v : ℤ) :
    2 ^ h * V h b v = 3 ^ b * v + (-(3 ^ b * v)) % 2 ^ h := by
  have := Int.mul_ediv_add_emod (-(3 ^ b * v)) (2 ^ h)
  unfold V; linarith

lemma emod_bounds (h : ℕ) (a : ℤ) : 0 ≤ a % 2 ^ h ∧ a % 2 ^ h < 2 ^ h := by
  have hp : (0 : ℤ) < 2 ^ h := by positivity
  exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩

/-- `V` is the ceiling `⌈3^b v/2^h⌉`. -/
theorem V_eq_ceil (h b : ℕ) (v : ℤ) : V h b v = ⌈((3 ^ b * v : ℤ) : ℚ) / 2 ^ h⌉ := by
  have e := two_pow_mul_V h b v
  obtain ⟨r0, r1⟩ := emod_bounds h (-(3 ^ b * v))
  set r := (-(3 ^ b * v)) % 2 ^ h
  have hp : (0 : ℚ) < 2 ^ h := by positivity
  have e' : (2 : ℚ) ^ h * (V h b v : ℚ) = ((3 ^ b * v : ℤ) : ℚ) + (r : ℚ) := by exact_mod_cast e
  have r0' : (0 : ℚ) ≤ r := by exact_mod_cast r0
  have r1' : (r : ℚ) < 2 ^ h := by exact_mod_cast r1
  symm
  rw [Int.ceil_eq_iff, lt_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> nlinarith

/-- **Expansion**: if `2^h < 3^b` then `V(v) ≥ v + 1` for `v ≥ 1`. -/
theorem V_gt {h b : ℕ} (hhb : 2 ^ h < 3 ^ b) {v : ℤ} (hv : 1 ≤ v) : v + 1 ≤ V h b v := by
  have e := two_pow_mul_V h b v
  obtain ⟨r0, _⟩ := emod_bounds h (-(3 ^ b * v))
  have hhb' : (2 : ℤ) ^ h + 1 ≤ 3 ^ b := by exact_mod_cast hhb
  have hp : (0 : ℤ) < 2 ^ h := by positivity
  by_contra hc
  replace hc := not_le.mp hc
  have : 2 ^ h * V h b v ≤ 2 ^ h * v := by
    have := mul_le_mul_of_nonneg_left (show V h b v ≤ v by omega) hp.le; linarith
  nlinarith

/-- The chain from `2`: `v_j = V^[j] 2`. -/
def chain (h b : ℕ) (j : ℕ) : ℤ := (V h b)^[j] 2

theorem chain_zero (h b : ℕ) : chain h b 0 = 2 := rfl

theorem chain_succ (h b j : ℕ) : chain h b (j + 1) = V h b (chain h b j) := by
  unfold chain; rw [Function.iterate_succ_apply']

theorem chain_ge {h b : ℕ} (hhb : 2 ^ h < 3 ^ b) (j : ℕ) : (j : ℤ) + 2 ≤ chain h b j := by
  induction j with
  | zero => simp [chain_zero]
  | succ j ih =>
    rw [chain_succ]; have := V_gt hhb (v := chain h b j) (by omega); push_cast; omega

/-- The class `𝒞(h, b, φmax)` of length `m`: integers `v_0..v_m ≥ 2` with
`2^h v_{j+1} = 3^b v_j + s_j`, `0 ≤ s_j ≤ 2^h·φmax` (i.e. `v_{j+1} = ρ v_j + φ_{j+1}`,
`φ ∈ 2^{−h}ℤ ∩ [0, φmax]`, `ρ = 3^b/2^h`). Integrality only at cell boundaries. -/
def InClass (h b : ℕ) (φmax : ℚ) (m : ℕ) (v : ℕ → ℤ) : Prop :=
  (∀ j ≤ m, 2 ≤ v j) ∧
    ∀ j < m, ∃ s : ℤ, 0 ≤ s ∧ (s : ℚ) ≤ 2 ^ h * φmax ∧ 2 ^ h * v (j + 1) = 3 ^ b * v j + s

/-- The chain from `2` lies in `𝒞(h, b, φmax)` for every length, when `ρ > 1` and
`φmax ≥ 1 − 2^{−h}`. -/
theorem chain_inClass {h b : ℕ} (hhb : 2 ^ h < 3 ^ b) {φmax : ℚ}
    (hφ : 1 - 1 / 2 ^ h ≤ φmax) (m : ℕ) : InClass h b φmax m (chain h b) := by
  refine ⟨fun j _ => by have := chain_ge hhb j; omega, fun j _ => ?_⟩
  obtain ⟨r0, r1⟩ := emod_bounds h (-(3 ^ b * chain h b j))
  refine ⟨_, r0, ?_, by rw [chain_succ]; exact two_pow_mul_V h b _⟩
  have hp : (0 : ℚ) < 2 ^ h := by positivity
  have r1' : ((-(3 ^ b * chain h b j)) % 2 ^ h : ℤ) + 1 ≤ 2 ^ h := by omega
  have r1'' : (((-(3 ^ b * chain h b j)) % 2 ^ h : ℤ) : ℚ) + 1 ≤ 2 ^ h := by exact_mod_cast r1'
  have : (2 : ℚ) ^ h * (1 - 1 / 2 ^ h) = 2 ^ h - 1 := by field_simp
  nlinarith

/-- **No uniform linear floor on 𝒞** (critic-371 Statement B / critic-372 B′, structural core):
for `h ≥ 1`, `2^h < 3^b`, every `c > 0` and `B`, some length `m` has the chain from `2` in
`𝒞(h, b, φmax)` with `log₂ v_0 < c·h·m − B`. -/
theorem chain_floor_fails {h b : ℕ} (hh : 0 < h) (hhb : 2 ^ h < 3 ^ b) {φmax : ℚ}
    (hφ : 1 - 1 / 2 ^ h ≤ φmax) (c B : ℝ) (hc : 0 < c) :
    ∃ m : ℕ, InClass h b φmax m (chain h b) ∧ chain h b 0 = 2 ∧
      Real.logb 2 (chain h b 0 : ℝ) < c * h * m - B := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 + B) / (c * h))
  refine ⟨m, chain_inClass hhb hφ m, rfl, ?_⟩
  have hch : 0 < c * (h : ℝ) := mul_pos hc (by exact_mod_cast hh)
  rw [div_lt_iff₀ hch] at hm
  rw [chain_zero]; push_cast
  rw [Real.logb_self_eq_one (by norm_num)]
  nlinarith

/-- Cells `(h, h − 1)` expand from `h = 3`. -/
theorem cells_h_pred {h : ℕ} (hh : 3 ≤ h) : 2 ^ h < 3 ^ (h - 1) := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n + 1 - 1 = n - 1 + 1 by omega, pow_succ, pow_succ]; omega

/-- …but not at `h = 2` (`3 < 4`). -/
theorem cells_two_fails : ¬ (2 ^ 2 < 3 ^ (2 - 1)) := by norm_num

end CollatzConjecture.Ledger.AffineRelationEscape
