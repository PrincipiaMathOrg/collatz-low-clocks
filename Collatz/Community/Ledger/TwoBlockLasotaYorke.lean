import Mathlib

/-!
# Two-block Lasota–Yorke bootstrap for positive operators (fable-prf bullet 1, critic-315 item 7)

Source: fable-prf bullet 1 ("the two-quantity bootstrap closes as a Lasota–Yorke inequality, with strong
part `f₁ = B_b 1` and weak part the constants"), re-derived in critic-315 item 7 (including mixed pairs
with the convention `f₂^{(b,b′)} = B_{b′} B_b 1`, block `b` applied first). Self-contained; Mathlib only.

The statements are abstract: `B` is an `ℝ`-linear endomorphism of `X → ℝ` that is *positive*
(`0 ≤ f → 0 ≤ B f`, pointwise order). In the application `B = B_b` is the block transfer operator,
`f₁ = B 1` counts block words through `y`, and `μ = C(L,b)/3^b` is the Haar eigenvalue; none of this is
used (the proof never uses that `μ` is an eigenvalue, as critic-315 item 8 notes).

* **Lasota–Yorke** (`ly_step`, `ly_iterate`, `ly_sup`). If `f₂ = B (B 1) ≤ θ·f₁ + K` pointwise with
  `θ, K ≥ 0`, put `ρ = (θ + √(θ² + 4K))/2` (`rho θ K`) and `A = ρ − θ`. Then `h = A + f₁` satisfies
  `B h ≤ ρ h`, and for `K > 0` (so `A > 0`) `B^m 1 ≤ ρ^m (A + f₁)/A ≤ (1 + sup f₁ / A) ρ^m`.
  The general form `ly_step_of` only needs `A + θ ≤ ρ`, `K ≤ ρA`.
* **TB(c)** (`tb_step`, `tb_iterate`, `tb_sup`, `rho_tb`). If `f₂ ≤ c·μ·max(μ, f₁)` then the bootstrap
  closes with `ρ = φ_c·μ`, `φ_c = (c + √(c² + 4c))/2` (`phi c`), potential `h = αμ + f₁`, `α = φ_c − c`;
  and `rho (cμ) (cμ²) = φ_c μ` (the instance `θ = cμ`, `K = cμ²`).
* **Mixed pairs** (`mixed_step`, `mixed_word`, `mixed_word_apply`, `mixed_word_sup`). For a family `B_b`
  with `B_{b′}(B_b 1) ≤ c·μ_b·max(μ_{b′}, B_{b′} 1)` for all ordered pairs, the potentials
  `h_b = αμ_b + B_b 1` satisfy `B_{b′} h_b ≤ φ_c μ_b h_{b′}`, hence
  `B_{b_{n+1}} ⋯ B_{b_1} 1 ≤ φ_c^n·(∏_{i ≤ n} μ_{b_i})·(αμ_{b_{n+1}} + B_{b_{n+1}} 1)`
  (`word B s (n+1)`, blocks `s 0, s 1, …` applied in that order).
-/

namespace CollatzConjecture.Ceiling.TwoBlockLasotaYorke

open Finset

variable {X : Type*}

/-- `B` is positive: it maps pointwise-nonnegative functions to pointwise-nonnegative functions. -/
def IsPositive (B : Module.End ℝ (X → ℝ)) : Prop := ∀ f : X → ℝ, 0 ≤ f → 0 ≤ B f

theorem mono_of_pos {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) {f g : X → ℝ} (h : f ≤ g) :
    B f ≤ B g := by
  have := hB (g - f) (sub_nonneg.mpr h)
  rw [map_sub] at this
  exact sub_nonneg.mp this

theorem iterate_mono {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) (m : ℕ) {f g : X → ℝ}
    (h : f ≤ g) : (⇑B)^[m] f ≤ (⇑B)^[m] g := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact mono_of_pos hB ih

theorem iterate_smul (B : Module.End ℝ (X → ℝ)) (m : ℕ) (a : ℝ) (f : X → ℝ) :
    (⇑B)^[m] (a • f) = a • (⇑B)^[m] f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

/-- A supersolution `B h ≤ ρ h` (`ρ ≥ 0`) propagates: `B^m h ≤ ρ^m h`. -/
theorem iterate_le_of_le {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {h : X → ℝ} (hh : B h ≤ ρ • h) (m : ℕ) : (⇑B)^[m] h ≤ ρ ^ m • h := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    calc B ((⇑B)^[m] h) ≤ B (ρ ^ m • h) := mono_of_pos hB ih
      _ = ρ ^ m • B h := map_smul _ _ _
      _ ≤ ρ ^ m • (ρ • h) := smul_le_smul_of_nonneg_left hh (pow_nonneg hρ m)
      _ = ρ ^ (m + 1) • h := by rw [smul_smul, pow_succ]

theorem B_one_nonneg {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) (x : X) : 0 ≤ B 1 x :=
  hB 1 zero_le_one x

/-- General one-step bootstrap: if `f₂ ≤ θ f₁ + K`, `A + θ ≤ ρ` and `K ≤ ρA`, then
`B (A + f₁) ≤ ρ (A + f₁)` (fable-prf bullet 1, proof line; critic-315 item 7). -/
theorem ly_step_of {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) {θ K ρ A : ℝ}
    (hθA : A + θ ≤ ρ) (hK : K ≤ ρ * A) (hLY : ∀ x, B (B 1) x ≤ θ * B 1 x + K) :
    B (A • 1 + B 1) ≤ ρ • (A • 1 + B 1) := by
  intro x
  have h1 := B_one_nonneg hB x
  have h2 := hLY x
  have h3 : 0 ≤ (ρ - A - θ) * B 1 x := mul_nonneg (by linarith) h1
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  nlinarith

/-- The Lasota–Yorke rate `ρ = (θ + √(θ² + 4K))/2`, the positive root of `ρ² = θρ + K`. -/
noncomputable def rho (θ K : ℝ) : ℝ := (θ + √(θ ^ 2 + 4 * K)) / 2

theorem rho_mul_sub (θ K : ℝ) (hK : 0 ≤ K) : rho θ K * (rho θ K - θ) = K := by
  have hs := Real.sq_sqrt (show 0 ≤ θ ^ 2 + 4 * K by positivity)
  unfold rho
  nlinarith

theorem sub_theta_nonneg (θ K : ℝ) (hK : 0 ≤ K) : 0 ≤ rho θ K - θ := by
  have : θ ≤ √(θ ^ 2 + 4 * K) := Real.le_sqrt_of_sq_le (by linarith)
  unfold rho; linarith

theorem sub_theta_pos (θ K : ℝ) (hθ : 0 ≤ θ) (hK : 0 < K) : 0 < rho θ K - θ := by
  have : θ < √(θ ^ 2 + 4 * K) := (Real.lt_sqrt hθ).mpr (by linarith)
  unfold rho; linarith

theorem rho_nonneg (θ K : ℝ) (hθ : 0 ≤ θ) (hK : 0 ≤ K) : 0 ≤ rho θ K := by
  have := sub_theta_nonneg θ K hK; linarith

/-- **Lasota–Yorke step** (fable-prf bullet 1). `f₂ ≤ θ f₁ + K` ⇒ `h = A + f₁`, `A = ρ − θ`,
satisfies `B h ≤ ρ h` with `ρ = rho θ K`. -/
theorem ly_step {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) {θ K : ℝ} (hK : 0 ≤ K)
    (hLY : ∀ x, B (B 1) x ≤ θ * B 1 x + K) :
    B ((rho θ K - θ) • 1 + B 1) ≤ rho θ K • ((rho θ K - θ) • 1 + B 1) :=
  ly_step_of hB (by linarith) (rho_mul_sub θ K hK).ge hLY

/-- From a supersolution `B h ≤ ρ h` with `h = A + f₁`, `A > 0`: `B^m 1 ≤ ρ^m (A + f₁)/A`. -/
theorem iterate_one_le_of_step {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) {ρ A : ℝ}
    (hρ : 0 ≤ ρ) (hA : 0 < A) (hstep : B (A • 1 + B 1) ≤ ρ • (A • 1 + B 1)) (m : ℕ) (x : X) :
    (⇑B)^[m] 1 x ≤ ρ ^ m * (A + B 1 x) / A := by
  have hle : A • (1 : X → ℝ) ≤ A • 1 + B 1 := le_add_of_nonneg_right (hB 1 zero_le_one)
  have h1 := iterate_mono hB m hle
  have h2 := iterate_le_of_le hB hρ hstep m
  rw [iterate_smul] at h1
  have := (h1.trans h2) x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.one_apply, mul_one] at this
  rw [le_div_iff₀ hA]
  linarith

/-- **Lasota–Yorke, iterated** (fable-prf bullet 1): `B^m 1 ≤ ρ^m·(A + f₁)/A`, `A = ρ − θ > 0`. -/
theorem ly_iterate {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) {θ K : ℝ} (hθ : 0 ≤ θ)
    (hK : 0 < K) (hLY : ∀ x, B (B 1) x ≤ θ * B 1 x + K) (m : ℕ) (x : X) :
    (⇑B)^[m] 1 x ≤ rho θ K ^ m * ((rho θ K - θ) + B 1 x) / (rho θ K - θ) :=
  iterate_one_le_of_step hB (rho_nonneg θ K hθ hK.le) (sub_theta_pos θ K hθ hK)
    (ly_step hB hK.le hLY) m x

/-- **Lasota–Yorke, sup form** (fable-prf bullet 1 statement): `sup f_m ≤ (1 + sup f₁/A)·ρ^m`. -/
theorem ly_sup {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) {θ K M : ℝ} (hθ : 0 ≤ θ)
    (hK : 0 < K) (hLY : ∀ x, B (B 1) x ≤ θ * B 1 x + K) (hM : ∀ x, B 1 x ≤ M) (m : ℕ) (x : X) :
    (⇑B)^[m] 1 x ≤ (1 + M / (rho θ K - θ)) * rho θ K ^ m := by
  have hA := sub_theta_pos θ K hθ hK
  have hρ := pow_nonneg (rho_nonneg θ K hθ hK.le) m
  refine (ly_iterate hB hθ hK hLY m x).trans ?_
  rw [div_le_iff₀ hA]
  have e : (1 + M / (rho θ K - θ)) * rho θ K ^ m * (rho θ K - θ)
      = rho θ K ^ m * (rho θ K - θ + M) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith [hM x]) hρ

/-! ## TB(c) -/

/-- `φ_c = (c + √(c² + 4c))/2`, the positive root of `φ² = cφ + c`. -/
noncomputable def phi (c : ℝ) : ℝ := (c + √(c ^ 2 + 4 * c)) / 2

theorem phi_eq_rho (c : ℝ) : phi c = rho c c := rfl

theorem phi_mul_alpha (c : ℝ) (hc : 0 ≤ c) : phi c * (phi c - c) = c := rho_mul_sub c c hc

theorem alpha_nonneg (c : ℝ) (hc : 0 ≤ c) : 0 ≤ phi c - c := sub_theta_nonneg c c hc

theorem alpha_pos (c : ℝ) (hc : 0 < c) : 0 < phi c - c := sub_theta_pos c c hc.le hc

theorem phi_nonneg (c : ℝ) (hc : 0 ≤ c) : 0 ≤ phi c := rho_nonneg c c hc hc

/-- The instance `θ = cμ`, `K = cμ²` of the Lasota–Yorke rate is exactly `φ_c μ`. -/
theorem rho_tb (c μ : ℝ) (hc : 0 ≤ c) (hμ : 0 ≤ μ) : rho (c * μ) (c * μ ^ 2) = phi c * μ := by
  unfold rho phi
  have : (c * μ) ^ 2 + 4 * (c * μ ^ 2) = (c ^ 2 + 4 * c) * μ ^ 2 := by ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hμ]
  ring

/-- TB(c) implies the Lasota–Yorke hypothesis with `θ = cμ`, `K = cμ²` (max ≤ sum). -/
theorem tb_implies_ly {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) {c μ : ℝ} (hc : 0 ≤ c)
    (hμ : 0 ≤ μ) (hTB : ∀ x, B (B 1) x ≤ c * μ * max μ (B 1 x)) (x : X) :
    B (B 1) x ≤ c * μ * B 1 x + c * μ ^ 2 := by
  have h1 := B_one_nonneg hB x
  have hmax : max μ (B 1 x) ≤ μ + B 1 x := max_le_add_of_nonneg hμ h1
  have := mul_le_mul_of_nonneg_left hmax (mul_nonneg hc hμ)
  nlinarith [hTB x]

/-- **TB(c) step** (fable-prf bullet 1): `h = αμ + f₁`, `α = φ_c − c`, satisfies `B h ≤ φ_c μ h`. -/
theorem tb_step {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 ≤ μ)
    (hTB : ∀ x, B (B 1) x ≤ c * μ * max μ (B 1 x)) :
    B (((phi c - c) * μ) • 1 + B 1) ≤ (phi c * μ) • (((phi c - c) * μ) • 1 + B 1) := by
  refine ly_step_of hB (θ := c * μ) (K := c * μ ^ 2) (by nlinarith) ?_ (tb_implies_ly hB hc hμ hTB)
  have := phi_mul_alpha c hc
  have : phi c * μ * ((phi c - c) * μ) = c * μ ^ 2 := by linear_combination μ ^ 2 * this
  linarith

/-- **TB(c), iterated**: `B^m 1 ≤ (φ_c μ)^m (αμ + f₁)/(αμ)`. -/
theorem tb_iterate {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) {c μ : ℝ} (hc : 0 < c)
    (hμ : 0 < μ) (hTB : ∀ x, B (B 1) x ≤ c * μ * max μ (B 1 x)) (m : ℕ) (x : X) :
    (⇑B)^[m] 1 x ≤ (phi c * μ) ^ m * ((phi c - c) * μ + B 1 x) / ((phi c - c) * μ) :=
  iterate_one_le_of_step hB (mul_nonneg (phi_nonneg c hc.le) hμ.le)
    (mul_pos (alpha_pos c hc) hμ) (tb_step hB hc.le hμ.le hTB) m x

/-- **TB(c), sup form**: `sup B^m 1 ≤ (1 + sup f₁/(αμ))·(φ_c μ)^m`, i.e. `ρ ≤ φ_c μ`. -/
theorem tb_sup {B : Module.End ℝ (X → ℝ)} (hB : IsPositive B) {c μ M : ℝ} (hc : 0 < c)
    (hμ : 0 < μ) (hTB : ∀ x, B (B 1) x ≤ c * μ * max μ (B 1 x)) (hM : ∀ x, B 1 x ≤ M)
    (m : ℕ) (x : X) :
    (⇑B)^[m] 1 x ≤ (1 + M / ((phi c - c) * μ)) * (phi c * μ) ^ m := by
  have hK : 0 < c * μ ^ 2 := by positivity
  have := ly_sup hB (mul_nonneg hc.le hμ.le) hK (tb_implies_ly hB hc.le hμ.le hTB) hM m x
  have hr := rho_tb c μ hc.le hμ.le
  rwa [hr, show phi c * μ - c * μ = (phi c - c) * μ by ring] at this

/-! ## Mixed pairs -/

variable {ι : Type*}

/-- `word B s n = B_{s(n−1)} ⋯ B_{s 0} 1` (block `s 0` applied first). -/
def word (B : ι → Module.End ℝ (X → ℝ)) (s : ℕ → ι) : ℕ → (X → ℝ)
  | 0 => 1
  | n + 1 => B (s n) (word B s n)

/-- The potential `h_b = αμ_b + B_b 1`, `α = φ_c − c`. -/
noncomputable def pot (B : ι → Module.End ℝ (X → ℝ)) (μ : ι → ℝ) (c : ℝ) (b : ι) : X → ℝ :=
  ((phi c - c) * μ b) • 1 + B b 1

/-- **Mixed step** (fable-prf bullet 1 "Mixed profiles"; critic-315 item 7, convention
`f₂^{(b,b′)} = B_{b′} B_b 1`): TB(c) for every ordered pair gives `B_{b′} h_b ≤ φ_c μ_b h_{b′}`. -/
theorem mixed_step {B : ι → Module.End ℝ (X → ℝ)} (hB : ∀ b, IsPositive (B b)) {μ : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hμ : ∀ b, 0 ≤ μ b)
    (hTB : ∀ b b' x, B b' (B b 1) x ≤ c * μ b * max (μ b') (B b' 1 x)) (b b' : ι) :
    B b' (pot B μ c b) ≤ (phi c * μ b) • pot B μ c b' := by
  intro x
  have h1 := B_one_nonneg (hB b') x
  have hmax : max (μ b') (B b' 1 x) ≤ μ b' + B b' 1 x := max_le_add_of_nonneg (hμ b') h1
  have h2 := (hTB b b' x).trans (mul_le_mul_of_nonneg_left hmax (mul_nonneg hc (hμ b)))
  have e := phi_mul_alpha c hc
  simp only [pot, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
    mul_one]
  have key : phi c * μ b * ((phi c - c) * μ b' + B b' 1 x)
      = (phi c - c) * μ b * B b' 1 x + c * μ b * (μ b' + B b' 1 x) := by
    have : phi c * μ b * ((phi c - c) * μ b') = c * μ b * μ b' := by
      linear_combination (μ b * μ b') * e
    linear_combination this
  linarith

/-- **Mixed words**: `B_{s n} ⋯ B_{s 0} 1 ≤ φ_c^n·(∏_{i<n} μ_{s i})·h_{s n}`. -/
theorem mixed_word {B : ι → Module.End ℝ (X → ℝ)} (hB : ∀ b, IsPositive (B b)) {μ : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hμ : ∀ b, 0 ≤ μ b)
    (hTB : ∀ b b' x, B b' (B b 1) x ≤ c * μ b * max (μ b') (B b' 1 x)) (s : ℕ → ι) (n : ℕ) :
    word B s (n + 1) ≤ (phi c ^ n * ∏ i ∈ range n, μ (s i)) • pot B μ c (s n) := by
  induction n with
  | zero =>
    simp only [word, pow_zero, range_zero, prod_empty, mul_one, one_smul, pot]
    exact le_add_of_nonneg_left (smul_nonneg (mul_nonneg (alpha_nonneg c hc) (hμ _)) zero_le_one)
  | succ n ih =>
    have hcoef : 0 ≤ phi c ^ n * ∏ i ∈ range n, μ (s i) :=
      mul_nonneg (pow_nonneg (phi_nonneg c hc) n) (prod_nonneg fun i _ => hμ _)
    show B (s (n + 1)) (word B s (n + 1)) ≤ _
    calc B (s (n + 1)) (word B s (n + 1))
        ≤ B (s (n + 1)) ((phi c ^ n * ∏ i ∈ range n, μ (s i)) • pot B μ c (s n)) :=
          mono_of_pos (hB _) ih
      _ = (phi c ^ n * ∏ i ∈ range n, μ (s i)) • B (s (n + 1)) (pot B μ c (s n)) := map_smul _ _ _
      _ ≤ (phi c ^ n * ∏ i ∈ range n, μ (s i)) • ((phi c * μ (s n)) • pot B μ c (s (n + 1))) :=
          smul_le_smul_of_nonneg_left (mixed_step hB hc hμ hTB _ _) hcoef
      _ = (phi c ^ (n + 1) * ∏ i ∈ range (n + 1), μ (s i)) • pot B μ c (s (n + 1)) := by
          rw [smul_smul, prod_range_succ, pow_succ]; ring_nf

/-- **Mixed words, pointwise**: `B_{s n} ⋯ B_{s 0} 1 (x) ≤ φ_c^n·∏_{i<n} μ_{s i}·(αμ_{s n} + f₁^{(s n)}(x))`. -/
theorem mixed_word_apply {B : ι → Module.End ℝ (X → ℝ)} (hB : ∀ b, IsPositive (B b)) {μ : ι → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hμ : ∀ b, 0 ≤ μ b)
    (hTB : ∀ b b' x, B b' (B b 1) x ≤ c * μ b * max (μ b') (B b' 1 x)) (s : ℕ → ι) (n : ℕ)
    (x : X) :
    word B s (n + 1) x ≤
      phi c ^ n * (∏ i ∈ range n, μ (s i)) * ((phi c - c) * μ (s n) + B (s n) 1 x) := by
  have := mixed_word hB hc hμ hTB s n x
  simpa [pot] using this

/-- **Mixed words, sup form** (fable-prf bullet 1): `sup B_{b_m}⋯B_{b_1} 1 ≤
φ_c^{m−1}·∏_{i<m} μ_{b_i}·(αμ_{b_m} + sup f₁^{(b_m)})`, here with `m = n + 1`. -/
theorem mixed_word_sup {B : ι → Module.End ℝ (X → ℝ)} (hB : ∀ b, IsPositive (B b)) {μ : ι → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hμ : ∀ b, 0 ≤ μ b)
    (hTB : ∀ b b' x, B b' (B b 1) x ≤ c * μ b * max (μ b') (B b' 1 x)) {M : ι → ℝ}
    (hM : ∀ b x, B b 1 x ≤ M b) (s : ℕ → ι) (n : ℕ) (x : X) :
    word B s (n + 1) x ≤
      phi c ^ n * (∏ i ∈ range n, μ (s i)) * ((phi c - c) * μ (s n) + M (s n)) := by
  refine (mixed_word_apply hB hc hμ hTB s n x).trans ?_
  have hcoef : 0 ≤ phi c ^ n * ∏ i ∈ range n, μ (s i) :=
    mul_nonneg (pow_nonneg (phi_nonneg c hc) n) (prod_nonneg fun i _ => hμ _)
  exact mul_le_mul_of_nonneg_left (by linarith [hM (s n) x]) hcoef

end CollatzConjecture.Ceiling.TwoBlockLasotaYorke
