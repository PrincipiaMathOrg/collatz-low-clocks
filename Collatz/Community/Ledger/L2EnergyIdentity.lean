import Mathlib

/-!
# The L² energy identity for the p-family transfer operator, at finite level

infW-34 §3 Prop 3.1 (critic-175 item 3), stated without measure theory.

Abstract part (any finite type `X`, any bijection `L`, `0 ≤ q < 1`):
* `G q L g x := ∑' j, q^j g(L^j x)` (the ladder sum), `G_eq`: `G = g + q·G∘L`.
* `energy`: `(1 - q²) ∑ G² = ∑ g² + 2 ∑' s, q^(s+1) C(s+1)`, `C s = ∑_x g x · g(L^s x)`.
* `tsum_corr_periodic`: if `L^N = id`, `N ≥ 1`, the series is the finite sum
  `(1 - q^N)⁻¹ ∑_{s<N} q^(s+1) C(s+1)`.

Concrete part (level `k`, `L x = 4x+1` on `ZMod (3^k)`, `q = p²`):
* `T k p g y := ∑' n, [2^(n+1) y ≡ 1 (3)] · 3(1-p)p^n · g(v_{n+1} y)`, `v_b y = (2^b y - 1)/3 mod 3^k`
  (infW-34's `T_p` with `P(b) = (1-p)p^(b-1)`), defined on `y : ℕ`; `T_periodic`: it depends
  only on `y mod 3^(k+1)`, so `T_p` maps level-`k` functions to level-`(k+1)` functions.
* one-step ladder decomposition: `T_zero` (`T g (3a) = 0`), `T_one` (`T g (3a+1) = w₁·G(L a)`,
  `w₁ = 3(1-p)p`), `T_two` (`T g (3a+2) = w₂·G(2a+1)`, `w₂ = 3(1-p)`).
* `l2_identity`: `3^{-(k+1)}∑_{y<3^{k+1}} (Tg)² = ρ²[3^{-k}∑g² + 2∑_{s≥1} p^{2s} 3^{-k}C(s)]`,
  `ρ² = rho2 p = 3(1-p)/(1+p)` (`rho2_eq_three_sum_sq`: `= 3∑_b P(b)²`), `0 ≤ p < 1`.
* `Lk_period`: `L^[3^k] = id`; `l2_identity_finite` / `l2_identity_zmod`: the exact finite form
  with `2(1 - p^{2·3^k})⁻¹ ∑_{s=1}^{3^k} p^{2s}⟨g, g∘L^s⟩`. `rho2_half`: `ρ(½)² = 1`.
-/

namespace CollatzConjecture.L2EnergyIdentity

open Finset

section Abstract

variable {X : Type*} [Fintype X]

/-- Correlation `C(s) = ∑_x g x · g (L^s x)`. -/
noncomputable def C (L : X → X) (g : X → ℝ) (s : ℕ) : ℝ := ∑ x, g x * g (L^[s] x)

/-- The ladder sum `G = ∑_j q^j g∘L^j`. -/
noncomputable def G (q : ℝ) (L : X → X) (g : X → ℝ) (x : X) : ℝ := ∑' j : ℕ, q ^ j * g (L^[j] x)

/-- `B g = ∑ |g|` bounds every value of `g`. -/
lemma abs_le_B (g : X → ℝ) (x : X) : |g x| ≤ ∑ y, |g y| :=
  Finset.single_le_sum (f := fun y => |g y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

lemma summable_geom_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (g : X → ℝ) (u : ℕ → X) :
    Summable fun j : ℕ => q ^ j * g (u j) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_right
    (∑ y, |g y|)) ?_
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 j)]
  exact mul_le_mul_of_nonneg_left (abs_le_B g _) (pow_nonneg hq0 j)

lemma G_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (L : X → X) (g : X → ℝ) (x : X) :
    G q L g x = g x + q * G q L g (L x) := by
  unfold G
  rw [(summable_geom_mul hq0 hq1 g (fun j => L^[j] x)).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
  congr 1
  rw [← (summable_geom_mul hq0 hq1 g (fun j => L^[j] (L x))).tsum_mul_left]
  congr 1
  funext j
  rw [Function.iterate_succ_apply, pow_succ]
  ring

lemma sum_comp_bij {L : X → X} (hL : Function.Bijective L) (F : X → ℝ) :
    ∑ x, F (L x) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.ofBijective L hL) F

/-- The core identity: `(1-q²)‖G‖² = ‖g‖² + 2q⟨g, G∘L⟩` (no series yet). -/
lemma energy_core {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {L : X → X} (hL : Function.Bijective L)
    (g : X → ℝ) :
    (1 - q ^ 2) * ∑ x, G q L g x ^ 2 = ∑ x, g x ^ 2 + 2 * q * ∑ x, g x * G q L g (L x) := by
  have h1 : ∑ x, G q L g x ^ 2 = ∑ x, (g x + q * G q L g (L x)) ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [← G_eq hq0 hq1]
  have h2 : ∑ x, G q L g (L x) ^ 2 = ∑ x, G q L g x ^ 2 :=
    sum_comp_bij hL (fun x => G q L g x ^ 2)
  have h3 : ∑ x, (g x + q * G q L g (L x)) ^ 2 =
      ∑ x, g x ^ 2 + 2 * q * ∑ x, g x * G q L g (L x) + q ^ 2 * ∑ x, G q L g (L x) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h3, h2] at h1
  linear_combination h1

lemma summable_corr {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (L : X → X) (g : X → ℝ) :
    Summable fun s : ℕ => q ^ (s + 1) * C L g (s + 1) := by
  unfold C
  simp_rw [Finset.mul_sum]
  refine summable_sum fun x _ => ?_
  have := (summable_geom_mul hq0 hq1 g (fun s => L^[s + 1] x)).mul_left (q * g x)
  refine this.congr fun s => ?_
  rw [pow_succ]; ring

/-- `q⟨g, G∘L⟩ = ∑_{s ≥ 1} q^s C(s)`. -/
lemma cross_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (L : X → X) (g : X → ℝ) :
    q * ∑ x, g x * G q L g (L x) = ∑' s : ℕ, q ^ (s + 1) * C L g (s + 1) := by
  unfold C G
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun x _ => ?_)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; funext s
    rw [Function.iterate_succ_apply, pow_succ]; ring
  · have := (summable_geom_mul hq0 hq1 g (fun s => L^[s + 1] x)).mul_left (q * g x)
    refine this.congr fun s => ?_
    rw [pow_succ]; ring

/-- **Abstract L² identity.** `(1-q²)‖G‖² = ‖g‖² + 2∑_{s≥1} q^s C(s)`. -/
theorem energy {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {L : X → X} (hL : Function.Bijective L)
    (g : X → ℝ) :
    (1 - q ^ 2) * ∑ x, G q L g x ^ 2 =
      ∑ x, g x ^ 2 + 2 * ∑' s : ℕ, q ^ (s + 1) * C L g (s + 1) := by
  rw [energy_core hq0 hq1 hL, ← cross_eq hq0 hq1]; ring

/-- Periodic `L` (`L^N = id`, `N ≥ 1`): the correlation series is a finite geometric-weighted
sum, `∑_{s≥1} q^s C(s) = (1-q^N)⁻¹ ∑_{s=1}^{N} q^s C(s)`. -/
theorem tsum_corr_periodic {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (L : X → X) (g : X → ℝ)
    {N : ℕ} (hN0 : 0 < N) (hN : ∀ x, L^[N] x = x) :
    ∑' s : ℕ, q ^ (s + 1) * C L g (s + 1) =
      (1 - q ^ N)⁻¹ * ∑ s ∈ range N, q ^ (s + 1) * C L g (s + 1) := by
  have hS := summable_corr hq0 hq1 L g
  have hper : ∀ s, q ^ (s + N + 1) * C L g (s + N + 1) = q ^ N * (q ^ (s + 1) * C L g (s + 1)) := by
    intro s
    have : C L g (s + N + 1) = C L g (s + 1) := by
      unfold C
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show s + N + 1 = (s + 1) + N by ring, Function.iterate_add_apply, hN]
    rw [this, show s + N + 1 = N + (s + 1) by ring, pow_add]; ring
  have h := (hS.sum_add_tsum_nat_add N).symm
  simp_rw [hper] at h
  rw [tsum_mul_left] at h
  have hqN : q ^ N < 1 := pow_lt_one₀ hq0 hq1 hN0.ne'
  have hne : (1 - q ^ N) ≠ 0 := by linarith
  field_simp
  linear_combination h

end Abstract

section Concrete

/-- The ladder map `L x = 4x + 1` on `ZMod (3^k)`. -/
def Lk (k : ℕ) (x : ZMod (3 ^ k)) : ZMod (3 ^ k) := 4 * x + 1

/-- The class-2 entry map `x ↦ 2x + 1` on `ZMod (3^k)` (`v₁(3a+2) = 2a+1`). -/
def Mk (k : ℕ) (x : ZMod (3 ^ k)) : ZMod (3 ^ k) := 2 * x + 1

/-- `v_b(y) = (2^b y - 1)/3`, read mod `3^k`. -/
def vb (k b y : ℕ) : ZMod (3 ^ k) := (((2 ^ b * y - 1) / 3 : ℕ) : ZMod (3 ^ k))

/-- The level-`k` operator: for `g : ZMod (3^k) → ℝ` and `y : ℕ`,
`T_p g (y) = ∑_{b ≥ 1, 2^b y ≡ 1 (3)} 3P(b) g(v_b y)`, `P(b) = (1-p)p^(b-1)` (index `b = n+1`).
`T_p_periodic`: it depends only on `y mod 3^(k+1)`, so `T_p` maps level `k` to level `k+1`. -/
noncomputable def T (k : ℕ) (p : ℝ) (g : ZMod (3 ^ k) → ℝ) (y : ℕ) : ℝ :=
  ∑' n : ℕ, if 2 ^ (n + 1) * y % 3 = 1 then 3 * ((1 - p) * p ^ n) * g (vb k (n + 1) y) else 0

/-- `ρ(p)² = 3(1-p)/(1+p)`. -/
noncomputable def rho2 (p : ℝ) : ℝ := 3 * (1 - p) / (1 + p)

lemma rho2_eq_three_sum_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    3 * ∑' n : ℕ, ((1 - p) * p ^ n) ^ 2 = rho2 p := by
  have h : ∀ n : ℕ, ((1 - p) * p ^ n) ^ 2 = (1 - p) ^ 2 * (p ^ 2) ^ n := fun n => by ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by nlinarith)]
  unfold rho2
  have h1 : (1 - p ^ 2) ≠ 0 := by nlinarith
  have h2 : (1 + p) ≠ 0 := by linarith
  field_simp
  ring

lemma T_periodic (k : ℕ) (p : ℝ) (g : ZMod (3 ^ k) → ℝ) (y : ℕ) :
    T k p g (y + 3 ^ (k + 1)) = T k p g y := by
  unfold T
  congr 1; funext n
  have hY : 2 ^ (n + 1) * (y + 3 ^ (k + 1)) = 2 ^ (n + 1) * y + 3 * (2 ^ (n + 1) * 3 ^ k) := by
    ring
  have hc : 2 ^ (n + 1) * (y + 3 ^ (k + 1)) % 3 = 2 ^ (n + 1) * y % 3 := by
    rw [hY, Nat.add_mul_mod_self_left]
  rw [hc]
  split_ifs with h
  · congr 2
    unfold vb
    rw [hY]
    generalize 2 ^ (n + 1) * y = X at h ⊢
    have : (X + 3 * (2 ^ (n + 1) * 3 ^ k) - 1) / 3 = (X - 1) / 3 + 2 ^ (n + 1) * 3 ^ k := by
      generalize 2 ^ (n + 1) * 3 ^ k = Y; omega
    rw [this]; push_cast
    rw [show ((3 : ZMod (3 ^ k)) ^ k) = ((3 ^ k : ℕ) : ZMod (3 ^ k)) by push_cast; rfl,
      ZMod.natCast_self]
    ring
  · rfl

lemma isUnit_four (k : ℕ) : IsUnit (4 : ZMod (3 ^ k)) := by
  have := (ZMod.isUnit_iff_coprime 4 (3 ^ k)).mpr (Nat.Coprime.pow_right _ (by norm_num))
  simpa using this

lemma isUnit_two (k : ℕ) : IsUnit (2 : ZMod (3 ^ k)) := by
  have := (ZMod.isUnit_iff_coprime 2 (3 ^ k)).mpr (Nat.Coprime.pow_right _ (by norm_num))
  simpa using this

lemma Lk_bij (k : ℕ) : Function.Bijective (Lk k) := by
  refine Finite.injective_iff_bijective.mp fun x y h => ?_
  unfold Lk at h
  exact (isUnit_four k).mul_left_cancel (add_right_cancel h)

lemma Mk_bij (k : ℕ) : Function.Bijective (Mk k) := by
  refine Finite.injective_iff_bijective.mp fun x y h => ?_
  unfold Mk at h
  exact (isUnit_two k).mul_left_cancel (add_right_cancel h)

/-- Ladder recursion in `ℕ`: `ladE c 0 = c`, `ladE c (j+1) = 4·ladE c j + 1`. -/
def ladE (c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 4 * ladE c j + 1

lemma ladE_cast (k c j : ℕ) : ((ladE c j : ℕ) : ZMod (3 ^ k)) = (Lk k)^[j] (c : ZMod (3 ^ k)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ← ih]; simp [ladE, Lk]

lemma ladder_one (a j : ℕ) : 2 ^ (2 * j + 1 + 1) * (3 * a + 1) = 3 * ladE (4 * a + 1) j + 1 := by
  induction j with
  | zero => simp [ladE]; ring
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 + 1 = (2 * j + 1 + 1) + 2 by ring, pow_add,
      show 2 ^ (2 * j + 1 + 1) * 2 ^ 2 * (3 * a + 1) = 4 * (2 ^ (2 * j + 1 + 1) * (3 * a + 1)) by
        ring, ih]
    simp [ladE]; ring

lemma ladder_two (a j : ℕ) : 2 ^ (2 * j + 1) * (3 * a + 2) = 3 * ladE (2 * a + 1) j + 1 := by
  induction j with
  | zero => simp [ladE]; ring
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add,
      show 2 ^ (2 * j + 1) * 2 ^ 2 * (3 * a + 2) = 4 * (2 ^ (2 * j + 1) * (3 * a + 2)) by
        ring, ih]
    simp [ladE]; ring

lemma four_pow (j : ℕ) : ∃ e, 2 ^ (2 * j) = 3 * e + 1 := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨4 * e + 1, by rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, he]; ring⟩

lemma vb_one (k a j : ℕ) : vb k (2 * j + 1 + 1) (3 * a + 1) = (Lk k)^[j] (Lk k (a : ZMod (3 ^ k))) := by
  unfold vb
  rw [ladder_one, show (3 * ladE (4 * a + 1) j + 1 - 1) / 3 = ladE (4 * a + 1) j by omega,
    ladE_cast]
  congr 1; simp [Lk]

lemma vb_two (k a j : ℕ) : vb k (2 * j + 1) (3 * a + 2) = (Lk k)^[j] (Mk k (a : ZMod (3 ^ k))) := by
  unfold vb
  rw [ladder_two, show (3 * ladE (2 * a + 1) j + 1 - 1) / 3 = ladE (2 * a + 1) j by omega,
    ladE_cast]
  congr 1; simp [Mk]

lemma T_zero (k : ℕ) (p : ℝ) (g : ZMod (3 ^ k) → ℝ) (a : ℕ) : T k p g (3 * a) = 0 := by
  unfold T
  have : ∀ n : ℕ, ¬ (2 ^ (n + 1) * (3 * a) % 3 = 1) := fun n => by
    rw [show 2 ^ (n + 1) * (3 * a) = 3 * (2 ^ (n + 1) * a) by ring, Nat.mul_mod_right]; omega
  simp [this]

/-- One-step ladder decomposition, class 1: `Tg(3a+1) = w₁·G(L a)`, `w₁ = 3(1-p)p`, `q = p²`
(`v₂(3a+1) = 4a+1 = L a`). -/
theorem T_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) (g : ZMod (3 ^ k) → ℝ) (a : ℕ) :
    T k p g (3 * a + 1) = 3 * (1 - p) * p * G (p ^ 2) (Lk k) g (Lk k (a : ZMod (3 ^ k))) := by
  have hq0 : 0 ≤ p ^ 2 := by positivity
  have hq1 : p ^ 2 < 1 := by nlinarith
  unfold T G
  set f : ℕ → ℝ := fun n => if 2 ^ (n + 1) * (3 * a + 1) % 3 = 1 then
    3 * ((1 - p) * p ^ n) * g (vb k (n + 1) (3 * a + 1)) else 0 with hf
  have hE : (fun j => f (2 * j)) = fun _ => 0 := by
    funext j
    obtain ⟨e, he⟩ := four_pow j
    have : ¬ (2 ^ (2 * j + 1) * (3 * a + 1) % 3 = 1) := by
      rw [pow_succ, he, show (3 * e + 1) * 2 * (3 * a + 1) = 3 * (6 * e * a + 2 * e + 2 * a) + 2 by
        ring]; omega
    simp [hf, this]
  have hO : (fun j => f (2 * j + 1)) =
      fun j => 3 * (1 - p) * p * ((p ^ 2) ^ j * g ((Lk k)^[j] (Lk k (a : ZMod (3 ^ k))))) := by
    funext j
    have : 2 ^ (2 * j + 1 + 1) * (3 * a + 1) % 3 = 1 := by rw [ladder_one]; omega
    simp only [hf, this, ite_true, vb_one]
    ring
  rw [← tsum_even_add_odd (f := f) (by rw [hE]; exact summable_zero)
    (by rw [hO]; exact (summable_geom_mul hq0 hq1 g _).mul_left _), hE, hO, tsum_zero, zero_add,
    tsum_mul_left]

/-- One-step ladder decomposition, class 2: `Tg(3a+2) = w₂·G(M a)`, `w₂ = 3(1-p)`
(`v₁(3a+2) = 2a+1`). -/
theorem T_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) (g : ZMod (3 ^ k) → ℝ) (a : ℕ) :
    T k p g (3 * a + 2) = 3 * (1 - p) * G (p ^ 2) (Lk k) g (Mk k (a : ZMod (3 ^ k))) := by
  have hq0 : 0 ≤ p ^ 2 := by positivity
  have hq1 : p ^ 2 < 1 := by nlinarith
  unfold T G
  set f : ℕ → ℝ := fun n => if 2 ^ (n + 1) * (3 * a + 2) % 3 = 1 then
    3 * ((1 - p) * p ^ n) * g (vb k (n + 1) (3 * a + 2)) else 0 with hf
  have hO : (fun j => f (2 * j + 1)) = fun _ => 0 := by
    funext j
    obtain ⟨e, he⟩ := four_pow (j + 1)
    have : ¬ (2 ^ (2 * j + 1 + 1) * (3 * a + 2) % 3 = 1) := by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, he,
        show (3 * e + 1) * (3 * a + 2) = 3 * (3 * e * a + 2 * e + a) + 2 by ring]; omega
    simp [hf, this]
  have hE : (fun j => f (2 * j)) =
      fun j => 3 * (1 - p) * ((p ^ 2) ^ j * g ((Lk k)^[j] (Mk k (a : ZMod (3 ^ k))))) := by
    funext j
    have : 2 ^ (2 * j + 1) * (3 * a + 2) % 3 = 1 := by rw [ladder_two]; omega
    simp only [hf, this, ite_true, vb_two]
    rw [← pow_mul]
    ring
  rw [← tsum_even_add_odd (f := f) (by rw [hE]; exact (summable_geom_mul hq0 hq1 g _).mul_left _)
    (by rw [hO]; exact summable_zero), hE, hO, tsum_zero, add_zero, tsum_mul_left]

lemma sum_range_three_mul (F : ℕ → ℝ) (n : ℕ) :
    ∑ y ∈ range (3 * n), F y = ∑ a ∈ range n, (F (3 * a) + F (3 * a + 1) + F (3 * a + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      ih, sum_range_succ]
    ring_nf

lemma sum_range_zmod (n : ℕ) [NeZero n] (F : ZMod n → ℝ) :
    ∑ a ∈ range n, F (a : ZMod n) = ∑ x : ZMod n, F x := by
  refine Finset.sum_nbij' (fun a => (a : ZMod n)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro a ha; exact ZMod.val_cast_of_lt (Finset.mem_range.mp ha)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro a _; rfl

/-- `∑_{y < 3^(k+1)} (T g y)² = (w₁² + w₂²) ∑_x G(x)²`. -/
theorem sum_T_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) (g : ZMod (3 ^ k) → ℝ) :
    ∑ y ∈ range (3 ^ (k + 1)), T k p g y ^ 2 =
      ((3 * (1 - p) * p) ^ 2 + (3 * (1 - p)) ^ 2) * ∑ x, G (p ^ 2) (Lk k) g x ^ 2 := by
  rw [pow_succ', sum_range_three_mul]
  simp_rw [T_zero, T_one hp0 hp1, T_two hp0 hp1]
  have h1 := sum_range_zmod (3 ^ k) (fun x => (3 * (1 - p) * p * G (p ^ 2) (Lk k) g (Lk k x)) ^ 2)
  have h2 := sum_range_zmod (3 ^ k) (fun x => (3 * (1 - p) * G (p ^ 2) (Lk k) g (Mk k x)) ^ 2)
  simp only [Finset.sum_add_distrib, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  rw [h1, h2]
  have e1 := sum_comp_bij (Lk_bij k) (fun x => (3 * (1 - p) * p * G (p ^ 2) (Lk k) g x) ^ 2)
  have e2 := sum_comp_bij (Mk_bij k) (fun x => (3 * (1 - p) * G (p ^ 2) (Lk k) g x) ^ 2)
  rw [e1, e2, add_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun x _ => by ring

/-- **The L² energy identity at level `k` (series form, normalised counting measure).**
For `0 ≤ p < 1` and every real `g` on `ZMod (3^k)`:
`3^{-(k+1)} ∑_{y<3^{k+1}} (T_p g y)² = ρ(p)²·[3^{-k}∑ g² + 2∑_{s≥1} p^{2s} 3^{-k}⟨g, g∘L^s⟩]`. -/
theorem l2_identity {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) (g : ZMod (3 ^ k) → ℝ) :
    (∑ y ∈ range (3 ^ (k + 1)), T k p g y ^ 2) / 3 ^ (k + 1) =
      rho2 p * ((∑ x, g x ^ 2) / 3 ^ k +
        2 * ∑' s : ℕ, (p ^ 2) ^ (s + 1) * (C (Lk k) g (s + 1) / 3 ^ k)) := by
  have hq0 : 0 ≤ p ^ 2 := by positivity
  have hq1 : p ^ 2 < 1 := by nlinarith
  have hE := energy hq0 hq1 (Lk_bij k) g
  rw [sum_T_sq hp0 hp1]
  rw [show (∑' s : ℕ, (p ^ 2) ^ (s + 1) * (C (Lk k) g (s + 1) / 3 ^ k)) =
      (∑' s : ℕ, (p ^ 2) ^ (s + 1) * C (Lk k) g (s + 1)) / 3 ^ k by
    rw [← tsum_div_const]; congr 1; funext s; ring]
  have h1 : (1 - (p ^ 2) ^ 2) ≠ 0 := by nlinarith
  have hG : ∑ x, G (p ^ 2) (Lk k) g x ^ 2 = (∑ x, g x ^ 2 + 2 * ∑' s : ℕ,
      (p ^ 2) ^ (s + 1) * C (Lk k) g (s + 1)) / (1 - (p ^ 2) ^ 2) := by
    rw [← hE, mul_div_cancel_left₀ _ h1]
  rw [hG]
  generalize (∑ x, g x ^ 2) = S1
  generalize (∑' s : ℕ, (p ^ 2) ^ (s + 1) * C (Lk k) g (s + 1)) = S2
  unfold rho2
  have h1' : (1 - p ^ 4) ≠ 0 := by nlinarith
  have h2 : (1 + p) ≠ 0 := by linarith
  have key : ((3 * (1 - p) * p) ^ 2 + (3 * (1 - p)) ^ 2) / (1 - (p ^ 2) ^ 2) =
      3 * (3 * (1 - p) / (1 + p)) := by
    have h4 : (1 - p) ≠ 0 := by linarith
    have h5 : (1 + p ^ 2) ≠ 0 := by positivity
    rw [show 1 - (p ^ 2) ^ 2 = (1 - p) * (1 + p) * (1 + p ^ 2) by ring]
    field_simp
    ring
  rw [show ((3 * (1 - p) * p) ^ 2 + (3 * (1 - p)) ^ 2) *
      ((S1 + 2 * S2) / (1 - (p ^ 2) ^ 2)) / 3 ^ (k + 1) =
      (((3 * (1 - p) * p) ^ 2 + (3 * (1 - p)) ^ 2) / (1 - (p ^ 2) ^ 2)) * (S1 + 2 * S2) /
        (3 * 3 ^ k) by ring, key]
  have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-- `L^[j] x = 4^j x + ladE 0 j`. -/
lemma Lk_iterate (k j : ℕ) (x : ZMod (3 ^ k)) :
    (Lk k)^[j] x = 4 ^ j * x + ((ladE 0 j : ℕ) : ZMod (3 ^ k)) := by
  induction j with
  | zero => simp [ladE]
  | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [Lk, ladE]; ring

lemma ladE_zero_spec (j : ℕ) : 3 * ladE 0 j + 1 = 4 ^ j := by
  induction j with
  | zero => simp [ladE]
  | succ j ih => simp only [ladE]; rw [pow_succ, ← ih]; ring

lemma four_pow_three_pow (k : ℕ) : ∃ m, 4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) * m := by
  induction k with
  | zero => exact ⟨1, by norm_num⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 3 ^ (k + 1) * m ^ 2 + 3 ^ (2 * k + 1) * m ^ 3, ?_⟩
    rw [pow_succ 3 k, pow_mul, hm]
    ring

/-- `L` has period `3^k` on `ZMod (3^k)`. -/
theorem Lk_period (k : ℕ) (x : ZMod (3 ^ k)) : (Lk k)^[3 ^ k] x = x := by
  obtain ⟨m, hm⟩ := four_pow_three_pow k
  have hs := ladE_zero_spec (3 ^ k)
  have hl : ladE 0 (3 ^ k) = 3 ^ k * m := by
    have : 3 * ladE 0 (3 ^ k) = 3 * (3 ^ k * m) := by rw [pow_succ', mul_assoc] at hm; omega
    omega
  have h0 : ((3 ^ k : ℕ) : ZMod (3 ^ k)) = 0 := ZMod.natCast_self _
  push_cast at h0
  rw [Lk_iterate, hl]
  have h4 : ((4 : ZMod (3 ^ k)) ^ (3 ^ k)) = 1 := by
    have : (((4 ^ (3 ^ k) : ℕ)) : ZMod (3 ^ k)) = ((1 + 3 ^ (k + 1) * m : ℕ) : ZMod (3 ^ k)) := by
      rw [hm]
    push_cast at this
    rw [this, pow_succ, h0]; ring
  push_cast
  rw [h4, h0]; ring

/-- **The L² energy identity at level `k`, exact finite form.** With `N = 3^k` the order of
`L x = 4x+1` on `ZMod (3^k)`:
`‖T_p g‖² = ρ(p)²·[‖g‖² + 2(1 - p^{2N})⁻¹ ∑_{s=1}^{N} p^{2s}⟨g, g∘L^s⟩]`,
with `‖h‖² = 3^{-(k+1)}∑_{y<3^{k+1}} h(y)²`, `⟨u,v⟩ = 3^{-k}∑_{x∈ZMod 3^k} u v`. -/
theorem l2_identity_finite {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) (g : ZMod (3 ^ k) → ℝ) :
    (∑ y ∈ range (3 ^ (k + 1)), T k p g y ^ 2) / 3 ^ (k + 1) =
      rho2 p * ((∑ x, g x ^ 2) / 3 ^ k + 2 * (1 - (p ^ 2) ^ (3 ^ k))⁻¹ *
        ∑ s ∈ range (3 ^ k), (p ^ 2) ^ (s + 1) * (C (Lk k) g (s + 1) / 3 ^ k)) := by
  have hq0 : 0 ≤ p ^ 2 := by positivity
  have hq1 : p ^ 2 < 1 := by nlinarith
  rw [l2_identity hp0 hp1]
  simp_rw [mul_div_assoc']
  rw [tsum_div_const, ← Finset.sum_div,
    tsum_corr_periodic hq0 hq1 (Lk k) g (pow_pos (by norm_num) k) (Lk_period k)]
  ring

/-- Syrac (`p = ½`) is exactly critical: `ρ(½)² = 1`, so `‖T g‖² = ‖g‖² + 2∑ 4^{-s}⟨g,g∘L^s⟩`. -/
theorem rho2_half : rho2 (1 / 2) = 1 := by unfold rho2; norm_num

/-- The same identity with `T g` read on `ZMod (3^(k+1))` (level `k+1` class functions). -/
theorem l2_identity_zmod {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) (g : ZMod (3 ^ k) → ℝ) :
    (∑ y : ZMod (3 ^ (k + 1)), T k p g y.val ^ 2) / 3 ^ (k + 1) =
      rho2 p * ((∑ x, g x ^ 2) / 3 ^ k + 2 * (1 - (p ^ 2) ^ (3 ^ k))⁻¹ *
        ∑ s ∈ range (3 ^ k), (p ^ 2) ^ (s + 1) * (C (Lk k) g (s + 1) / 3 ^ k)) := by
  rw [← l2_identity_finite hp0 hp1, ← sum_range_zmod (3 ^ (k + 1))]
  congr 1
  exact Finset.sum_congr rfl fun a ha => by
    rw [ZMod.val_cast_of_lt (Finset.mem_range.mp ha)]

end Concrete

end CollatzConjecture.L2EnergyIdentity
