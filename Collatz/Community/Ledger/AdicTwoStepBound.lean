import Mathlib

/-!
# Theorem B of l2bound (confirmed by critic-365): the two-step energy bound

Geometric gap law `P(g) = (1-ρ)ρ^{g-1}` (`g ≥ 1`, untruncated), `0 ≤ ρ < 1`. Transfer operator
on finite levels (`T ρ k η : ZMod (3^(k+1)) → ℝ` for `η : ZMod (3^k) → ℝ`):

  `(Tη)(u) = Σ_{g ≥ 1} P(g)·[2^g u ≡ 1 mod 3]·η((2^g u − 1)/3)`,

written as `Σ' g, (1-ρ)ρ^g · ell k η (2^(g+1) u)` with `ell k η (1 + 3x) = η x` and `ell = 0`
off the class `1 mod 3` (`ell = Function.extend (phi k) η 0`, `phi k x = 1 + 3x`).
Energy `E j f = 3^j Σ f²`.

* **`two_step`** (Theorem B): `E_{k+2}(T²η) ≤ C₁·E_{k+1}(Tη)`, `C₁ = 3(1−ρ+ρ²)/(1+ρ+ρ²)`
  (`C1`, `C1_eq`: `= 1 + 2(1−ρ)²/(1+ρ+ρ²)`), for every real `η` on every level `k ≥ 0`;
  `two_step_sum` is the same in the form `Σ(T²η)² ≤ (C₁/3)·Σ(Tη)²`.
* `mu ρ m = T^m 1`, i.e. `μ_0 = 1`, `μ_m = Tμ_{m−1}` (l2bound §0: the law of `X mod 3^m`),
  and `L ρ m = E_m(μ_m)`.
* Closed forms: `L_one`: `L_1 = 3(1+ρ²)/(1+ρ)²`; `L_two`:
  `L_2 = 9(1+ρ²)(1−ρ+ρ²)/((1+ρ)²(1+ρ+ρ²))`; `L_two_eq`: `L_2 = C₁ L_1` (equality at `η = 1`,
  so `C₁` is sharp); `L_succ_le`: `L_{m+2} ≤ C₁ L_{m+1}`; `L_le_pow`: `L_{m+1} ≤ L_1 C₁^m`.
* Structural facts: `T_fe` (`Tη(u) = (1−ρ)·ell(2u) + ρ·Tη(2u)`), `T_support` (range of `T` is
  supported on units), `T_class_one` (`F(x) = ρF(2x)` on the class `1 mod 3`).
* Abstract core: `abstract_two_step` (any permutation `σ` of finite order `N`, `6 ∣ N`, and
  `G = (1−ρ)ℓ∘σ + ρG∘σ` with correlation bounds `cw`), `cs_class` (Cauchy–Schwarz over classes).

The proof is a variant of l2bound's: instead of the double sum (Prop 1) it uses
`‖G‖²(1−ρ²) = (1−ρ)²‖ℓ‖² + 2(1−ρ)ρ⟨ℓ,G⟩` and `(1−ρ³)⟨ℓ,G⟩ ≤ (1−ρ)ρ²‖ℓ‖²`.
-/

namespace CollatzConjecture.Ledger.AdicTwoStepBound

open Finset

/-- Correlation weights: `0` for odd `g`, `1` for `6 ∣ g`, `ρ/(1+ρ²)` for `g ≡ 2, 4 mod 6`. -/
noncomputable def cw (ρ : ℝ) (g : ℕ) : ℝ :=
  if g % 2 = 1 then 0 else if g % 6 = 0 then 1 else ρ / (1 + ρ ^ 2)

lemma cw_add_six (ρ : ℝ) (g : ℕ) : cw ρ (g + 6) = cw ρ g := by
  unfold cw
  have h1 : (g + 6) % 2 = g % 2 := by omega
  have h2 : (g + 6) % 6 = g % 6 := by omega
  rw [h1, h2]

lemma cw_six_mul_add (ρ : ℝ) (M r : ℕ) : cw ρ (6 * M + r) = cw ρ r := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 6 * (M + 1) + r = (6 * M + r) + 6 by ring, cw_add_six, ih]

/-- The block sum: `Σ_{g < 6M} ρ^g cw(g+1) = (Σ_{j<M} ρ^{6j})·(ρ² + ρ⁵)`. -/
lemma cw_block_sum (ρ : ℝ) (M : ℕ) :
    ∑ g ∈ range (6 * M), ρ ^ g * cw ρ (g + 1)
      = (∑ j ∈ range M, (ρ ^ 6) ^ j) * (ρ ^ 2 + ρ ^ 5) := by
  have hκ : ρ / (1 + ρ ^ 2) * (ρ + ρ ^ 3) = ρ ^ 2 := by
    have : (1 + ρ ^ 2) ≠ 0 := by positivity
    field_simp
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 6 * (M + 1) = 6 * M + 5 + 1 by ring]
    simp only [sum_range_succ] at *
    rw [show 6 * M + 5 + 1 = 6 * M + 6 by ring] at *
    simp only [show ∀ r, 6 * M + r + 1 = 6 * M + (r + 1) from fun r => by ring,
      cw_six_mul_add] at *
    rw [ih]
    simp only [cw]
    norm_num
    simp only [pow_add, pow_mul]
    linear_combination (ρ ^ 6) ^ M * hκ

/-! ## Part A. The abstract two-step bound -/

section Abstract
variable {β : Type*} [Fintype β]

omit [Fintype β] in
/-- Iterating `G = (1-ρ)ℓ∘σ + ρG∘σ`. -/
lemma fe_iter (σ : Equiv.Perm β) (ℓ G : β → ℝ) (ρ : ℝ)
    (hG : ∀ v, G v = (1 - ρ) * ℓ (σ v) + ρ * G (σ v)) (k : ℕ) (v : β) :
    G v = ∑ g ∈ range k, (1 - ρ) * ρ ^ g * ℓ ((σ ^ (g + 1)) v) + ρ ^ k * G ((σ ^ k) v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [ih v, sum_range_succ, hG ((σ ^ k) v), pow_succ' σ k, Equiv.Perm.mul_apply]
    ring

/-- `|Σ ℓ·ℓ∘π| ≤ Σ ℓ²` for a permutation `π`. -/
lemma corr_le_one (ℓ : β → ℝ) (π : Equiv.Perm β) :
    ∑ v, ℓ v * ℓ (π v) ≤ ∑ v, ℓ v ^ 2 := by
  have h1 : ∑ v, ℓ (π v) ^ 2 = ∑ v, ℓ v ^ 2 := Equiv.sum_comp π (fun v => ℓ v ^ 2)
  have h2 : ∑ v, 2 * (ℓ v * ℓ (π v)) ≤ ∑ v, (ℓ v ^ 2 + ℓ (π v) ^ 2) :=
    sum_le_sum fun v _ => by nlinarith [sq_nonneg (ℓ v - ℓ (π v))]
  rw [← mul_sum, sum_add_distrib, h1] at h2
  linarith

/-- **Cauchy–Schwarz over classes.** `ℓ` lives on two disjoint classes `A`, `B` with
`Σ_A ℓ² = ρ² Σ_B ℓ²`, and `π` can only pair a point of `A` with a point of `B`. Then
`|Σ ℓ·ℓ∘π| ≤ ρ/(1+ρ²)·Σ ℓ²`. -/
lemma cs_class (ℓ : β → ℝ) (π : Equiv.Perm β) (A B : β → Prop) [DecidablePred A]
    [DecidablePred B] (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hsupp : ∀ v, ℓ v ≠ 0 → A v ∨ B v) (hAB : ∀ v, A v → ¬ B v)
    (hmass : ∑ v, (if A v then ℓ v ^ 2 else 0) = ρ ^ 2 * ∑ v, (if B v then ℓ v ^ 2 else 0))
    (hπ : ∀ v, ℓ v ≠ 0 → ℓ (π v) ≠ 0 → A v ∧ B (π v)) :
    |∑ v, ℓ v * ℓ (π v)| ≤ ρ / (1 + ρ ^ 2) * ∑ v, ℓ v ^ 2 := by
  set a : β → ℝ := fun v => if A v then ℓ v else 0
  set b : β → ℝ := fun v => if B v then ℓ v else 0
  have hab : ∀ v, ℓ v * ℓ (π v) = a v * b (π v) := by
    intro v
    by_cases h1 : ℓ v = 0
    · simp [a, h1]
    by_cases h2 : ℓ (π v) = 0
    · simp [b, h2]
    obtain ⟨hA, hB⟩ := hπ v h1 h2
    simp [a, b, hA, hB]
  have hA2 : ∑ v, a v ^ 2 = ∑ v, (if A v then ℓ v ^ 2 else 0) :=
    sum_congr rfl fun v _ => by by_cases h : A v <;> simp [a, h]
  have hB2 : ∑ v, b (π v) ^ 2 = ∑ v, (if B v then ℓ v ^ 2 else 0) := by
    rw [Equiv.sum_comp π (fun v => b v ^ 2)]
    exact sum_congr rfl fun v _ => by by_cases h : B v <;> simp [b, h]
  have htot : ∑ v, ℓ v ^ 2 =
      ∑ v, (if A v then ℓ v ^ 2 else 0) + ∑ v, (if B v then ℓ v ^ 2 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h0 : ℓ v = 0
    · simp [h0]
    rcases hsupp v h0 with h | h
    · simp [h, hAB v h]
    · have : ¬ A v := fun h' => hAB v h' h
      simp [h, this]
  have hcs := sum_mul_sq_le_sq_mul_sq univ a (fun v => b (π v))
  rw [hA2, hB2, hmass] at hcs
  rw [sum_congr rfl fun v _ => hab v]
  set nB := ∑ v, (if B v then ℓ v ^ 2 else 0)
  have hnB : 0 ≤ nB := sum_nonneg fun v _ => by split_ifs <;> positivity
  have hpos : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
  have hval : ρ / (1 + ρ ^ 2) * ∑ v, ℓ v ^ 2 = ρ * nB := by
    rw [htot, hmass]; field_simp; ring
  rw [hval]
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith [hcs]

/-- **Abstract two-step bound.** `σ` a permutation of a finite set with `σ^N = 1`, `6 ∣ N`,
`G = (1-ρ)ℓ∘σ + ρG∘σ`, and the correlations of `ℓ` along `σ^g` bounded by `cw ρ g`. Then
`Σ G² ≤ (1−ρ+ρ²)/(1+ρ+ρ²)·Σ ℓ²`. -/
theorem abstract_two_step (σ : Equiv.Perm β) (N : ℕ) (hN : σ ^ N = 1) (hN0 : 0 < N)
    (h6 : 6 ∣ N) (ℓ G : β → ℝ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hG : ∀ v, G v = (1 - ρ) * ℓ (σ v) + ρ * G (σ v))
    (hcorr : ∀ g, ∑ v, ℓ v * ℓ ((σ ^ g) v) ≤ cw ρ g * ∑ v, ℓ v ^ 2) :
    ∑ v, G v ^ 2 ≤ (1 - ρ + ρ ^ 2) / (1 + ρ + ρ ^ 2) * ∑ v, ℓ v ^ 2 := by
  set S := ∑ v, ℓ v ^ 2
  set X := ∑ v, ℓ v * G v
  set Y := ∑ v, G v ^ 2
  -- energy identity
  have hY : (1 - ρ ^ 2) * Y = (1 - ρ) ^ 2 * S + 2 * (1 - ρ) * ρ * X := by
    have e1 : Y = ∑ v, ((1 - ρ) * ℓ v + ρ * G v) ^ 2 := by
      rw [← Equiv.sum_comp σ (fun v => ((1 - ρ) * ℓ v + ρ * G v) ^ 2)]
      exact sum_congr rfl fun v _ => by rw [← hG v]
    have e2 : ∑ v, ((1 - ρ) * ℓ v + ρ * G v) ^ 2
        = (1 - ρ) ^ 2 * S + 2 * (1 - ρ) * ρ * X + ρ ^ 2 * Y := by
      simp only [S, X, Y, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    rw [e1] at *; linarith [e2]
  -- the resummed cross term
  obtain ⟨M, rfl⟩ := h6
  have hM : 0 < M := by omega
  have hX : (1 - ρ ^ (6 * M)) * X
      = ∑ g ∈ range (6 * M), (1 - ρ) * ρ ^ g * ∑ v, ℓ v * ℓ ((σ ^ (g + 1)) v) := by
    have hv : ∀ v, (1 - ρ ^ (6 * M)) * G v
        = ∑ g ∈ range (6 * M), (1 - ρ) * ρ ^ g * ℓ ((σ ^ (g + 1)) v) := by
      intro v
      have := fe_iter σ ℓ G ρ hG (6 * M) v
      rw [hN, Equiv.Perm.one_apply] at this
      linarith
    simp only [X, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [show (1 - ρ ^ (6 * M)) * (ℓ v * G v) = ℓ v * ((1 - ρ ^ (6 * M)) * G v) by ring,
      hv v, mul_sum]
    exact sum_congr rfl fun g _ => by ring
  have hXle : (1 - ρ ^ (6 * M)) * X
      ≤ (1 - ρ) * S * ((∑ j ∈ range M, (ρ ^ 6) ^ j) * (ρ ^ 2 + ρ ^ 5)) := by
    rw [hX, ← cw_block_sum, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have hc := hcorr (g + 1)
    have hnn : 0 ≤ (1 - ρ) * ρ ^ g := mul_nonneg (by linarith) (pow_nonneg hρ0 g)
    calc (1 - ρ) * ρ ^ g * ∑ v, ℓ v * ℓ ((σ ^ (g + 1)) v)
        ≤ (1 - ρ) * ρ ^ g * (cw ρ (g + 1) * S) := mul_le_mul_of_nonneg_left hc hnn
      _ = (1 - ρ) * S * (ρ ^ g * cw ρ (g + 1)) := by ring
  -- geometric sum
  set Q := ∑ j ∈ range M, (ρ ^ 6) ^ j
  have hQ : Q * (1 - ρ ^ 6) = 1 - ρ ^ (6 * M) := by
    have := geom_sum_mul (ρ ^ 6) M
    rw [← pow_mul] at this
    linarith
  have hQpos : 0 < Q := by
    have : (ρ ^ 6) ^ 0 ≤ Q :=
      single_le_sum (f := fun j => (ρ ^ 6) ^ j) (fun j _ => by positivity) (mem_range.2 hM)
    simp at this; linarith
  have h6' : (1 - ρ ^ 6) * X ≤ (1 - ρ) * (ρ ^ 2 + ρ ^ 5) * S := by
    rw [← hQ] at hXle
    have : Q * ((1 - ρ ^ 6) * X) ≤ Q * ((1 - ρ) * (ρ ^ 2 + ρ ^ 5) * S) := by
      linarith
    exact le_of_mul_le_mul_left this hQpos
  have hr3 : 0 < 1 + ρ ^ 3 := by positivity
  have h3 : (1 - ρ ^ 3) * X ≤ (1 - ρ) * ρ ^ 2 * S := by
    refine le_of_mul_le_mul_left ?_ hr3
    calc (1 + ρ ^ 3) * ((1 - ρ ^ 3) * X) = (1 - ρ ^ 6) * X := by ring
      _ ≤ (1 - ρ) * (ρ ^ 2 + ρ ^ 5) * S := h6'
      _ = (1 + ρ ^ 3) * ((1 - ρ) * ρ ^ 2 * S) := by ring
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * ρ)
  have e1 : (1 - ρ ^ 2) * ((1 + ρ + ρ ^ 2) * Y)
      = (1 + ρ + ρ ^ 2) * (1 - ρ) ^ 2 * S + 2 * ρ * ((1 - ρ ^ 3) * X) := by
    linear_combination (1 + ρ + ρ ^ 2) * hY
  have e2 : (1 - ρ ^ 2) * ((1 + ρ + ρ ^ 2) * Y) ≤ (1 - ρ ^ 2) * ((1 - ρ + ρ ^ 2) * S) := by
    rw [e1]
    have : (1 - ρ ^ 2) * ((1 - ρ + ρ ^ 2) * S)
        = (1 + ρ + ρ ^ 2) * (1 - ρ) ^ 2 * S + 2 * ρ * ((1 - ρ) * ρ ^ 2 * S) := by ring
    rw [this]; linarith
  have hp2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have e3 := le_of_mul_le_mul_left e2 hp2
  have hd : 0 < 1 + ρ + ρ ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

end Abstract

/-! ## Part B. The concrete operator on `ZMod (3^k)` -/

/-- `phi k x = 1 + 3x : ZMod (3^k) → ZMod (3^(k+1))` (well defined: `3·lift` does not depend on
the lift). -/
def phi (k : ℕ) (x : ZMod (3 ^ k)) : ZMod (3 ^ (k + 1)) :=
  1 + 3 * ((x.val : ℕ) : ZMod (3 ^ (k + 1)))

lemma phi_injective (k : ℕ) : Function.Injective (phi k) := by
  intro x y h
  simp only [phi, add_right_inj] at h
  have h' : (((3 * x.val : ℕ)) : ZMod (3 ^ (k + 1))) = ((3 * y.val : ℕ) : ZMod (3 ^ (k + 1))) := by
    push_cast; exact h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hp : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  exact ZMod.val_injective _ (by omega)

/-- `ell k η (1 + 3x) = η x`, and `0` off the image (the class `1 mod 3`). -/
noncomputable def ell (k : ℕ) (η : ZMod (3 ^ k) → ℝ) : ZMod (3 ^ (k + 1)) → ℝ :=
  Function.extend (phi k) η (0 : ZMod (3 ^ (k + 1)) → ℝ)

lemma ell_phi (k : ℕ) (η : ZMod (3 ^ k) → ℝ) (x : ZMod (3 ^ k)) : ell k η (phi k x) = η x :=
  (phi_injective k).extend_apply η (0 : ZMod (3 ^ (k + 1)) → ℝ) x

lemma ell_ne_zero {k : ℕ} {η : ZMod (3 ^ k) → ℝ} {w : ZMod (3 ^ (k + 1))} (h : ell k η w ≠ 0) :
    ∃ x, phi k x = w ∧ η x ≠ 0 := by
  by_cases hw : ∃ x, phi k x = w
  · obtain ⟨x, rfl⟩ := hw
    exact ⟨x, rfl, by rwa [ell_phi] at h⟩
  · exact absurd (Function.extend_apply' η (0 : ZMod (3 ^ (k + 1)) → ℝ) w hw) (by simpa [ell] using h)

/-- **The transfer operator.** `(T η)(u) = Σ_{g ≥ 1} (1-ρ)ρ^{g-1}·ell(2^g u)`. -/
noncomputable def T (ρ : ℝ) (k : ℕ) (η : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ (k + 1))) : ℝ :=
  ∑' g : ℕ, (1 - ρ) * ρ ^ g * ell k η (2 ^ (g + 1) * u)

/-- The class map `ZMod (3^(k+1)) → ZMod 3`. -/
def cl3 (k : ℕ) : ZMod (3 ^ (k + 1)) →+* ZMod 3 :=
  ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero k)) (ZMod 3)

/-- The class map `ZMod (3^(k+2)) → ZMod 9`. -/
def cl9 (k : ℕ) : ZMod (3 ^ (k + 2)) →+* ZMod 9 :=
  ZMod.castHom (Dvd.intro_left (3 ^ k) (by ring)) (ZMod 9)

lemma cl3_natCast (k n : ℕ) : cl3 k (n : ZMod (3 ^ (k + 1))) = (n : ZMod 3) := map_natCast _ n

lemma cl3_val (k : ℕ) (x : ZMod (3 ^ (k + 1))) : cl3 k x = ((x.val : ℕ) : ZMod 3) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact cl3_natCast k _

lemma cl3_phi (k : ℕ) (x : ZMod (3 ^ k)) : cl3 k (phi k x) = 1 := by
  simp only [phi, map_add, map_one, map_mul, map_natCast]
  have : (cl3 k) 3 = 0 := by rw [map_ofNat]; decide
  rw [this]; ring

lemma cl9_phi (k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    cl9 k (phi (k + 1) x) = 1 + 3 * ((x.val : ℕ) : ZMod 9) := by
  simp only [phi, map_add, map_one, map_mul, map_natCast, map_ofNat]

lemma ell_cl3 {k : ℕ} {η : ZMod (3 ^ k) → ℝ} {w : ZMod (3 ^ (k + 1))} (h : ell k η w ≠ 0) :
    cl3 k w = 1 := by
  obtain ⟨x, rfl, -⟩ := ell_ne_zero h
  exact cl3_phi k x

lemma ell_eq_zero {k : ℕ} (η : ZMod (3 ^ k) → ℝ) {w : ZMod (3 ^ (k + 1))} (h : cl3 k w ≠ 1) :
    ell k η w = 0 := by
  by_contra h'; exact h (ell_cl3 h')

lemma ell_abs_le (k : ℕ) (η : ZMod (3 ^ k) → ℝ) (w : ZMod (3 ^ (k + 1))) :
    |ell k η w| ≤ ∑ v, |ell k η v| :=
  single_le_sum (f := fun v => |ell k η v|) (fun _ _ => abs_nonneg _) (mem_univ w)

lemma T_summable (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) (η : ZMod (3 ^ k) → ℝ)
    (u : ZMod (3 ^ (k + 1))) :
    Summable (fun g : ℕ => (1 - ρ) * ρ ^ g * ell k η (2 ^ (g + 1) * u)) := by
  refine Summable.of_norm_bounded
    (((summable_geometric_of_lt_one hρ0 hρ1).mul_left (1 - ρ)).mul_right
      (∑ v, |ell k η v|)) fun g => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ρ),
    abs_of_nonneg (pow_nonneg hρ0 g)]
  exact mul_le_mul_of_nonneg_left (ell_abs_le k η _) (by have := pow_nonneg hρ0 g; nlinarith)

/-- **Functional equation.** `Tη(u) = (1-ρ)·ell(2u) + ρ·Tη(2u)`. -/
theorem T_fe (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) (η : ZMod (3 ^ k) → ℝ)
    (u : ZMod (3 ^ (k + 1))) :
    T ρ k η u = (1 - ρ) * ell k η (2 * u) + ρ * T ρ k η (2 * u) := by
  unfold T
  rw [(T_summable ρ hρ0 hρ1 k η u).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · congr 1; funext g
    rw [show (2 : ZMod (3 ^ (k + 1))) ^ (g + 1 + 1) * u = 2 ^ (g + 1) * (2 * u) by ring]
    ring

/-- **Support on units.** `Tη(x) ≠ 0 ⇒ x ≢ 0 mod 3`. -/
theorem T_support (ρ : ℝ) (k : ℕ) (η : ZMod (3 ^ k) → ℝ) (x : ZMod (3 ^ (k + 1)))
    (h : T ρ k η x ≠ 0) : cl3 k x ≠ 0 := by
  intro h0
  apply h
  unfold T
  have : ∀ g : ℕ, (1 - ρ) * ρ ^ g * ell k η (2 ^ (g + 1) * x) = 0 := fun g => by
    rw [ell_eq_zero η (by rw [map_mul, h0, mul_zero]; decide), mul_zero]
  simp [this]

/-- **The class `1 mod 3`.** `Tη(x) = ρ·Tη(2x)` when `x ≡ 1 mod 3`. -/
theorem T_class_one (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) (η : ZMod (3 ^ k) → ℝ)
    (x : ZMod (3 ^ (k + 1))) (hx : cl3 k x = 1) : T ρ k η x = ρ * T ρ k η (2 * x) := by
  rw [T_fe ρ hρ0 hρ1 k η x, ell_eq_zero η (by rw [map_mul, hx, map_ofNat]; decide)]
  ring

/-! ## Part C. Classes mod 3 and mod 9, the doubling permutation -/

lemma key_classes (n : ℕ) (P : ZMod 3 → ZMod 9 → Prop) (h0 : P 0 1) (h1 : P 1 4) (h2 : P 2 7) :
    P (n : ZMod 3) (1 + 3 * (n : ZMod 9)) := by
  have e1 : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n 3).symm
  have e2 : 3 * (n : ZMod 9) = ((3 * (n % 3) : ℕ) : ZMod 9) := by
    have : ((3 * n : ℕ) : ZMod 9) = ((3 * (n % 3) : ℕ) : ZMod 9) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by omega)
    rw [← this]; push_cast; ring
  rw [e1, e2]
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [h]
  · exact h0
  · exact h1
  · exact h2

lemma class_link (k : ℕ) (x : ZMod (3 ^ (k + 1))) (P : ZMod 3 → ZMod 9 → Prop) (h0 : P 0 1)
    (h1 : P 1 4) (h2 : P 2 7) : P (cl3 k x) (cl9 k (phi (k + 1) x)) := by
  rw [cl3_val, cl9_phi]; exact key_classes _ P h0 h1 h2

lemma two_pow_nine (g : ℕ) : (2 : ZMod 9) ^ g = 2 ^ (g % 6) := by
  conv_lhs => rw [← Nat.div_add_mod g 6, pow_add, pow_mul]
  have : (2 : ZMod 9) ^ 6 = 1 := by decide
  rw [this, one_pow, one_mul]

lemma two_pow_three (g : ℕ) : (2 : ZMod 3) ^ g = 2 ^ (g % 2) := by
  conv_lhs => rw [← Nat.div_add_mod g 2, pow_add, pow_mul]
  have : (2 : ZMod 3) ^ 2 = 1 := by decide
  rw [this, one_pow, one_mul]

/-- The unit `2` of `ZMod (3^k)`. -/
def u2 (k : ℕ) : (ZMod (3 ^ k))ˣ := ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right k (by norm_num))

/-- Multiplication by `2` as a permutation of `ZMod (3^k)`. -/
def dbl (k : ℕ) : Equiv.Perm (ZMod (3 ^ k)) := Units.mulLeft (u2 k)

lemma dbl_apply (k : ℕ) (v : ZMod (3 ^ k)) : dbl k v = 2 * v := by
  simp [dbl, u2, ZMod.coe_unitOfCoprime]

lemma dbl_pow_apply (k g : ℕ) (v : ZMod (3 ^ k)) : (dbl k ^ g) v = 2 ^ g * v := by
  induction g with
  | zero => simp
  | succ g ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, dbl_apply]; ring

lemma dbl_pow_totient (k : ℕ) : dbl k ^ (Nat.totient (3 ^ k) * 6) = 1 := by
  have h := congrArg Units.val (ZMod.pow_totient (u2 k))
  simp only [Units.val_pow_eq_pow_val, Units.val_one, u2, ZMod.coe_unitOfCoprime] at h
  ext v
  rw [dbl_pow_apply, pow_mul]
  push_cast at h
  rw [h]; simp

/-! ## Part D. Transport `ell ↔ F` and the correlation bounds -/

lemma sum_ell_ite (k : ℕ) (F : ZMod (3 ^ k) → ℝ) (P : ZMod (3 ^ (k + 1)) → Prop)
    [DecidablePred P] :
    ∑ v, (if P v then ell k F v ^ 2 else 0) = ∑ x, (if P (phi k x) then F x ^ 2 else 0) := by
  set h : ZMod (3 ^ (k + 1)) → ℝ := fun v => if P v then ell k F v ^ 2 else 0
  have e1 : ∑ x, (if P (phi k x) then F x ^ 2 else 0) = ∑ x, h (phi k x) :=
    sum_congr rfl fun x _ => by simp [h, ell_phi]
  rw [e1, ← sum_image (fun x _ y _ hxy => phi_injective k hxy)]
  symm
  apply sum_subset (subset_univ _)
  intro v _ hv
  have : ell k F v = 0 := by
    by_contra hne
    obtain ⟨x, hx, -⟩ := ell_ne_zero hne
    exact hv (mem_image.2 ⟨x, mem_univ _, hx⟩)
  simp [h, this]

lemma sum_ell_sq (k : ℕ) (F : ZMod (3 ^ k) → ℝ) : ∑ v, ell k F v ^ 2 = ∑ x, F x ^ 2 := by
  have := sum_ell_ite k F (fun _ => True)
  simpa using this

section Main
variable (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) (η : ZMod (3 ^ k) → ℝ)

/-- On the range of `T`, `ell` lives on the classes `4, 7 mod 9`. -/
lemma ell_T_supp (v : ZMod (3 ^ (k + 2))) (h : ell (k + 1) (T ρ k η) v ≠ 0) :
    cl9 k v = 4 ∨ cl9 k v = 7 := by
  obtain ⟨x, rfl, hx⟩ := ell_ne_zero h
  have hu := T_support ρ k η x hx
  exact class_link k x (fun c d => c ≠ 0 → d = 4 ∨ d = 7) (by decide) (by decide) (by decide) hu

include hρ0 hρ1 in
/-- The class masses: `Σ_{4 mod 9} ell² = ρ²·Σ_{7 mod 9} ell²`. -/
lemma ell_T_mass :
    ∑ v, (if cl9 k v = 4 then ell (k + 1) (T ρ k η) v ^ 2 else 0)
      = ρ ^ 2 * ∑ v, (if cl9 k v = 7 then ell (k + 1) (T ρ k η) v ^ 2 else 0) := by
  set F := T ρ k η
  rw [sum_ell_ite, sum_ell_ite]
  have c4 : ∀ x, (cl9 k (phi (k + 1) x) = 4 ↔ cl3 k x = 1) := fun x =>
    class_link k x (fun c d => (d = 4 ↔ c = 1)) (by decide) (by decide) (by decide)
  have c7 : ∀ x, (cl9 k (phi (k + 1) x) = 7 ↔ cl3 k x = 2) := fun x =>
    class_link k x (fun c d => (d = 7 ↔ c = 2)) (by decide) (by decide) (by decide)
  simp only [c4, c7]
  have e1 : ∑ x, (if cl3 k x = 2 then F x ^ 2 else 0)
      = ∑ x, (if cl3 k x = 1 then F (2 * x) ^ 2 else 0) := by
    rw [← Equiv.sum_comp (dbl (k + 1)) (fun x => if cl3 k x = 2 then F x ^ 2 else 0)]
    refine sum_congr rfl fun x _ => ?_
    simp only [dbl_apply, map_mul, map_ofNat]
    have : ∀ c : ZMod 3, (2 * c = 2 ↔ c = 1) := by decide
    simp only [this]
  rw [e1, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [show F x = ρ * F (2 * x) from T_class_one ρ hρ0 hρ1 k η x hx]; ring
  · ring

include hρ0 hρ1 in
/-- The correlation bounds `Σ ell·ell(2^g ·) ≤ cw ρ g·Σ ell²` on the range of `T`. -/
lemma ell_T_corr (g : ℕ) :
    ∑ v, ell (k + 1) (T ρ k η) v * ell (k + 1) (T ρ k η) ((dbl (k + 2) ^ g) v)
      ≤ cw ρ g * ∑ v, ell (k + 1) (T ρ k η) v ^ 2 := by
  set ℓ := ell (k + 1) (T ρ k η)
  have hcl9 : ∀ v : ZMod (3 ^ (k + 2)), cl9 k (2 ^ g * v) = 2 ^ (g % 6) * cl9 k v := fun v => by
    rw [map_mul, map_pow, map_ofNat, two_pow_nine]
  unfold cw
  split_ifs with hodd h0
  · -- odd g: disjoint supports
    have : ∀ v, ℓ v * ℓ ((dbl (k + 2) ^ g) v) = 0 := by
      intro v
      by_cases hv : ℓ v = 0
      · simp [hv]
      have h1 := ell_cl3 hv
      have : ℓ ((dbl (k + 2) ^ g) v) = 0 := ell_eq_zero (T ρ k η) (by
        rw [dbl_pow_apply, map_mul, h1, map_pow, map_ofNat, two_pow_three, hodd]; decide)
      rw [this, mul_zero]
    simp [this]
  · simpa using corr_le_one ℓ (dbl (k + 2) ^ g)
  · have hsupp := ell_T_supp ρ k η
    have hmass := ell_T_mass ρ hρ0 hρ1 k η
    have h24 : g % 6 = 2 ∨ g % 6 = 4 := by omega
    rcases h24 with h2 | h4
    · refine le_trans (le_abs_self _) (cs_class ℓ (dbl (k + 2) ^ g) (fun v => cl9 k v = 4)
        (fun v => cl9 k v = 7) ρ hρ0 hsupp (fun v h h' => by rw [h] at h'; exact absurd h' (by decide))
        hmass ?_)
      intro v hv hπ
      have a1 := hsupp v hv
      have a2 := hsupp _ hπ
      rw [dbl_pow_apply, hcl9, h2] at a2 ⊢
      have : ∀ c : ZMod 9, (c = 4 ∨ c = 7) → (2 ^ 2 * c = 4 ∨ 2 ^ 2 * c = 7) →
          c = 4 ∧ 2 ^ 2 * c = 7 := by decide
      exact this _ a1 a2
    · set τ := (dbl (k + 2) ^ g)⁻¹
      have hre : ∑ v, ℓ v * ℓ ((dbl (k + 2) ^ g) v) = ∑ w, ℓ w * ℓ (τ w) := by
        rw [← Equiv.sum_comp τ (fun v => ℓ v * ℓ ((dbl (k + 2) ^ g) v))]
        refine sum_congr rfl fun w _ => ?_
        rw [show (dbl (k + 2) ^ g) (τ w) = w by simp [τ]]; ring
      rw [hre]
      refine le_trans (le_abs_self _) (cs_class ℓ τ (fun v => cl9 k v = 4)
        (fun v => cl9 k v = 7) ρ hρ0 hsupp (fun v h h' => by rw [h] at h'; exact absurd h' (by decide))
        hmass ?_)
      intro w hw hπ
      have a1 := hsupp w hw
      have a2 := hsupp _ hπ
      have hw' : cl9 k w = 2 ^ 4 * cl9 k (τ w) := by
        rw [← h4, ← hcl9, ← dbl_pow_apply]; simp [τ]
      rw [hw'] at a1 ⊢
      have : ∀ c : ZMod 9, (c = 4 ∨ c = 7) → (2 ^ 4 * c = 4 ∨ 2 ^ 4 * c = 7) →
          2 ^ 4 * c = 4 ∧ c = 7 := by decide
      exact this _ a2 a1

include hρ0 hρ1 in
/-- **Theorem B (l2bound, critic-365).** For every real `η` on `ZMod (3^k)`,
`Σ (T²η)² ≤ (1−ρ+ρ²)/(1+ρ+ρ²)·Σ (Tη)²`. -/
theorem two_step_sum :
    ∑ v, T ρ (k + 1) (T ρ k η) v ^ 2
      ≤ (1 - ρ + ρ ^ 2) / (1 + ρ + ρ ^ 2) * ∑ x, T ρ k η x ^ 2 := by
  rw [← sum_ell_sq (k + 1) (T ρ k η)]
  refine abstract_two_step (dbl (k + 2)) (Nat.totient (3 ^ (k + 2)) * 6) (dbl_pow_totient _)
    (Nat.mul_pos (Nat.totient_pos.2 (by positivity)) (by norm_num)) (dvd_mul_left 6 _)
    (ell (k + 1) (T ρ k η)) (T ρ (k + 1) (T ρ k η)) ρ hρ0 hρ1 ?_ (ell_T_corr ρ hρ0 hρ1 k η)
  intro v
  rw [dbl_apply]
  exact T_fe ρ hρ0 hρ1 (k + 1) (T ρ k η) v

end Main

/-! ## Part E. Energies, the law `μ_m`, closed forms -/

/-- Energy `E_j(f) = 3^j Σ f²`. -/
noncomputable def E (j : ℕ) (f : ZMod (3 ^ j) → ℝ) : ℝ := 3 ^ j * ∑ x, f x ^ 2

/-- `C₁ = L_2/L_1 = 3(1−ρ+ρ²)/(1+ρ+ρ²)`. -/
noncomputable def C1 (ρ : ℝ) : ℝ := 3 * (1 - ρ + ρ ^ 2) / (1 + ρ + ρ ^ 2)

lemma C1_eq (ρ : ℝ) : C1 ρ = 1 + 2 * (1 - ρ) ^ 2 / (1 + ρ + ρ ^ 2) := by
  have : (1 + ρ + ρ ^ 2) ≠ 0 := by nlinarith [sq_nonneg (ρ + 1 / 2)]
  unfold C1; field_simp; ring

/-- **Theorem B**, energy form: `E_{k+2}(T²η) ≤ C₁·E_{k+1}(Tη)` for every real `η`. -/
theorem two_step (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) (η : ZMod (3 ^ k) → ℝ) :
    E (k + 2) (T ρ (k + 1) (T ρ k η)) ≤ C1 ρ * E (k + 1) (T ρ k η) := by
  have h := two_step_sum ρ hρ0 hρ1 k η
  unfold E C1
  rw [show (3 : ℝ) ^ (k + 2) = 3 * 3 ^ (k + 1) by ring]
  have h3 : (0 : ℝ) ≤ 3 ^ (k + 1) := by positivity
  calc 3 * 3 ^ (k + 1) * ∑ x, T ρ (k + 1) (T ρ k η) x ^ 2
      ≤ 3 * 3 ^ (k + 1) * ((1 - ρ + ρ ^ 2) / (1 + ρ + ρ ^ 2) * ∑ x, T ρ k η x ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 3 * (1 - ρ + ρ ^ 2) / (1 + ρ + ρ ^ 2) * (3 ^ (k + 1) * ∑ x, T ρ k η x ^ 2) := by ring

/-- The law of `X mod 3^m`: `μ_0 = 1`, `μ_{m+1} = T μ_m`. -/
noncomputable def mu (ρ : ℝ) : (m : ℕ) → ZMod (3 ^ m) → ℝ
  | 0 => fun _ => 1
  | m + 1 => T ρ m (mu ρ m)

/-- `L_m = 3^m Σ μ_m²`. -/
noncomputable def L (ρ : ℝ) (m : ℕ) : ℝ := E m (mu ρ m)

theorem L_succ_le (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    L ρ (m + 2) ≤ C1 ρ * L ρ (m + 1) :=
  two_step ρ hρ0 hρ1 m (mu ρ m)

theorem L_le_pow (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    L ρ (m + 1) ≤ L ρ 1 * C1 ρ ^ m := by
  have hC : 0 ≤ C1 ρ := by
    unfold C1; apply div_nonneg <;> nlinarith [sq_nonneg (ρ - 1 / 2), sq_nonneg (ρ + 1 / 2)]
  induction m with
  | zero => simp
  | succ m ih =>
    calc L ρ (m + 2) ≤ C1 ρ * L ρ (m + 1) := L_succ_le ρ hρ0 hρ1 m
      _ ≤ C1 ρ * (L ρ 1 * C1 ρ ^ m) := mul_le_mul_of_nonneg_left ih hC
      _ = L ρ 1 * C1 ρ ^ (m + 1) := by ring

section Closed
variable (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
include hρ0 hρ1

lemma mu1_vals : mu ρ 1 0 = 0 ∧ mu ρ 1 1 = ρ / (1 + ρ) ∧ mu ρ 1 2 = 1 / (1 + ρ) := by
  have e0 := T_fe ρ hρ0 hρ1 0 (fun _ => (1 : ℝ)) 0
  have e1 := T_fe ρ hρ0 hρ1 0 (fun _ => (1 : ℝ)) 1
  have e2 := T_fe ρ hρ0 hρ1 0 (fun _ => (1 : ℝ)) 2
  have l1 : ell 0 (fun _ => (1 : ℝ)) 1 = 1 := by
    rw [show (1 : ZMod (3 ^ (0 + 1))) = phi 0 0 by decide, ell_phi]
  rw [show (2 : ZMod (3 ^ (0 + 1))) * 0 = 0 by decide, ell_eq_zero _ (by decide)] at e0
  rw [show (2 : ZMod (3 ^ (0 + 1))) * 1 = 2 by decide, ell_eq_zero _ (by decide)] at e1
  rw [show (2 : ZMod (3 ^ (0 + 1))) * 2 = 1 by decide, l1] at e2
  set F := T ρ 0 (fun _ => (1 : ℝ))
  change F 0 = 0 ∧ F 1 = ρ / (1 + ρ) ∧ F 2 = 1 / (1 + ρ)
  have hp : (0 : ℝ) < 1 + ρ := by linarith
  have hq : (0 : ℝ) < 1 - ρ := by linarith
  have h0 : F 0 = 0 := by
    have : (1 - ρ) * F 0 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have h2 : F 2 * (1 + ρ) = 1 := by
    have : (1 - ρ) * (F 2 * (1 + ρ)) = (1 - ρ) * 1 := by
      rw [e1] at e2; linear_combination e2
    exact mul_left_cancel₀ hq.ne' this
  refine ⟨h0, ?_, ?_⟩
  · rw [e1, eq_div_iff hp.ne']; linear_combination ρ * h2
  · rw [eq_div_iff hp.ne']; linarith

theorem L_one : L ρ 1 = 3 * (1 + ρ ^ 2) / (1 + ρ) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := mu1_vals ρ hρ0 hρ1
  have hu : (univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  unfold L E
  rw [hu, sum_insert (by decide), sum_insert (by decide), sum_singleton, h0, h1, h2]
  have hp : (1 + ρ) ≠ 0 := by linarith
  field_simp; ring

theorem L_two :
    L ρ 2 = 9 * (1 + ρ ^ 2) * (1 - ρ + ρ ^ 2) / ((1 + ρ) ^ 2 * (1 + ρ + ρ ^ 2)) := by
  obtain ⟨m0, m1, m2⟩ := mu1_vals ρ hρ0 hρ1
  have l1 : ell 1 (mu ρ 1) 1 = 0 := by
    rw [show (1 : ZMod (3 ^ (1 + 1))) = phi 1 0 by decide, ell_phi, m0]
  have l4 : ell 1 (mu ρ 1) 4 = ρ / (1 + ρ) := by
    rw [show (4 : ZMod (3 ^ (1 + 1))) = phi 1 1 by decide, ell_phi, m1]
  have l7 : ell 1 (mu ρ 1) 7 = 1 / (1 + ρ) := by
    rw [show (7 : ZMod (3 ^ (1 + 1))) = phi 1 2 by decide, ell_phi, m2]
  have lz : ∀ w : ZMod (3 ^ (1 + 1)), w ∈ ({0, 2, 3, 5, 6, 8} : Finset _) →
      ell 1 (mu ρ 1) w = 0 := fun w hw => ell_eq_zero _ (by revert w; decide)
  have e0 := T_fe ρ hρ0 hρ1 1 (mu ρ 1) 0
  rw [show (2 : ZMod (3 ^ (1 + 1))) * 0 = 0 by decide] at e0
  have e1 := T_fe ρ hρ0 hρ1 1 (mu ρ 1) 1
  rw [show (2 : ZMod (3 ^ (1 + 1))) * 1 = 2 by decide] at e1
  have e2 := T_fe ρ hρ0 hρ1 1 (mu ρ 1) 2
  rw [show (2 : ZMod (3 ^ (1 + 1))) * 2 = 4 by decide] at e2
  have e3 := T_fe ρ hρ0 hρ1 1 (mu ρ 1) 3
  rw [show (2 : ZMod (3 ^ (1 + 1))) * 3 = 6 by decide] at e3
  have e4 := T_fe ρ hρ0 hρ1 1 (mu ρ 1) 4
  rw [show (2 : ZMod (3 ^ (1 + 1))) * 4 = 8 by decide] at e4
  have e5 := T_fe ρ hρ0 hρ1 1 (mu ρ 1) 5
  rw [show (2 : ZMod (3 ^ (1 + 1))) * 5 = 1 by decide] at e5
  have e6 := T_fe ρ hρ0 hρ1 1 (mu ρ 1) 6
  rw [show (2 : ZMod (3 ^ (1 + 1))) * 6 = 3 by decide] at e6
  have e7 := T_fe ρ hρ0 hρ1 1 (mu ρ 1) 7
  rw [show (2 : ZMod (3 ^ (1 + 1))) * 7 = 5 by decide] at e7
  have e8 := T_fe ρ hρ0 hρ1 1 (mu ρ 1) 8
  rw [show (2 : ZMod (3 ^ (1 + 1))) * 8 = 7 by decide] at e8
  simp only [l1, l4, l7, lz 0 (by decide), lz 2 (by decide), lz 3 (by decide),
    lz 5 (by decide), lz 6 (by decide), lz 8 (by decide)] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  set G := T ρ 1 (mu ρ 1)
  have hp : (0 : ℝ) < 1 + ρ := by linarith
  have hq : (0 : ℝ) < 1 - ρ := by linarith
  have hd : (0 : ℝ) < 1 + ρ ^ 2 + ρ ^ 4 := by positivity
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  -- the non-units
  have g0 : G 0 = 0 := by
    have : (1 - ρ) * G 0 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have g3 : G 3 = 0 := by
    have : (1 - ρ ^ 2) * G 3 = 0 := by rw [e6] at e3; linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have g6 : G 6 = 0 := by rw [e6, g3]; ring
  -- the unit cycle 1 → 2 → 4 → 8 → 7 → 5 → 1
  have g2 : G 2 * ((1 + ρ) * (1 + ρ ^ 2 + ρ ^ 4)) = ρ := by
    have h6 : (1 - ρ) * (G 2 * ((1 + ρ) * (1 + ρ ^ 2 + ρ ^ 4)) - ρ) = 0 := by
      have hinv : ρ / (1 + ρ) + ρ ^ 2 * (1 / (1 + ρ)) = ρ := by
        field_simp
      have hG2 : G 2 * (1 - ρ ^ 6) = (1 - ρ) * ρ := by
        rw [e4, e8, e7, e5, e1] at e2
        linear_combination e2 + (1 - ρ) * hinv
      linear_combination hG2
    rcases mul_eq_zero.1 h6 with h | h
    · linarith
    · linarith
  have hD : (1 + ρ) * (1 + ρ ^ 2 + ρ ^ 4) ≠ 0 := by positivity
  have g2' : G 2 = ρ / ((1 + ρ) * (1 + ρ ^ 2 + ρ ^ 4)) := by rw [eq_div_iff hD]; exact g2
  have g1 : G 1 = ρ * G 2 := by rw [e1]; ring
  have g5 : G 5 = ρ ^ 2 * G 2 := by rw [e5, g1]; ring
  have g7 : G 7 = ρ ^ 3 * G 2 := by rw [e7, g5]; ring
  have g8 : G 8 = (1 - ρ) / (1 + ρ) + ρ ^ 4 * G 2 := by rw [e8, g7]; ring
  have g4 : G 4 = ρ * G 8 := by rw [e4]; ring
  have hu : (univ : Finset (ZMod (3 ^ 2))) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  unfold L E
  change 3 ^ 2 * ∑ x : ZMod (3 ^ 2), G x ^ 2 = _
  rw [hu]
  simp only [sum_insert (show (0 : ZMod (3 ^ 2)) ∉ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset _) by decide),
    sum_insert (show (1 : ZMod (3 ^ 2)) ∉ ({2, 3, 4, 5, 6, 7, 8} : Finset _) by decide),
    sum_insert (show (2 : ZMod (3 ^ 2)) ∉ ({3, 4, 5, 6, 7, 8} : Finset _) by decide),
    sum_insert (show (3 : ZMod (3 ^ 2)) ∉ ({4, 5, 6, 7, 8} : Finset _) by decide),
    sum_insert (show (4 : ZMod (3 ^ 2)) ∉ ({5, 6, 7, 8} : Finset _) by decide),
    sum_insert (show (5 : ZMod (3 ^ 2)) ∉ ({6, 7, 8} : Finset _) by decide),
    sum_insert (show (6 : ZMod (3 ^ 2)) ∉ ({7, 8} : Finset _) by decide),
    sum_insert (show (7 : ZMod (3 ^ 2)) ∉ ({8} : Finset _) by decide), sum_singleton]
  rw [g4, g8, g7, g5, g1, g0, g3, g6, g2']
  have h3 : (1 + ρ + ρ ^ 2) ≠ 0 := by positivity
  have h4 : (1 - ρ + ρ ^ 2) ≠ 0 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
  have h5 : (1 + ρ ^ 2 + ρ ^ 4) = (1 + ρ + ρ ^ 2) * (1 - ρ + ρ ^ 2) := by ring
  rw [h5]
  field_simp
  ring

/-- **Sharpness.** `L_2 = C₁·L_1`: at `η = 1` (level 0) Theorem B is an equality. -/
theorem L_two_eq : L ρ 2 = C1 ρ * L ρ 1 := by
  rw [L_two ρ hρ0 hρ1, L_one ρ hρ0 hρ1]
  unfold C1
  have h1 : (1 + ρ) ≠ 0 := by linarith
  have h3 : (1 + ρ + ρ ^ 2) ≠ 0 := by positivity
  field_simp
  norm_num

end Closed

end CollatzConjecture.Ledger.AdicTwoStepBound
