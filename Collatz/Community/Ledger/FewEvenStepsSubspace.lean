import Collatz.Community.Ledger.FewEvenSteps
import Collatz.Community.Ledger.RatPlacesHeights

/-!
# Theorem E (break-T3b) from `SchmidtSubspaceEffective`

Part 1 (`rho`): `ρ(q) = |q|·|q|₂·|q|₃` on `ℚ`; multiplicative, `ρ(2^α 3^β) = 1`, `ρ(n) ≥ 1` for
nonzero integers.

Part 2 (`small_prod_le`, `subspace_step`): one application of the effective Subspace statement at
`K = ℚ`, `S = {2,3}` to a positive integer vector `y : Fin r → ℤ` whose entries other than `y k0`
are `{2,3}`-units, with coordinate forms at `∞` and `3`, and at `2` the positive form `b = a/D`
(with `∑ aᵢ yᵢ = D Y`) in place of the `k0`-th coordinate. The `small` product of the primitive
vector `z = y / gcd y` is at most `|y_{k0}|·|y_{k0}|₃·|Y|₂` (L3 of break-T3b), and the step
returns: small height of `z`, or a large product, or an integer relation `c ⬝ y = 0` with
`|cᵢ| ≤ exp(4^r (r+1)² (1 + log A))`.

Part 3 (`elim_int`): L5 with integer numerators (positivity, index kept, height `2AC`).

No `v₂(m+1) = i₁` (L1) is needed: the gcd `G` enters only through `ρ(G) ≥ 1`.

Part 4: the Collatz vector `yv m t` on `J0 = {0} ∪ {i+1 : i < t, xᵢ even}`:
`∑ yv = 2^t (x_t + 1)`, the product bound `≤ (m+1)/2^t`, entries `≤ 6^t`, and L4 in the form
`m + 1 ≤ 2^e · (y₀ / G)` for every common divisor `G` of `y₀` and some `y_j`, `j ≠ 0`.

Part 5 (`theoremE`): the descent, and the case split
(i) `2^t < (m+1)·6^{t/(τ+1)}`, (ii) `2^t ≤ e^{η*(e)}(m+1)`, (iii) `m+1 < 2^e e^{Θ(e,τ)}`,
and `theoremE_large`: for `t > T₀(e,τ) = θ^{e+1}(e + Θ/log 2 + 1)/(θ−1)`,
`log₂(m+1) > t(1 − (θ+1)/(τ+1))`. `Θ(e,τ) = 2^{E(e,τ)}(1 + η*(e) + log 6)` with `E` and `η*`
exactly as in break-T3b §3. Everything is conditional on the hypothesis
`hS : SchmidtSubspaceEffective` (RatPlacesHeights: verbatim copy of lsernau/abc-lean
`Statements.schmidt_subspace_effective`); no axiom is added.
-/

namespace CollatzConjecture.Ledger.FewEvenStepsSubspace

open Finset CollatzConjecture.Ledger.FewEvenSteps CollatzConjecture.Ledger.RatPlacesHeights

/-! ## Part 1. `ρ(q) = |q| |q|₂ |q|₃` -/

/-- `ρ(q) = |q| · |q|₂ · |q|₃`. -/
noncomputable def rho (q : ℚ) : ℚ := |q| * padicNorm 2 q * padicNorm 3 q

theorem rho_mul (q r : ℚ) : rho (q * r) = rho q * rho r := by
  unfold rho; rw [abs_mul, padicNorm.mul, padicNorm.mul]; ring

theorem rho_div (q r : ℚ) : rho (q / r) = rho q / rho r := by
  unfold rho; rw [abs_div, padicNorm.div, padicNorm.div]; ring

theorem rho_one : rho 1 = 1 := by simp [rho]

theorem rho_pow (q : ℚ) (n : ℕ) : rho (q ^ n) = rho q ^ n := by
  induction n with
  | zero => simp [rho_one]
  | succ n ih => rw [pow_succ, rho_mul, ih, pow_succ]

theorem padicNorm_two_two : padicNorm 2 (2 : ℚ) = 1 / 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := padicNorm.padicNorm_p_of_prime (p := 2)
  simpa using this

theorem padicNorm_three_three : padicNorm 3 (3 : ℚ) = 1 / 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := padicNorm.padicNorm_p_of_prime (p := 3)
  simpa using this

theorem padicNorm_three_two : padicNorm 3 (2 : ℚ) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := padicNorm.padicNorm_of_prime_of_ne (p := 3) (q := 2) (by norm_num)
  simpa using this

theorem padicNorm_two_three : padicNorm 2 (3 : ℚ) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := padicNorm.padicNorm_of_prime_of_ne (p := 2) (q := 3) (by norm_num)
  simpa using this

theorem rho_two : rho 2 = 1 := by
  unfold rho; rw [padicNorm_two_two, padicNorm_three_two]; norm_num

theorem rho_three : rho 3 = 1 := by
  unfold rho; rw [padicNorm_two_three, padicNorm_three_three]; norm_num

/-- `ρ(2^α 3^β) = 1`. -/
theorem rho_two_pow_mul_three_pow (α β : ℕ) : rho (2 ^ α * 3 ^ β) = 1 := by
  rw [rho_mul, rho_pow, rho_pow, rho_two, rho_three]; simp

/-- `|p^k w|_p = p^{-k} |w|_p`. -/
theorem padicNorm_pow_mul (p : ℕ) [Fact p.Prime] (k : ℕ) (w : ℚ) :
    padicNorm p ((p : ℚ) ^ k * w) = ((p : ℚ) ^ k)⁻¹ * padicNorm p w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, mul_comm (p : ℚ), ← mul_assoc, padicNorm.mul, ih,
      padicNorm.padicNorm_p_of_prime]
    rw [padicNorm.mul] at *
    ring

/-- `ρ(n) ≥ 1` for a nonzero integer `n`. -/
theorem one_le_rho_int {n : ℤ} (hn : n ≠ 0) : 1 ≤ rho n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set u := padicValInt 2 n
  set w := padicValInt 3 n
  have h2 : ((2 : ℤ) ^ u) ∣ n := by exact_mod_cast padicValInt_dvd n
  have h3 : ((3 : ℤ) ^ w) ∣ n := by exact_mod_cast padicValInt_dvd n
  have hcop : IsCoprime ((2 : ℤ) ^ u) (3 ^ w) :=
    IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
  have h6 : (2 : ℤ) ^ u * 3 ^ w ∣ n := hcop.mul_dvd h2 h3
  have hle : (2 : ℤ) ^ u * 3 ^ w ≤ |n| :=
    Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr h6)
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have e2 : padicNorm 2 (n : ℚ) = ((2 : ℚ) ^ u)⁻¹ := by
    rw [padicNorm.eq_zpow_of_ne_zero hq, padicValRat.of_int, zpow_neg, zpow_natCast]; rfl
  have e3 : padicNorm 3 (n : ℚ) = ((3 : ℚ) ^ w)⁻¹ := by
    rw [padicNorm.eq_zpow_of_ne_zero hq, padicValRat.of_int, zpow_neg, zpow_natCast]; rfl
  unfold rho
  rw [e2, e3]
  have hleq : (2 : ℚ) ^ u * 3 ^ w ≤ |(n : ℚ)| := by exact_mod_cast hle
  have hpos : (0 : ℚ) < 2 ^ u * 3 ^ w := by positivity
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

/-! ## Part 2. One application of the Subspace statement -/

/-- An integer vector with entries bounded by `A` has `logHeight ≤ log A`. -/
theorem logHeight_le_of_int {k : ℕ} (w : Fin k → ℤ) (hw : w ≠ 0) {A : ℝ}
    (hA : ∀ i, (|w i| : ℝ) ≤ A) :
    Height.logHeight (((↑) : ℤ → ℚ) ∘ w) ≤ Real.log A := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  have : Nonempty (Fin k) := ⟨i₀⟩
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨i₀, mem_univ _⟩
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd w hne
  set G := univ.gcd w
  have hG : G ≠ 0 := by
    intro h0
    have := hg i₀ (mem_univ _)
    rw [h0, zero_mul] at this
    exact hi₀ this
  have hfun : (((↑) : ℤ → ℚ) ∘ w) = (G : ℚ) • (((↑) : ℤ → ℚ) ∘ g) := by
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [hg i (mem_univ _)]; push_cast; ring
  rw [hfun, Height.logHeight_smul_eq_logHeight _ (by exact_mod_cast hG),
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hg1]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => |g j|)
  rw [← hi]
  have hgi : g i ≠ 0 := by
    intro h0
    have hle : ∀ j, |g j| ≤ |g i| := fun j => by
      rw [hi]; exact le_ciSup (f := fun j => |g j|) (Finite.bddAbove_range _) j
    have : ∀ j ∈ (univ : Finset (Fin k)), g j = 0 := fun j _ => by
      have := hle j; rw [h0, abs_zero] at this; exact abs_nonpos_iff.mp this
    rw [Finset.gcd_eq_zero_iff.mpr this] at hg1
    exact zero_ne_one hg1
  have hpos : (0 : ℝ) < |(g i : ℝ)| := by
    rw [abs_pos]; exact_mod_cast hgi
  apply Real.log_le_log (by push_cast; exact hpos)
  have h1 : |(g i : ℝ)| ≤ |(w i : ℝ)| := by
    have := hg i (mem_univ _)
    rw [this]; push_cast; rw [abs_mul]
    have : (1 : ℝ) ≤ |(G : ℝ)| := by
      have : (1 : ℤ) ≤ |G| := Int.one_le_abs hG
      exact_mod_cast this
    nlinarith [abs_nonneg (g i : ℝ)]
  push_cast
  exact h1.trans (by simpa using hA i)

/-- The forms at the place `2`: `b` at `k0`, the coordinate `eᵢ` at `i ≠ k0`. -/
noncomputable def M2fam {r : ℕ} (k0 : Fin r) (b : Fin r → ℚ) : Fin r → Fin r → ℚ :=
  fun i => if i = k0 then b else Pi.single i 1

/-- The `2`-adic family: `b` at `k0`, coordinate `eᵢ` elsewhere. Independent iff `b k0 ≠ 0`. -/
theorem M2_linearIndependent {r : ℕ} (k0 : Fin r) (b : Fin r → ℚ) (hb : b k0 ≠ 0) :
    LinearIndependent ℚ (M2fam k0 b) := by
  unfold M2fam
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hk : g k0 = 0 := by
    have := congrFun hg k0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Finset.sum_eq_single k0 (fun j _ hj => by simp [hj, Ne.symm hj])
      (by simp)] at this
    simp at this
    rcases this with h | h
    · exact h
    · exact absurd h hb
  intro i
  by_cases hi : i = k0
  · rw [hi]; exact hk
  · have := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← Finset.add_sum_erase _ _ (mem_univ k0), Finset.sum_eq_single i
      (fun j hj hji => by
        have : j ≠ k0 := (Finset.mem_erase.mp hj).1
        simp [this, hji])
      (by simp [hi])] at this
    simpa [hk, hi] using this

/-- The constant of `large` for dimension `r`, `R` forms and parameter `τ`. -/
noncomputable def bigC (r R τ : ℕ) : ℝ :=
  2 ^ ((16 * (r + R + 1)) ^ (3 * r + 37) * (τ + 1) ^ 4 * (Nat.log 2 ((1 + 1) * (τ + 1)) + 1) ^ 3)

theorem bigC_mono {r R r' R' : ℕ} (τ : ℕ) (hr : r ≤ r') (hR : R ≤ R') :
    bigC r R τ ≤ bigC r' R' τ := by
  unfold bigC
  apply pow_le_pow_right₀ (by norm_num)
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  calc (16 * (r + R + 1)) ^ (3 * r + 37) ≤ (16 * (r' + R' + 1)) ^ (3 * r + 37) :=
        Nat.pow_le_pow_left (by omega) _
    _ ≤ (16 * (r' + R' + 1)) ^ (3 * r' + 37) := Nat.pow_le_pow_right (by omega) (by omega)

theorem bigC_pos (r R τ : ℕ) : 0 < bigC r R τ := by unfold bigC; positivity

theorem le_bigC (r R τ : ℕ) : (τ : ℝ) + 1 ≤ bigC r R τ := by
  unfold bigC
  set N := (16 * (r + R + 1)) ^ (3 * r + 37) * (τ + 1) ^ 4 * (Nat.log 2 ((1 + 1) * (τ + 1)) + 1) ^ 3
  have hN : τ + 1 ≤ N := by
    have h1 : 1 ≤ (16 * (r + R + 1)) ^ (3 * r + 37) := Nat.one_le_pow _ _ (by omega)
    have h2 : τ + 1 ≤ (τ + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h3 : 1 ≤ (Nat.log 2 ((1 + 1) * (τ + 1)) + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc τ + 1 ≤ 1 * (τ + 1) ^ 4 * 1 := by simpa using h2
      _ ≤ N := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h3
  have : ((τ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ N := by
    have := Nat.lt_two_pow_self (n := N)
    exact_mod_cast (hN.trans this.le)
  push_cast at this; exact this

attribute [irreducible] bigC


/-- **L3, the product.** For `y` positive with `ρ(yᵢ) = 1` off `k0`, `y = G z`, and
`∑ aᵢ yᵢ = D Y`, the product of the forms of break-T3b at `z` (without the `‖z‖^{-r}`) is at
most `|y_{k0}| |y_{k0}|₃ |Y|₂`. -/
theorem small_prod_le {r : ℕ} (y z a : Fin r → ℤ) (G D Y : ℤ) (hG : 0 < G) (hD : 0 < D)
    (k0 : Fin r) (hyz : ∀ i, y i = G * z i)
    (hunit : ∀ i, i ≠ k0 → rho (y i) = 1) (hsum : ∑ i, a i * y i = D * Y) :
    (∏ i, |(z i : ℚ)|) *
      ((∏ i, padicNorm 2 (M2fam k0 (fun j => (a j : ℚ) / D) i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z))) *
        ∏ i, padicNorm 3 (z i : ℚ)) ≤
      |(y k0 : ℚ)| * padicNorm 3 (y k0 : ℚ) * padicNorm 2 (Y : ℚ) := by
  have hGq : (G : ℚ) ≠ 0 := by exact_mod_cast hG.ne'
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hzq : ∀ i, (z i : ℚ) = (y i : ℚ) / G := fun i => by
    rw [hyz i]; push_cast; field_simp
  -- the form `b` at `z`
  have hb : (fun j => (a j : ℚ) / D) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z) = (Y : ℚ) / G := by
    simp only [dotProduct, Function.comp_apply, hzq]
    have : (∑ i, (a i : ℚ) * y i) = D * Y := by exact_mod_cast hsum
    rw [show (∑ i, (a i : ℚ) / D * ((y i : ℚ) / G)) = (∑ i, (a i : ℚ) * y i) / (D * G) by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp]
    rw [this]; field_simp
  have hform : ∀ i, M2fam k0 (fun j => (a j : ℚ) / D) i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z) =
      if i = k0 then (Y : ℚ) / G else (z i : ℚ) := by
    intro i; unfold M2fam; split_ifs
    · exact hb
    · simp [single_dotProduct]
  simp only [hform]
  set f : Fin r → ℚ := fun i => if i = k0 then (Y : ℚ) / G else (z i : ℚ)
  -- split off `k0`
  have hsplit : ∀ g : Fin r → ℚ, ∏ i, g i = g k0 * ∏ i ∈ univ.erase k0, g i := fun g =>
    (Finset.mul_prod_erase _ _ (mem_univ k0)).symm
  have hferase : ∏ i ∈ univ.erase k0, padicNorm 2 (f i) =
      ∏ i ∈ univ.erase k0, padicNorm 2 (z i : ℚ) :=
    Finset.prod_congr rfl fun i hi => by simp [f, (Finset.mem_erase.mp hi).1]
  rw [hsplit (fun i => padicNorm 2 (f i)), hferase]
  simp only [f, ↓reduceIte]
  -- each factor off `k0`
  have hrhoG : 1 ≤ rho G := one_le_rho_int hG.ne'
  have hrho_off : ∀ i ∈ univ.erase k0,
      |(z i : ℚ)| * padicNorm 2 (z i : ℚ) * padicNorm 3 (z i : ℚ) ≤ 1 := by
    intro i hi
    have h := hunit i (Finset.mem_erase.mp hi).1
    have : rho (z i) = rho (y i) / rho G := by rw [hzq, rho_div]
    rw [h] at this
    have hle : rho (z i) ≤ 1 := by
      rw [this, div_le_one (by linarith)]; exact hrhoG
    simpa [rho] using hle
  have hprod_off : ∏ i ∈ univ.erase k0,
      (|(z i : ℚ)| * padicNorm 2 (z i : ℚ) * padicNorm 3 (z i : ℚ)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => by
      have := padicNorm.nonneg (p := 2) (z i : ℚ)
      have := padicNorm.nonneg (p := 3) (z i : ℚ)
      positivity) hrho_off
  rw [hsplit (fun i => |(z i : ℚ)|), hsplit (fun i => padicNorm 3 (z i : ℚ))]
  have hrearr : (|(z k0 : ℚ)| * ∏ i ∈ univ.erase k0, |(z i : ℚ)|) *
      ((padicNorm 2 ((Y : ℚ) / G) * ∏ i ∈ univ.erase k0, padicNorm 2 (z i : ℚ)) *
        (padicNorm 3 (z k0 : ℚ) * ∏ i ∈ univ.erase k0, padicNorm 3 (z i : ℚ))) =
      (|(z k0 : ℚ)| * padicNorm 2 ((Y : ℚ) / G) * padicNorm 3 (z k0 : ℚ)) *
        ∏ i ∈ univ.erase k0, (|(z i : ℚ)| * padicNorm 2 (z i : ℚ) * padicNorm 3 (z i : ℚ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  rw [hrearr]
  have hfirst_nn : 0 ≤ |(z k0 : ℚ)| * padicNorm 2 ((Y : ℚ) / G) * padicNorm 3 (z k0 : ℚ) := by
    have := padicNorm.nonneg (p := 2) ((Y : ℚ) / G)
    have := padicNorm.nonneg (p := 3) (z k0 : ℚ)
    positivity
  calc _ ≤ (|(z k0 : ℚ)| * padicNorm 2 ((Y : ℚ) / G) * padicNorm 3 (z k0 : ℚ)) * 1 :=
        mul_le_mul_of_nonneg_left hprod_off hfirst_nn
    _ = (|(y k0 : ℚ)| * padicNorm 3 (y k0 : ℚ) * padicNorm 2 (Y : ℚ)) / rho G := by
        rw [mul_one, hzq, abs_div, padicNorm.div, padicNorm.div]
        unfold rho
        have h2G : padicNorm 2 (G : ℚ) ≠ 0 := padicNorm.ne_zero hGq
        have h3G : padicNorm 3 (G : ℚ) ≠ 0 := padicNorm.ne_zero hGq
        have haG : |(G : ℚ)| ≠ 0 := abs_ne_zero.mpr hGq
        field_simp
    _ ≤ _ := by
        have : 0 ≤ |(y k0 : ℚ)| * padicNorm 3 (y k0 : ℚ) * padicNorm 2 (Y : ℚ) := by
          have := padicNorm.nonneg (p := 2) (Y : ℚ)
          have := padicNorm.nonneg (p := 3) (y k0 : ℚ)
          positivity
        exact div_le_self this hrhoG

/-- **One Subspace step** (break-T3b §3, step 2). `y > 0`, `ρ(yᵢ) = 1` for `i ≠ k0`, and
positive integer coefficients `a`, `D` (all `≤ A`) with `∑ aᵢ yᵢ = D Y`. Let `z = y / gcd y`.
Then: (a) `log(y_{k0}/G) < Θ` for a positive common divisor `G` of the `yᵢ` (small height), or
(b) `W^{-1/(τ+1)} < |y_{k0}| |y_{k0}|₃ |Y|₂` for every `W ≥ max yᵢ` (large product), or
(c) an integer relation `c ⬝ y = 0`, `c ≠ 0`, `|cᵢ| ≤ exp(4^r (r+1)² (1 + log A))`. -/
theorem subspace_step (hS : SchmidtSubspaceEffective) (τ : ℕ) {r : ℕ}
    (y : Fin r → ℤ) (hy : ∀ i, 0 < y i) (k0 : Fin r)
    (hunit : ∀ i, i ≠ k0 → rho (y i) = 1)
    (a : Fin r → ℤ) (D : ℤ) (hD : 0 < D) (ha : ∀ i, 0 < a i)
    {A : ℝ} (hA : 1 ≤ A) (haA : ∀ i, (a i : ℝ) ≤ A) (hDA : (D : ℝ) ≤ A)
    (Y : ℤ) (hsum : ∑ i, a i * y i = D * Y) {Θ : ℝ}
    (hΘ : bigC r (r + 1) τ * (1 + Real.log A + Real.log 6) ≤ Θ) :
    (∃ G : ℤ, 0 < G ∧ (∀ i, G ∣ y i) ∧ Real.log ((y k0 : ℝ) / G) < Θ) ∨
    (∀ W : ℝ, (∀ i, (y i : ℝ) ≤ W) →
      W ^ (-(1 / ((τ : ℝ) + 1))) <
        (((|(y k0 : ℚ)| * padicNorm 3 (y k0 : ℚ) * padicNorm 2 (Y : ℚ)) : ℚ) : ℝ)) ∨
    (∃ c : Fin r → ℤ, c ≠ 0 ∧ ∑ i, c i * y i = 0 ∧
      ∀ i, (|c i| : ℝ) ≤ Real.exp (4 ^ r * (r + 1) ^ 2 * (1 + Real.log A))) := by
  classical
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨k0, mem_univ _⟩
  have : Nonempty (Fin r) := ⟨k0⟩
  obtain ⟨z, hz, hz1⟩ := Finset.extract_gcd y hne
  set G := univ.gcd y with hGdef
  have hG0 : 0 ≤ G := by
    have := Finset.normalize_gcd (s := (univ : Finset (Fin r))) (f := y)
    exact Int.nonneg_of_normalize_eq_self this
  have hGne : G ≠ 0 := by
    intro h0; have := hz k0 (mem_univ _); rw [h0, zero_mul] at this; exact (hy k0).ne' this
  have hG : 0 < G := lt_of_le_of_ne hG0 (Ne.symm hGne)
  have hyz : ∀ i, y i = G * z i := fun i => hz i (mem_univ _)
  have hzpos : ∀ i, 0 < z i := fun i => by
    have := hy i; rw [hyz i] at this; exact pos_of_mul_pos_right this hG.le
  have hzy : ∀ i, z i ≤ y i := fun i => by
    rw [hyz i]; have := hzpos i
    calc z i = 1 * z i := (one_mul _).symm
      _ ≤ G * z i := Int.mul_le_mul_of_nonneg_right hG this.le
  obtain ⟨imax, himax⟩ := exists_eq_ciSup_of_finite (f := fun j => |z j|)
  have hzle : ∀ i, |z i| ≤ ⨆ j, |z j| := fun i =>
    le_ciSup (f := fun j => |z j|) (Finite.bddAbove_range _) i
  set Hz : ℤ := ⨆ j, |z j| with hHz
  have hHz1 : 1 ≤ Hz := by
    have := hzle k0; rw [abs_of_pos (hzpos k0)] at this; have := hzpos k0; omega
  set H : ℝ := (Hz : ℝ) with hHdef
  have hH1 : 1 ≤ H := by rw [hHdef]; exact_mod_cast hHz1
  have hHpos : 0 < H := by linarith
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  set b : Fin r → ℚ := fun j => (a j : ℚ) / D with hbdef
  set forms : Finset (Fin r → ℚ) :=
    insert b (univ.image (fun i : Fin r => (Pi.single i 1 : Fin r → ℚ))) with hforms
  have hR : forms.card ≤ r + 1 := by
    calc forms.card ≤ (univ.image (fun i : Fin r => (Pi.single i 1 : Fin r → ℚ))).card + 1 :=
          card_insert_le _ _
      _ ≤ r + 1 := by
          have := card_image_le (s := (univ : Finset (Fin r)))
            (f := fun i : Fin r => (Pi.single i 1 : Fin r → ℚ))
          simp only [card_univ, Fintype.card_fin] at this; omega
  have height_le : ∀ l ∈ forms,
      Height.logHeight (Fin.cons 1 l : Fin (r + 1) → ℚ) ≤ Real.log A := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · have hfun : (Fin.cons 1 b : Fin (r + 1) → ℚ) =
          ((D : ℚ)⁻¹) • (((↑) : ℤ → ℚ) ∘ (Fin.cons D a : Fin (r + 1) → ℤ)) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [hDq]
        · simp [b, div_eq_inv_mul]
      rw [hfun, Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hDq)]
      apply logHeight_le_of_int
      · intro h0; have := congrFun h0 0; simp at this; exact hD.ne' this
      · intro j; refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.cons_zero]; rw [abs_of_pos (by exact_mod_cast hD)]; exact hDA
        · simp only [Fin.cons_succ]; rw [abs_of_pos (by exact_mod_cast ha i)]; exact haA i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hl
      have hfun : (Fin.cons 1 (Pi.single i 1 : Fin r → ℚ) : Fin (r + 1) → ℚ) =
          ((↑) : ℤ → ℚ) ∘ (Fin.cons 1 (Pi.single i 1 : Fin r → ℤ) : Fin (r + 1) → ℤ) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp
        · simp only [Fin.cons_succ, Function.comp_apply, Pi.single_apply]
          split_ifs <;> simp
      rw [hfun]
      apply logHeight_le_of_int
      · intro h0; have := congrFun h0 0; simp at this
      · intro j; refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cons_zero]; norm_num; exact hA
        · simp only [Fin.cons_succ, Pi.single_apply]
          split_ifs <;> norm_num <;> linarith
  have hbk0 : b k0 ≠ 0 := div_ne_zero (by exact_mod_cast (ha k0).ne') hDq
  have M2_ind := M2_linearIndependent k0 b hbk0
  have coord_ind := coord_linearIndependent r
  have L_mem : ∀ i, (Pi.single i 1 : Fin r → ℚ) ∈ forms := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have M2_mem : ∀ i, M2fam k0 b i ∈ forms := by
    intro i; unfold M2fam; split_ifs
    · exact Finset.mem_insert_self _ _
    · exact L_mem i
  set N : ℚ := |(y k0 : ℚ)| * padicNorm 3 (y k0 : ℚ) * padicNorm 2 (Y : ℚ) with hN
  by_cases hlarge : Θ ≤ Real.log H
  · by_cases hsmall : (N : ℝ) ≤ H ^ (-(1 / ((τ : ℝ) + 1)))
    · right; right
      have hlarge' : bigC r forms.card τ * (1 + Real.log A + Real.log 6) ≤ Real.log H := by
        refine le_trans ?_ (hΘ.trans hlarge)
        apply mul_le_mul_of_nonneg_right (bigC_mono τ le_rfl hR)
        have := Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num); linarith
      have hE := small_prod_le y z a G D Y hG hD k0 hyz hunit hsum
      have hsm : (∏ i, |((((Pi.single i 1 : Fin r → ℚ)) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z) : ℚ) : ℝ)|) /
          ((⨆ j, |z j| : ℤ) : ℝ) ^ r *
          ((∏ i, ((padicNorm 2 (M2fam k0 b i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) : ℚ) : ℝ)) *
            ∏ i, ((padicNorm 3 ((Pi.single i 1 : Fin r → ℚ) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) : ℚ) : ℝ)) ≤
          H ^ (-((r : ℝ) + 1 / ((τ : ℝ) + 1))) := by
        simp only [single_dotProduct, one_mul, Function.comp_apply]
        rw [show -((r : ℝ) + 1 / ((τ : ℝ) + 1)) = -(1 / ((τ : ℝ) + 1)) - (r : ℝ) by ring,
          Real.rpow_sub hHpos, Real.rpow_natCast, ← hHdef]
        have hHr : 0 < H ^ r := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hHr]
        refine le_trans ?_ hsmall
        have hcast : ((∏ i, |(z i : ℚ)|) *
            ((∏ i, padicNorm 2 (M2fam k0 (fun j => (a j : ℚ) / D) i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z))) *
              ∏ i, padicNorm 3 (z i : ℚ)) : ℚ) ≤ N := hE
        have := (Rat.cast_le (K := ℝ)).mpr hcast
        push_cast at this ⊢
        exact this
      obtain ⟨v, hv0, hvz, hvh⟩ := schmidt_rat_two_three hS forms rfl height_le
        (fun i => Pi.single i 1) (M2fam k0 b) (fun i => Pi.single i 1)
        L_mem M2_mem L_mem coord_ind M2_ind coord_ind τ hz1 le_rfl hsm
        (by unfold bigC at hlarge'; exact hlarge')
      obtain ⟨c, hc1, q, hq, hcq⟩ := exists_primitive hv0
      have hlh : Height.logHeight (((↑) : ℤ → ℚ) ∘ c) = Height.logHeight v := by
        rw [hcq, Height.logHeight_smul_eq_logHeight _ hq]
      rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hc1] at hlh
      have hc0 : c ≠ 0 := by
        intro h0
        have : ∀ j ∈ (univ : Finset (Fin r)), c j = 0 := fun j _ => by rw [h0]; rfl
        rw [Finset.gcd_eq_zero_iff.mpr this] at hc1
        exact zero_ne_one hc1
      refine ⟨c, hc0, ?_, fun i => ?_⟩
      · have hq0 : (∑ i, (c i : ℚ) * z i) = 0 := by
          have : (((↑) : ℤ → ℚ) ∘ c) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z) = 0 := by
            rw [hcq, smul_dotProduct, hvz, smul_zero]
          simpa [dotProduct] using this
        have hz0 : ∑ i, c i * z i = 0 := by exact_mod_cast hq0
        calc ∑ i, c i * y i = G * ∑ i, c i * z i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hyz i]; ring
          _ = 0 := by rw [hz0, mul_zero]
      · have h1 : (|c i| : ℤ) ≤ ⨆ j, |c j| :=
          le_ciSup (f := fun j => |c j|) (Finite.bddAbove_range _) i
        have h1' : (|(c i : ℝ)|) ≤ ((⨆ j, |c j| : ℤ) : ℝ) := by
          have := (Int.cast_le (R := ℝ)).mpr h1; rw [Int.cast_abs] at this; exact this
        calc (|(c i : ℝ)|) ≤ ((⨆ j, |c j| : ℤ) : ℝ) := h1'
          _ ≤ Real.exp (Real.log ((⨆ j, |c j| : ℤ) : ℝ)) := Real.le_exp_log _
          _ ≤ _ := by
              apply Real.exp_le_exp.mpr
              rw [hlh]; exact hvh
    · right; left
      intro W hW
      push Not at hsmall
      have hHW : H ≤ W := by
        have h1 : Hz = z imax := by rw [← himax, abs_of_pos (hzpos imax)]
        rw [hHdef, h1]
        exact le_trans (by exact_mod_cast hzy imax) (hW imax)
      have hneg : -(1 / ((τ : ℝ) + 1)) ≤ 0 := by
        have : (0 : ℝ) ≤ 1 / ((τ : ℝ) + 1) := by positivity
        linarith
      exact lt_of_le_of_lt (Real.rpow_le_rpow_of_nonpos hHpos hHW hneg) hsmall
  · left
    push Not at hlarge
    refine ⟨G, hG, fun i => ⟨z i, hyz i⟩, ?_⟩
    have hGr : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
    have h1 : (y k0 : ℝ) / G = z k0 := by
      rw [hyz k0]; push_cast; field_simp
    rw [h1]
    refine lt_of_le_of_lt ?_ hlarge
    apply Real.log_le_log (by exact_mod_cast hzpos k0)
    have := hzle k0
    rw [abs_of_pos (hzpos k0)] at this
    rw [hHdef]; exact_mod_cast this

/-! ## Part 3. L5 with integer numerators -/

/-- **L5, integer form.** Positive `a/D` on `J ∋ i₀` with `∑_J a y = D Y`, and an integer relation
`∑_J c y = 0`, `c ≢ 0` on `J`. Then there are `J' ⊊ J` containing `i₀` and positive integers
`a'`, `D'` with `∑_{J'} a' y = D' Y`, `a' ≤ 2AC` and `D' ≤ AC` (where `a, D ≤ A`, `|c| ≤ C`). -/
theorem elim_int {ι : Type*} [DecidableEq ι] (J : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ J)
    (y a c : ι → ℤ) (D Y : ℤ) (hD : 0 < D) (hy : ∀ j ∈ J, 0 < y j) (ha : ∀ j ∈ J, 0 < a j)
    (hc : ∑ j ∈ J, c j * y j = 0) (hc0 : ∃ j ∈ J, c j ≠ 0)
    (hsum : ∑ j ∈ J, a j * y j = D * Y)
    {A C : ℝ} (haA : ∀ j ∈ J, (a j : ℝ) ≤ A) (hDA : (D : ℝ) ≤ A)
    (hcC : ∀ j ∈ J, (|c j| : ℝ) ≤ C) :
    ∃ (J' : Finset ι) (a' : ι → ℤ) (D' : ℤ), J' ⊆ J ∧ i₀ ∈ J' ∧ J'.card < J.card ∧ 0 < D' ∧
      (∀ j ∈ J', 0 < a' j) ∧ (∀ j ∈ J', (a' j : ℝ) ≤ 2 * A * C) ∧ (D' : ℝ) ≤ A * C ∧
      ∑ j ∈ J', a' j * y j = D' * Y := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨j₁, hj₁, -, hcj₁, hnn, hz, hi, -⟩ := elim_positive J i₀ (fun j => (y j : ℝ))
    (fun j => (a j : ℝ) / D) (fun j => (c j : ℝ))
    (fun j hj => by exact_mod_cast hy j hj)
    (fun j hj => div_pos (by exact_mod_cast ha j hj) hDr)
    (by exact_mod_cast hc)
    (by obtain ⟨j, hj, h⟩ := hc0; exact ⟨j, hj, by exact_mod_cast h⟩)
  have hcj : c j₁ ≠ 0 := by exact_mod_cast hcj₁
  set σ : ℤ := if 0 < c j₁ then 1 else -1 with hσ
  have hσc : σ * c j₁ = |c j₁| := by
    rw [hσ]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hcj)]; ring
  have hσabs : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  set a' : ι → ℤ := fun j => σ * (a j * c j₁ - a j₁ * c j) with ha'
  set D' : ℤ := σ * c j₁ * D with hD'
  have hD'pos : 0 < D' := by
    rw [hD', hσc]; exact mul_pos (abs_pos.mpr hcj) hD
  have hD'r : (0 : ℝ) < D' := by exact_mod_cast hD'pos
  have hid : ∀ j, (a' j : ℝ) = (D' : ℝ) * ((a j : ℝ) / D - (a j₁ : ℝ) / D / c j₁ * c j) := by
    intro j
    simp only [ha', hD']
    push_cast
    field_simp
  have ha'nn : ∀ j ∈ J, 0 ≤ a' j := fun j hj => by
    have : (0 : ℝ) ≤ a' j := by rw [hid]; exact mul_nonneg hD'r.le (hnn j hj)
    exact_mod_cast this
  have ha'j₁ : a' j₁ = 0 := by
    have : (a' j₁ : ℝ) = 0 := by rw [hid, hz, mul_zero]
    exact_mod_cast this
  have ha'i₀ : 0 < a' i₀ := by
    have h1 : (0 : ℝ) < (a i₀ : ℝ) / D := div_pos (by exact_mod_cast ha i₀ hi₀) hDr
    have : (0 : ℝ) < a' i₀ := by rw [hid]; exact mul_pos hD'r (lt_of_lt_of_le h1 hi)
    exact_mod_cast this
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hcC j₁ hj₁)
  have hA : 0 ≤ A := le_trans hDr.le hDA
  refine ⟨J.filter (fun j => a' j ≠ 0), a', D', Finset.filter_subset _ _, ?_, ?_, hD'pos,
    fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
  · simp only [Finset.mem_filter]; exact ⟨hi₀, ha'i₀.ne'⟩
  · apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h hj₁
    simp only [Finset.mem_filter] at this
    exact this.2 ha'j₁
  · simp only [Finset.mem_filter] at hj
    exact lt_of_le_of_ne (ha'nn j hj.1) (Ne.symm hj.2)
  · simp only [Finset.mem_filter] at hj
    have hjJ := hj.1
    have h1 : (a' j : ℝ) ≤ |(a' j : ℝ)| := le_abs_self _
    have h2 : |(a' j : ℝ)| = |((a j * c j₁ - a j₁ * c j : ℤ) : ℝ)| := by
      simp only [ha']; push_cast; rw [abs_mul]
      have : |(σ : ℝ)| = 1 := by exact_mod_cast hσabs
      rw [this, one_mul]
    have h3 : |((a j * c j₁ - a j₁ * c j : ℤ) : ℝ)| ≤ A * C + A * C := by
      push_cast
      calc |(a j : ℝ) * c j₁ - a j₁ * c j| ≤ |(a j : ℝ) * c j₁| + |(a j₁ : ℝ) * c j| :=
            abs_sub _ _
        _ = |(a j : ℝ)| * |(c j₁ : ℝ)| + |(a j₁ : ℝ)| * |(c j : ℝ)| := by
            rw [abs_mul, abs_mul]
        _ ≤ A * C + A * C := by
            have e1 : |(a j : ℝ)| ≤ A := by
              rw [abs_of_pos (by exact_mod_cast ha j hjJ)]; exact haA j hjJ
            have e2 : |(a j₁ : ℝ)| ≤ A := by
              rw [abs_of_pos (by exact_mod_cast ha j₁ hj₁)]; exact haA j₁ hj₁
            have e3 : |(c j₁ : ℝ)| ≤ C := by exact_mod_cast hcC j₁ hj₁
            have e4 : |(c j : ℝ)| ≤ C := by exact_mod_cast hcC j hjJ
            gcongr
    linarith
  · have : (D' : ℝ) = |(c j₁ : ℝ)| * D := by
      rw [hD', hσc]; push_cast; ring
    rw [this, mul_comm A]
    have e3 : |(c j₁ : ℝ)| ≤ C := by exact_mod_cast hcC j₁ hj₁
    exact mul_le_mul e3 hDA hDr.le hC
  · rw [Finset.sum_filter_of_ne (p := fun j => a' j ≠ 0)
      (fun j _ h h0 => h (by rw [h0, zero_mul]))]
    calc ∑ j ∈ J, a' j * y j =
          σ * (c j₁ * ∑ j ∈ J, a j * y j - a j₁ * ∑ j ∈ J, c j * y j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [ha']; ring
      _ = D' * Y := by rw [hsum, hc, hD']; ring

/-! ## Part 4. The Collatz vector -/

/-- The even positions among `x₀, …, x_{t−1}` (`x₀ = m`). -/
def evens (m t : ℕ) : Finset ℕ := (range t).filter (fun i => T^[i] (m : ℤ) % 2 = 0)

/-- The index set `{0} ∪ {i + 1 : i even position}`. -/
def J0 (m t : ℕ) : Finset ℕ := insert 0 ((evens m t).map ⟨Nat.succ, Nat.succ_injective⟩)

/-- `y₀ = 3^{a}(m+1)`, `y_{i+1} = 2^i 3^{a − a_i}` (`a_i = oddCount` before time `i`). -/
def yv (m t : ℕ) (j : ℕ) : ℤ :=
  if j = 0 then 3 ^ oddCount T m t * ((m : ℤ) + 1)
  else 2 ^ (j - 1) * 3 ^ (oddCount T m t - oddCount T m (j - 1))

theorem zero_notMem_map (m t : ℕ) : 0 ∉ (evens m t).map ⟨Nat.succ, Nat.succ_injective⟩ := by
  simp

theorem mem_J0 {m t j : ℕ} (hj : j ∈ J0 m t) (h0 : j ≠ 0) : j - 1 ∈ evens m t := by
  simp only [J0, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hj
  rcases hj with h | ⟨i, hi, rfl⟩
  · exact absurd h h0
  · simpa using hi

/-- `∑_{J0} y = 2^t (x_t + 1)` (the identity `two_pow_mul_iterate_add_one`). -/
theorem sum_yv (m t : ℕ) :
    ∑ j ∈ J0 m t, yv m t j = 2 ^ t * (T^[t] (m : ℤ) + 1) := by
  rw [two_pow_mul_iterate_add_one, J0, Finset.sum_insert (zero_notMem_map m t), Finset.sum_map]
  simp only [yv, ↓reduceIte, Function.Embedding.coeFn_mk, Nat.succ_ne_zero,
    Nat.succ_sub_one]
  rfl

theorem card_J0 (m t : ℕ) : (J0 m t).card = evenCount T m t + 1 := by
  rw [J0, Finset.card_insert_of_notMem (zero_notMem_map m t), Finset.card_map]; rfl

theorem yv_pos (m t j : ℕ) : 0 < yv m t j := by
  unfold yv; split_ifs <;> positivity

theorem rho_yv {m t j : ℕ} (h0 : j ≠ 0) : rho (yv m t j : ℚ) = 1 := by
  simp only [yv, h0, ↓reduceIte]; push_cast; exact rho_two_pow_mul_three_pow _ _

theorem oddCount_le (f : ℤ → ℤ) (x : ℤ) (t : ℕ) : oddCount f x t ≤ t := by
  unfold oddCount; exact (card_filter_le _ _).trans (by simp)

theorem oddCount_add_evenCount (f : ℤ → ℤ) (x : ℤ) (t : ℕ) :
    oddCount f x t + evenCount f x t = t := by
  induction t with
  | zero => simp [oddCount, evenCount]
  | succ t ih =>
    rw [oddCount_succ, evenCount_succ]
    rcases T_mod (f^[t] x) with h | h
    · simp only [h]; norm_num; omega
    · simp only [h]; norm_num; omega

theorem evenCount_mono (f : ℤ → ℤ) (x : ℤ) {i t : ℕ} (h : i ≤ t) :
    evenCount f x i ≤ evenCount f x t := by
  unfold evenCount
  exact card_le_card (filter_subset_filter _ (range_subset_range.mpr h))

/-- Entries are `≤ 6^t` when `m + 1 ≤ 2^t`. -/
theorem yv_le {m t j : ℕ} (hm : (m : ℤ) + 1 ≤ 2 ^ t) (hj : j ∈ J0 m t) : yv m t j ≤ 6 ^ t := by
  have ha := oddCount_le T m t
  have h3 : (3 : ℤ) ^ oddCount T m t ≤ 3 ^ t := pow_le_pow_right₀ (by norm_num) ha
  have h6 : (6 : ℤ) ^ t = 3 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  unfold yv
  split_ifs with h0
  · rw [h6]
    exact mul_le_mul h3 hm (by positivity) (by positivity)
  · have hi := mem_J0 hj h0
    simp only [evens, Finset.mem_filter, Finset.mem_range] at hi
    have h2 : (2 : ℤ) ^ (j - 1) ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3' : (3 : ℤ) ^ (oddCount T m t - oddCount T m (j - 1)) ≤ 3 ^ t :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h6, mul_comm ((3 : ℤ) ^ t)]
    exact mul_le_mul h2 h3' (by positivity) (by positivity)

/-- **The product bound.** `|y₀| |y₀|₃ |2^t (x_t+1)|₂ ≤ (m+1)/2^t`. -/
theorem prod_bound (m t : ℕ) :
    |(yv m t 0 : ℚ)| * padicNorm 3 (yv m t 0 : ℚ) *
        padicNorm 2 ((2 ^ t * (T^[t] (m : ℤ) + 1) : ℤ) : ℚ) ≤ ((m : ℚ) + 1) / 2 ^ t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 := padicNorm_pow_mul 3 (oddCount T m t) ((m : ℚ) + 1)
  have h2 := padicNorm_pow_mul 2 t ((T^[t] (m : ℤ) : ℚ) + 1)
  have hm3 : padicNorm 3 ((m : ℚ) + 1) ≤ 1 := by
    have := padicNorm.of_int (p := 3) ((m : ℤ) + 1); push_cast at this; exact this
  have hx2 : padicNorm 2 ((T^[t] (m : ℤ) : ℚ) + 1) ≤ 1 := by
    have := padicNorm.of_int (p := 2) (T^[t] (m : ℤ) + 1); push_cast at this; exact this
  simp only [yv, ↓reduceIte]
  push_cast at h3 h2 ⊢
  rw [h3, h2, abs_of_pos (by positivity)]
  have hn2 := padicNorm.nonneg (p := 2) ((T^[t] (m : ℤ) : ℚ) + 1)
  have hn3 := padicNorm.nonneg (p := 3) ((m : ℚ) + 1)
  have hp3 : (0 : ℚ) < 3 ^ oddCount T m t := by positivity
  have hp2 : (0 : ℚ) < 2 ^ t := by positivity
  have hm0 : (0 : ℚ) ≤ (m : ℚ) + 1 := by positivity
  rw [div_eq_mul_inv]
  calc 3 ^ oddCount T m t * ((m : ℚ) + 1) *
        ((3 ^ oddCount T m t)⁻¹ * padicNorm 3 ((m : ℚ) + 1)) *
        ((2 ^ t)⁻¹ * padicNorm 2 ((T^[t] (m : ℤ) : ℚ) + 1)) =
        ((m : ℚ) + 1) * padicNorm 3 ((m : ℚ) + 1) *
          ((2 ^ t)⁻¹ * padicNorm 2 ((T^[t] (m : ℤ) : ℚ) + 1)) := by
          field_simp
    _ ≤ ((m : ℚ) + 1) * 1 * ((2 ^ t)⁻¹ * 1) := by gcongr
    _ = _ := by ring

/-- **L4.** If `G > 0` divides `y₀` and some `y_j` (`j ∈ J0`, `j ≠ 0`), and the number of even
steps is `≤ e`, then `m + 1 ≤ 2^e · (y₀ / G)`. -/
theorem m_le_of_dvd {m t e j : ℕ} (he : evenCount T m t ≤ e) (hj : j ∈ J0 m t) (h0 : j ≠ 0)
    {G : ℤ} (hG : 0 < G) (hG0 : G ∣ yv m t 0) (hGj : G ∣ yv m t j) :
    ((m : ℝ) + 1) ≤ 2 ^ e * ((yv m t 0 : ℝ) / G) := by
  obtain ⟨Z, hZ⟩ := hG0
  have hi := mem_J0 hj h0
  simp only [evens, Finset.mem_filter, Finset.mem_range] at hi
  set i := j - 1
  set a := oddCount T m t
  set ai := oddCount T m i
  have hai : ai ≤ a := oddCount_mono T m hi.1.le
  have hsplit := oddCount_add_evenCount T m i
  have hev : evenCount T m i ≤ e := (evenCount_mono T m hi.1.le).trans he
  have hGle : G ≤ 2 ^ i * 3 ^ (a - ai) := by
    have := Int.le_of_dvd (yv_pos m t j) hGj
    simpa [yv, h0] using this
  have hy0 : (3 : ℤ) ^ a * ((m : ℤ) + 1) = G * Z := by simpa [yv] using hZ
  have hZpos : 0 < Z := by
    have : 0 < G * Z := by rw [← hy0]; positivity
    exact pos_of_mul_pos_right this hG.le
  -- 3^a (m+1) ≤ 2^i 3^{a - ai} Z
  have h1 : (3 : ℤ) ^ a * ((m : ℤ) + 1) ≤ 2 ^ i * 3 ^ (a - ai) * Z := by
    rw [hy0]; exact Int.mul_le_mul_of_nonneg_right hGle hZpos.le
  have h3a : (3 : ℤ) ^ a = 3 ^ (a - ai) * 3 ^ ai := by rw [← pow_add]; congr 1; omega
  have h2i : (2 : ℤ) ^ i ≤ 2 ^ e * 3 ^ ai := by
    have : (2 : ℤ) ^ i = 2 ^ evenCount T m i * 2 ^ ai := by rw [← pow_add]; congr 1; omega
    rw [this]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hev)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
  have h4 : (3 : ℤ) ^ ai * ((m : ℤ) + 1) ≤ 3 ^ ai * (2 ^ e * Z) := by
    have h5 : (3 : ℤ) ^ (a - ai) * (3 ^ ai * ((m : ℤ) + 1)) ≤
        (3 : ℤ) ^ (a - ai) * (2 ^ i * Z) := by
      calc (3 : ℤ) ^ (a - ai) * (3 ^ ai * ((m : ℤ) + 1)) = 3 ^ a * ((m : ℤ) + 1) := by
            rw [h3a]; ring
        _ ≤ 2 ^ i * 3 ^ (a - ai) * Z := h1
        _ = _ := by ring
    have h6 := le_of_mul_le_mul_left h5 (by positivity)
    calc (3 : ℤ) ^ ai * ((m : ℤ) + 1) ≤ 2 ^ i * Z := h6
      _ ≤ (2 ^ e * 3 ^ ai) * Z := Int.mul_le_mul_of_nonneg_right h2i hZpos.le
      _ = _ := by ring
  have h7 : (m : ℤ) + 1 ≤ 2 ^ e * Z := le_of_mul_le_mul_left h4 (by positivity)
  have hGr : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  have : (yv m t 0 : ℝ) / G = Z := by rw [hZ]; push_cast; field_simp
  rw [this]
  exact_mod_cast h7

/-! ## Part 5. The descent and Theorem E -/

/-- `P(e, r) = ∏_{s = r+1}^{e+1} (4^s (s+1)² + 2)`: the bound for `1 + η` while `|J| = r`. -/
noncomputable def Pfac (e r : ℕ) : ℝ :=
  ∏ s ∈ Ico (r + 1) (e + 2), ((4 : ℝ) ^ s * ((s : ℝ) + 1) ^ 2 + 2)

/-- `η*(e) = ∏_{s=2}^{e+1} (4^s (s+1)² + 2) − 1` (break-T3b §3). -/
noncomputable def etaStar (e : ℕ) : ℝ := Pfac e 1 - 1

/-- `Θ(e, τ) = 2^{E(e,τ)} (1 + η*(e) + log 6)`, `E = (32(e+2))^{3e+40}(τ+1)^4(⌊log₂(2(τ+1))⌋+1)^3`. -/
noncomputable def ThetaE (e τ : ℕ) : ℝ := bigC (e + 1) (e + 2) τ * (1 + etaStar e + Real.log 6)

theorem Pfac_one_le (e r : ℕ) : 1 ≤ Pfac e r := by
  unfold Pfac
  calc (1 : ℝ) = ∏ s ∈ Ico (r + 1) (e + 2), (1 : ℝ) := by simp
    _ ≤ _ := le_of_eq_of_le (by simp) (Finset.one_le_prod₀ (fun s _ => by
        have : (0 : ℝ) ≤ 4 ^ s * ((s : ℝ) + 1) ^ 2 := by positivity
        linarith))

theorem Pfac_pred {e r : ℕ} (hr : 1 ≤ r) (hre : r ≤ e + 1) :
    Pfac e (r - 1) = ((4 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 + 2) * Pfac e r := by
  unfold Pfac
  rw [show r - 1 + 1 = r by omega, Finset.prod_eq_prod_Ico_succ_bot (by omega)]

theorem Pfac_succ_le (e r : ℕ) : Pfac e (r + 1) ≤ Pfac e r := by
  by_cases h : r + 1 ≤ e + 1
  · have := Pfac_pred (e := e) (r := r + 1) (by omega) h
    rw [show r + 1 - 1 = r by omega] at this
    rw [this]
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (r + 1) * (((r + 1 : ℕ) : ℝ) + 1) ^ 2 + 2 := by
      have : (0 : ℝ) ≤ 4 ^ (r + 1) * (((r + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
      linarith
    have h2 := Pfac_one_le e (r + 1)
    nlinarith
  · unfold Pfac
    rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]

theorem Pfac_anti (e : ℕ) {r r' : ℕ} (h : r ≤ r') : Pfac e r' ≤ Pfac e r := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (Pfac_succ_le e _).trans ih

theorem etaStar_nonneg (e : ℕ) : 0 ≤ etaStar e := by
  unfold etaStar; linarith [Pfac_one_le e 1]

/-- The three outcomes of Theorem E. -/
def Outcome (e τ m t : ℕ) : Prop :=
  (2 : ℝ) ^ t < ((m : ℝ) + 1) * (6 : ℝ) ^ ((t : ℝ) / ((τ : ℝ) + 1)) ∨
  (2 : ℝ) ^ t ≤ Real.exp (etaStar e) * ((m : ℝ) + 1) ∨
  ((m : ℝ) + 1) < 2 ^ e * Real.exp (ThetaE e τ)

/-- **The descent** (break-T3b §3): the invariant is carried by strong induction on `|J|`. -/
theorem descent (hS : SchmidtSubspaceEffective) (e τ m t : ℕ) (he : evenCount T m t ≤ e)
    (hm : (m : ℤ) + 1 ≤ 2 ^ t) :
    ∀ n, ∀ (J : Finset ℕ) (a : ℕ → ℤ) (D : ℤ) (A : ℝ), J.card = n → J ⊆ J0 m t → 0 ∈ J →
      0 < D → (∀ j ∈ J, 0 < a j) → 1 ≤ A → (∀ j ∈ J, (a j : ℝ) ≤ A) → (D : ℝ) ≤ A →
      ∑ j ∈ J, a j * yv m t j = D * (2 ^ t * (T^[t] (m : ℤ) + 1)) →
      1 + Real.log A ≤ Pfac e n → Outcome e τ m t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J a D A hcard hsub h0 hD ha hA haA hDA hsum hP
  set Y : ℤ := 2 ^ t * (T^[t] (m : ℤ) + 1) with hY
  have hJle : J.card ≤ e + 1 := by
    have := card_le_card hsub; rw [card_J0] at this; omega
  have hn1 : 1 ≤ n := by rw [← hcard]; exact Finset.card_pos.mpr ⟨0, h0⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- `J = {0}`: case (ii)
    right; left
    have hJ : J = {0} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : J.card = 1)
      rw [hx] at h0 ⊢; rw [Finset.mem_singleton.mp h0]
    rw [hJ, Finset.sum_singleton] at hsum
    have ha0 := ha 0 (by rw [hJ]; exact Finset.mem_singleton_self _)
    have haA0 := haA 0 (by rw [hJ]; exact Finset.mem_singleton_self _)
    have hdvd : (2 : ℤ) ^ t ∣ 3 ^ oddCount T m t * (a 0 * ((m : ℤ) + 1)) :=
      ⟨D * (T^[t] (m : ℤ) + 1), by rw [show (3 : ℤ) ^ oddCount T m t * (a 0 * ((m : ℤ) + 1)) =
        a 0 * yv m t 0 by simp [yv]; ring, hsum]; ring⟩
    have hcop : IsCoprime ((2 : ℤ) ^ t) (3 ^ oddCount T m t) :=
      IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
    have h2 := hcop.dvd_of_dvd_mul_left hdvd
    have hle : (2 : ℤ) ^ t ≤ a 0 * ((m : ℤ) + 1) := Int.le_of_dvd (by positivity) h2
    have hle' : (2 : ℝ) ^ t ≤ (a 0 : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hle
    have hP1 : Real.log A ≤ etaStar e := by
      unfold etaStar; rw [show n = 1 by omega] at hP; linarith
    have hAexp : A ≤ Real.exp (etaStar e) :=
      (Real.le_exp_log A).trans (Real.exp_le_exp.mpr hP1)
    calc (2 : ℝ) ^ t ≤ (a 0 : ℝ) * ((m : ℝ) + 1) := hle'
      _ ≤ A * ((m : ℝ) + 1) := by gcongr
      _ ≤ _ := by gcongr
  · -- `|J| = r ≥ 2`: one Subspace step
    subst hcard
    set r := J.card with hr
    set φ : Fin r ≃ J := J.equivFin.symm with hφ
    set yf : Fin r → ℤ := fun i => yv m t (φ i) with hyf
    set af : Fin r → ℤ := fun i => a (φ i) with haf
    set k0 : Fin r := φ.symm ⟨0, h0⟩ with hk0
    have hφk0 : (φ k0 : ℕ) = 0 := by rw [hk0, Equiv.apply_symm_apply]
    have hunit : ∀ i, i ≠ k0 → rho (yf i) = 1 := by
      intro i hi
      apply rho_yv
      intro h
      apply hi
      rw [hk0, Equiv.eq_symm_apply]
      exact Subtype.ext h
    have hsumf : ∑ i, af i * yf i = D * Y := by
      rw [← hsum, ← Finset.sum_coe_sort J]
      exact Equiv.sum_comp φ (fun x : J => a x * yv m t x)
    have hlogA : Real.log A ≤ etaStar e := by
      unfold etaStar; have := Pfac_anti e (show 1 ≤ r by omega); linarith
    have hΘ : bigC r (r + 1) τ * (1 + Real.log A + Real.log 6) ≤ ThetaE e τ := by
      unfold ThetaE
      have h6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
      have hl0 : 0 ≤ Real.log A := Real.log_nonneg hA
      apply mul_le_mul (bigC_mono (r := r) (R := r + 1) (r' := e + 1) (R' := e + 2) τ
        (by omega) (by omega)) (by linarith) (by linarith) (bigC_pos _ _ _).le
    rcases subspace_step hS τ yf (fun i => yv_pos m t _) k0 hunit af D hD
        (fun i => ha _ (φ i).2) hA (fun i => haA _ (φ i).2) hDA Y hsumf hΘ with
      ⟨G, hG, hdvd, hlog⟩ | hbig | ⟨cf, hcf0, hcf, hcfC⟩
    · -- small height: case (iii)
      right; right
      obtain ⟨j, hj, hj0⟩ := Finset.exists_mem_ne (show 1 < J.card by omega) 0
      have hG0 : G ∣ yv m t 0 := by
        have := hdvd k0; simp only [yf, hφk0] at this; exact this
      have hGj : G ∣ yv m t j := by
        have := hdvd (φ.symm ⟨j, hj⟩); simp only [yf, Equiv.apply_symm_apply] at this
        exact this
      have hL4 := m_le_of_dvd he (hsub hj) hj0 hG hG0 hGj
      have hy0 : (yf k0 : ℝ) = yv m t 0 := by simp only [yf, hφk0]
      rw [hy0] at hlog
      have hpos : 0 < (yv m t 0 : ℝ) / G := div_pos (by exact_mod_cast yv_pos m t 0)
        (by exact_mod_cast hG)
      have hlt : (yv m t 0 : ℝ) / G < Real.exp (ThetaE e τ) :=
        (Real.log_lt_iff_lt_exp hpos).mp hlog
      calc ((m : ℝ) + 1) ≤ 2 ^ e * ((yv m t 0 : ℝ) / G) := hL4
        _ < 2 ^ e * Real.exp (ThetaE e τ) := by gcongr
    · -- large product: case (i)
      left
      have hW : ∀ i, (yf i : ℝ) ≤ (6 : ℝ) ^ t := fun i => by
        have := yv_le hm (hsub (φ i).2); exact_mod_cast this
      have h1 := hbig _ hW
      have hy0 : yf k0 = yv m t 0 := by simp only [yf, hφk0]
      rw [hy0] at h1
      have hN := prod_bound m t
      rw [← hY] at hN
      have hN' : ((((|(yv m t 0 : ℚ)| * padicNorm 3 (yv m t 0 : ℚ) * padicNorm 2 (Y : ℚ)) : ℚ))
          : ℝ) ≤ ((m : ℝ) + 1) / 2 ^ t := by
        have := (Rat.cast_le (K := ℝ)).mpr hN; push_cast at this ⊢; exact this
      have h2 := lt_of_lt_of_le h1 hN'
      have hτ : (0 : ℝ) < (τ : ℝ) + 1 := by positivity
      have h6 : ((6 : ℝ) ^ t) ^ (-(1 / ((τ : ℝ) + 1))) =
          ((6 : ℝ) ^ ((t : ℝ) / ((τ : ℝ) + 1)))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [h6] at h2
      have hp : (0 : ℝ) < (6 : ℝ) ^ ((t : ℝ) / ((τ : ℝ) + 1)) := by positivity
      have h2t : (0 : ℝ) < 2 ^ t := by positivity
      rw [inv_lt_iff_one_lt_mul₀ hp, div_mul_eq_mul_div, one_lt_div h2t] at h2
      exact h2
    · -- a relation: eliminate and recurse
      classical
      set C : ℝ := Real.exp (4 ^ r * ((r : ℝ) + 1) ^ 2 * (1 + Real.log A)) with hC
      set c : ℕ → ℤ := fun j => if h : j ∈ J then cf (φ.symm ⟨j, h⟩) else 0 with hc
      have hcφ : ∀ i, c (φ i) = cf i := fun i => by
        simp only [hc, (φ i).2, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply]
      have hcsum : ∑ j ∈ J, c j * yv m t j = 0 := by
        rw [← hcf, ← Finset.sum_coe_sort J, ← Equiv.sum_comp φ (fun x : J => c x * yv m t x)]
        exact Finset.sum_congr rfl fun i _ => by rw [hcφ]
      have hc0 : ∃ j ∈ J, c j ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hcf0
        exact ⟨φ i, (φ i).2, by rw [hcφ]; exact hi⟩
      have hcC : ∀ j ∈ J, (|c j| : ℝ) ≤ C := by
        intro j hj
        have : c j = cf (φ.symm ⟨j, hj⟩) := by simp only [hc, hj, dite_true]
        rw [this]; exact hcfC _
      obtain ⟨J', a', D', hJ'J, h0', hcard', hD', ha', ha'A, hD'A, hsum'⟩ :=
        elim_int J 0 h0 (yv m t) a c D Y hD (fun j _ => yv_pos m t j) ha hcsum hc0 hsum
          haA hDA hcC
      have hC1 : 1 ≤ C := Real.one_le_exp (by
        have := Real.log_nonneg hA; positivity)
      have hA' : 1 ≤ 2 * A * C := by nlinarith
      refine ih J'.card (by omega) J' a' D' (2 * A * C) rfl (hJ'J.trans hsub) h0' hD' ha' hA'
        ha'A (by nlinarith) hsum' ?_
      -- the height bound
      have hK : (0 : ℝ) ≤ 4 ^ r * ((r : ℝ) + 1) ^ 2 := by positivity
      have hlogA0 := Real.log_nonneg hA
      have hlog : Real.log (2 * A * C) =
          Real.log 2 + Real.log A + 4 ^ r * ((r : ℝ) + 1) ^ 2 * (1 + Real.log A) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
          (by positivity), hC, Real.log_exp]
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; norm_num at this; linarith
      have hstep : 1 + Real.log (2 * A * C) ≤
          (1 + Real.log A) * (4 ^ r * ((r : ℝ) + 1) ^ 2 + 2) := by
        rw [hlog]; nlinarith
      have hpred := Pfac_pred (e := e) (r := r) (by omega) hJle
      have hanti := Pfac_anti e (show J'.card ≤ r - 1 by omega)
      have hK2 : (0 : ℝ) ≤ 4 ^ r * ((r : ℝ) + 1) ^ 2 + 2 := by positivity
      calc 1 + Real.log (2 * A * C) ≤ (1 + Real.log A) * (4 ^ r * ((r : ℝ) + 1) ^ 2 + 2) :=
            hstep
        _ ≤ Pfac e r * (4 ^ r * ((r : ℝ) + 1) ^ 2 + 2) := by gcongr
        _ = Pfac e (r - 1) := by rw [hpred]; ring
        _ ≤ Pfac e J'.card := hanti

/-- **Theorem E** (break-T3b §3), conditional on `SchmidtSubspaceEffective`. Let `e, τ ≥ 0`
and let `m ≥ 0` have at most `e` even values among `x₀, …, x_{t−1}`. Then
(i) `2^t < (m+1)·6^{t/(τ+1)}`, i.e. `log₂(m+1) > t(1 − (θ+1)/(τ+1))`; or
(ii) `2^t ≤ e^{η*(e)}(m+1)`; or
(iii) `m + 1 < 2^e e^{Θ(e,τ)}`. -/
theorem theoremE (hS : SchmidtSubspaceEffective) (e τ m t : ℕ) (he : evenCount T m t ≤ e) :
    Outcome e τ m t := by
  by_cases hm : (m : ℤ) + 1 ≤ 2 ^ t
  · refine descent hS e τ m t he hm _ (J0 m t) (fun _ => 1) 1 1 rfl (subset_refl _)
      (Finset.mem_insert_self _ _) one_pos (fun _ _ => one_pos) le_rfl
      (fun _ _ => by norm_num) (by norm_num) ?_ ?_
    · simp only [one_mul]; exact sum_yv m t
    · rw [Real.log_one, add_zero]; exact Pfac_one_le _ _
  · right; left
    push Not at hm
    have h1 : (2 : ℝ) ^ t < (m : ℝ) + 1 := by exact_mod_cast hm
    have h2 : 1 ≤ Real.exp (etaStar e) := Real.one_le_exp (etaStar_nonneg e)
    nlinarith

/-- `T₀(e, τ) = θ^{e+1} (e + Θ(e,τ)/log 2 + 1)/(θ − 1)`. -/
noncomputable def T0 (e τ : ℕ) : ℝ :=
  θ ^ (e + 1) * (e + ThetaE e τ / Real.log 2 + 1) / (θ - 1)

theorem θ_lt_two : θ < 2 := by
  unfold θ
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

theorem logb_six : Real.logb 2 6 = 1 + θ := by
  unfold θ
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num)]

/-- **Theorem E, large `t`.** For `t > T₀(e, τ)`, every `m` with at most `e` even values among
its first `t` iterates satisfies `log₂(m+1) > t (1 − (θ+1)/(τ+1))`. -/
theorem theoremE_large (hS : SchmidtSubspaceEffective) (e τ m t : ℕ)
    (he : evenCount T m t ≤ e) (ht : T0 e τ < t) :
    (t : ℝ) * (1 - (θ + 1) / ((τ : ℝ) + 1)) < Real.logb 2 ((m : ℝ) + 1) := by
  have hθ := one_lt_θ
  have hθ2 := θ_lt_two
  have hτ : (0 : ℝ) < (τ : ℝ) + 1 := by positivity
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη := etaStar_nonneg e
  have hΘ : ((τ : ℝ) + 1) * (1 + etaStar e) ≤ ThetaE e τ := by
    unfold ThetaE
    have := le_bigC (e + 1) (e + 2) τ
    have h6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    exact mul_le_mul this (by linarith) (by linarith) (bigC_pos _ _ _).le
  have hpow : 1 ≤ θ ^ (e + 1) := one_le_pow₀ hθ.le
  have hT0 : ThetaE e τ / Real.log 2 ≤ T0 e τ := by
    unfold T0
    rw [le_div_iff₀ (by linarith)]
    have hΘ0 : 0 ≤ ThetaE e τ / Real.log 2 := by
      apply div_nonneg _ hl2.le
      have : (0 : ℝ) ≤ ((τ : ℝ) + 1) * (1 + etaStar e) := by positivity
      linarith
    have he0 : (0 : ℝ) ≤ e := by positivity
    set X := (e : ℝ) + ThetaE e τ / Real.log 2 + 1
    have hX : ThetaE e τ / Real.log 2 ≤ X := by simp only [X]; linarith
    calc ThetaE e τ / Real.log 2 * (θ - 1) ≤ ThetaE e τ / Real.log 2 * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hΘ0
      _ ≤ 1 * X := by linarith
      _ ≤ θ ^ (e + 1) * X := mul_le_mul_of_nonneg_right hpow (by linarith)
  rcases theoremE hS e τ m t he with h | h | h
  · -- (i)
    have h1 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h
    rw [Real.logb_mul hm0.ne' (by positivity), Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      logb_six, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
    have : (t : ℝ) * (1 - (θ + 1) / ((τ : ℝ) + 1)) = t - (t : ℝ) / ((τ : ℝ) + 1) * (1 + θ) := by
      field_simp; ring
    rw [this]; linarith
  · -- (ii)
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h
    rw [Real.logb_mul (Real.exp_pos _).ne' hm0.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), Real.logb, Real.log_exp] at h1
    -- etaStar / log 2 < t (θ+1)/(τ+1)
    have hkey : etaStar e / Real.log 2 < (t : ℝ) * ((θ + 1) / ((τ : ℝ) + 1)) := by
      have ht' : ((τ : ℝ) + 1) * (1 + etaStar e) / Real.log 2 < t := by
        calc ((τ : ℝ) + 1) * (1 + etaStar e) / Real.log 2 ≤ ThetaE e τ / Real.log 2 :=
              div_le_div_of_nonneg_right hΘ hl2.le
          _ ≤ T0 e τ := hT0
          _ < t := ht
      rw [mul_div_assoc', lt_div_iff₀ hτ, div_mul_eq_mul_div, div_lt_iff₀ hl2]
      rw [div_lt_iff₀ hl2] at ht'
      have e1 : (t : ℝ) * (θ + 1) * Real.log 2 = t * Real.log 2 * θ + t * Real.log 2 := by ring
      have e2 : ((τ : ℝ) + 1) * (1 + etaStar e) = ((τ : ℝ) + 1) + etaStar e * ((τ : ℝ) + 1) := by
        ring
      have p1 : 0 ≤ (t : ℝ) * Real.log 2 * θ := by have := hθ; positivity
      linarith
    have : (t : ℝ) * (1 - (θ + 1) / ((τ : ℝ) + 1)) =
        t - (t : ℝ) * ((θ + 1) / ((τ : ℝ) + 1)) := by ring
    rw [this]; linarith
  · -- (iii) contradicts `t > T₀` via the run bound
    exfalso
    have h1 := Real.logb_lt_logb (b := 2) (by norm_num) hm0 h
    have hx : Real.logb 2 (Real.exp (ThetaE e τ)) = ThetaE e τ / Real.log 2 := by
      rw [Real.logb, Real.log_exp]
    rw [Real.logb_mul (by positivity) (Real.exp_pos _).ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), hx] at h1
    have hrb := run_bound m t e he
    have : (t : ℝ) * (θ - 1) < θ ^ (e + 1) * (e + ThetaE e τ / Real.log 2 + 1) := by
      have hpos : 0 < θ ^ (e + 1) := by positivity
      nlinarith
    have : (t : ℝ) < T0 e τ := by
      unfold T0; rw [lt_div_iff₀ (by linarith)]; linarith
    linarith

end CollatzConjecture.Ledger.FewEvenStepsSubspace
