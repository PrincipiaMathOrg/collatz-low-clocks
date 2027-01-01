import Mathlib

/-!
# Places and heights of `ℚ` for `S = {2, 3}`

The facts needed to apply a subspace-theorem statement phrased with Mathlib's
`NumberField.InfinitePlace`, `NumberField.FinitePlace`, `Height.mulHeight`, `Height.logHeight`,
`NumberField.discr` and `Ideal.absNorm` (e.g. lsernau/abc-lean `schmidt_subspace_effective`)
over `K = ℚ` with `S = {v₂, v₃}`.

1. Infinite place: `InfinitePlace ℚ` is `Unique` (Mathlib), `w x = |x|`, `w.mult = 1`;
   `finrank ℚ ℚ = 1`, `discr ℚ = 1`.
2. Finite places: `place p` for a prime `p` (built from the ideal `(p)` of `𝓞 ℚ`), with
   `place_apply : place p x = padicNorm p x`, `place_apply_self : place p p = 1/p`,
   `absNorm_place : absNorm (place p).maximalIdeal.asIdeal = p`; `v2 := place 2`, `v3 := place 3`.
3. Heights: `mulHeight_primitive` (= max |zᵢ| for an integer vector with gcd 1, Mathlib),
   `exists_primitive` (every nonzero rational vector is a nonzero multiple of a primitive
   integer vector), `logHeight_cons_one` (`logHeight (Fin.cons 1 l) = log max |zᵢ|` for the
   primitive integer multiple `z` of `(1, l)`).
4. The `small` expression: `small_lhs_two_three` evaluates
   `(∏_w ∏_i (w(L_w i ⬝ x)/⨆ w(x_j))^{mult w}) · ∏_{v ∈ {v₂,v₃}} ∏_i v(M_v i ⬝ x)/⨆ v(x_j)`
   for a primitive integer `x` as `(∏_i |L i ⬝ x|) / ‖x‖^n · ∏_i |M₂ i ⬝ x|₂ · ∏_i |M₃ i ⬝ x|₃`;
   `small_lhs_coord` is the case of coordinate forms everywhere. `large_const_two_three`:
   `log|discr ℚ| + (∑_{v∈{v₂,v₃}} log absNorm v)/1 = log 6`.
5. `SchmidtSubspaceEffective` is a verbatim copy of the lsernau statement (a hypothesis only;
   nothing of lsernau is imported). `schmidt_rat_two_three` instantiates it at `K = ℚ`, `d = 1`,
   `S = {v₂, v₃}`, forms `L` at `∞`, `M₂` at 2, `M₃` at 3, for a primitive integer point `z`,
   with every hypothesis and the conclusion restated through `|·|`, `padicNorm`, `max |zⱼ|`
   and `log 6`.
-/

namespace CollatzConjecture.Ledger.RatPlacesHeights

open NumberField IsDedekindDomain Height Module

/-! ## 1. The infinite place, degree and discriminant -/

theorem finrank_rat : finrank ℚ ℚ = 1 := Module.finrank_self ℚ

theorem discr_rat : discr ℚ = 1 := Rat.numberField_discr

theorem infinitePlace_eq (w : InfinitePlace ℚ) : w = Rat.infinitePlace := Subsingleton.elim _ _

theorem infinitePlace_apply' (w : InfinitePlace ℚ) (x : ℚ) : w x = |(x : ℝ)| := by
  rw [Rat.infinitePlace_apply]; push_cast; rfl

theorem infinitePlace_mult (w : InfinitePlace ℚ) : w.mult = 1 := by
  rw [infinitePlace_eq w]; exact Rat.isReal_infinitePlace.mult_eq_one

theorem card_infinitePlace : Fintype.card (InfinitePlace ℚ) = 1 := Fintype.card_unique

/-! ## 2. The finite places at primes `p` -/

theorem prime_cast (p : Nat.Primes) : Prime ((p : ℕ) : 𝓞 ℚ) := by
  rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv]
  simpa using Nat.prime_iff_prime_int.mp p.2

theorem cast_ne_zero (p : Nat.Primes) : ((p : ℕ) : 𝓞 ℚ) ≠ 0 := (prime_cast p).ne_zero

/-- The height-one prime `(p)` of `𝓞 ℚ`. -/
noncomputable def ideal (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) :=
  HeightOneSpectrum.ofPrime ((Ideal.prime_iff_isPrime (by
      simpa [Ideal.span_singleton_eq_bot] using cast_ne_zero p)).mpr
    ((Ideal.span_singleton_prime (cast_ne_zero p)).mpr (prime_cast p)))

theorem ideal_asIdeal (p : Nat.Primes) : (ideal p).asIdeal = Ideal.span {((p : ℕ) : 𝓞 ℚ)} :=
  HeightOneSpectrum.ofPrime_asIdeal _

theorem intCast_mem_ideal (p : Nat.Primes) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ (ideal p).asIdeal ↔ ((p : ℕ) : ℤ) ∣ n := by
  rw [ideal_asIdeal, Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv]
  simp

/-- The finite place of `ℚ` at the prime `p`. -/
noncomputable def place (p : Nat.Primes) : FinitePlace ℚ := FinitePlace.mk (ideal p)

theorem place_maximalIdeal (p : Nat.Primes) : (place p).maximalIdeal = ideal p :=
  FinitePlace.maximalIdeal_mk _

theorem absNorm_ideal (p : Nat.Primes) : Ideal.absNorm (ideal p).asIdeal = (p : ℕ) := by
  rw [ideal_asIdeal, Ideal.absNorm_span_singleton]
  have : ((p : ℕ) : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) ((p : ℕ) : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self]
  simp

/-- `N(v_p) = p`. -/
theorem absNorm_place (p : Nat.Primes) :
    Ideal.absNorm (place p).maximalIdeal.asIdeal = (p : ℕ) := by
  rw [place_maximalIdeal, absNorm_ideal]

theorem place_intCast (p : Nat.Primes) (n : ℤ) :
    place p (n : ℚ) = ‖FinitePlace.embedding (ideal p) (algebraMap (𝓞 ℚ) ℚ (n : 𝓞 ℚ))‖ := by
  rw [place, FinitePlace.mk_apply]; simp

theorem place_intCast_of_not_dvd (p : Nat.Primes) {n : ℤ} (hn : ¬ ((p : ℕ) : ℤ) ∣ n) :
    place p (n : ℚ) = 1 := by
  rw [place_intCast, FinitePlace.norm_eq_one_iff_notMem, intCast_mem_ideal]; exact hn

/-- `|p|_p = 1/p`. -/
theorem place_apply_self (p : Nat.Primes) : place p ((p : ℕ) : ℚ) = ((p : ℕ) : ℝ)⁻¹ := by
  have hc : (((p : ℕ) : ℤ) : ℚ) = ((p : ℕ) : ℚ) := by push_cast; rfl
  have h := place_intCast p ((p : ℕ) : ℤ)
  rw [hc] at h
  rw [h, FinitePlace.norm_embedding_int, HeightOneSpectrum.intValuation_singleton _
    (by simpa using cast_ne_zero p) (by rw [ideal_asIdeal]; simp),
    WithZeroMulInt.toNNReal_neg_apply _ (by simp), WithZero.log_exp]
  simp [absNorm_ideal]

theorem place_intCast_eq_padicNorm (p : Nat.Primes) (n : ℤ) :
    place p (n : ℚ) = ((padicNorm (p : ℕ) (n : ℚ) : ℚ) : ℝ) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  induction h : n.natAbs using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    by_cases hn : n = 0
    · subst hn; simp
    by_cases hd : ((p : ℕ) : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : m ≠ 0 := by rintro rfl; simp at hn
      have hlt : m.natAbs < k := by
        rw [← h, Int.natAbs_mul]
        have : 1 < ((p : ℕ) : ℤ).natAbs := by simpa using p.2.one_lt
        have : 0 < m.natAbs := Int.natAbs_pos.mpr hm
        nlinarith
      push_cast
      rw [map_mul, padicNorm.mul, ih _ hlt m rfl, padicNorm.padicNorm_p_of_prime]
      have := place_apply_self p
      push_cast at this ⊢
      rw [this]
    · rw [place_intCast_of_not_dvd p hd, (padicNorm.int_eq_one_iff n).mpr hd]; simp

/-- **The evaluation lemma.** `|x|_{v_p} = padicNorm p x`. -/
theorem place_apply (p : Nat.Primes) (x : ℚ) :
    place p x = ((padicNorm (p : ℕ) x : ℚ) : ℝ) := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  conv_lhs => rw [← Rat.num_div_den x]
  conv_rhs => rw [← Rat.num_div_den x]
  rw [map_div₀, padicNorm.div, ← Int.cast_natCast x.den, place_intCast_eq_padicNorm,
    place_intCast_eq_padicNorm]
  push_cast; rfl

/-- `|x|_{v_p} = p^{-v_p(x)}` for `x ≠ 0`. -/
theorem place_apply_zpow (p : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    place p x = ((p : ℕ) : ℝ) ^ (-padicValRat (p : ℕ) x) := by
  rw [place_apply, padicNorm.eq_zpow_of_ne_zero hx]; push_cast; rfl

theorem place_injective : Function.Injective place := by
  intro p q h
  by_contra hpq
  have h1 := place_apply_self p
  rw [h, place_apply q] at h1
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.padicNorm_of_prime_of_ne (fun e => hpq (Subtype.ext e.symm))] at h1
  have : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  have : ((p : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
  have hne : ((p : ℕ) : ℝ) ≠ 1 := by exact_mod_cast p.2.one_lt.ne'
  simp at h1; exact hne (by exact_mod_cast h1)

/-- The `2`-adic place. -/
noncomputable def v2 : FinitePlace ℚ := place ⟨2, Nat.prime_two⟩
/-- The `3`-adic place. -/
noncomputable def v3 : FinitePlace ℚ := place ⟨3, Nat.prime_three⟩

theorem v2_apply (x : ℚ) : v2 x = ((padicNorm 2 x : ℚ) : ℝ) := place_apply _ x
theorem v3_apply (x : ℚ) : v3 x = ((padicNorm 3 x : ℚ) : ℝ) := place_apply _ x
theorem v2_two : v2 2 = 1 / 2 := by
  have := place_apply_self ⟨2, Nat.prime_two⟩; norm_num at this ⊢; exact this
theorem v3_three : v3 3 = 1 / 3 := by
  have := place_apply_self ⟨3, Nat.prime_three⟩; norm_num at this ⊢; exact this
theorem absNorm_v2 : Ideal.absNorm v2.maximalIdeal.asIdeal = 2 := absNorm_place _
theorem absNorm_v3 : Ideal.absNorm v3.maximalIdeal.asIdeal = 3 := absNorm_place _

theorem v2_ne_v3 : v2 ≠ v3 := fun h => by
  have := congrArg Subtype.val (place_injective h); simp at this

open Classical in
/-- The set `S = {v₂, v₃}` of finite places. -/
noncomputable def S23 : Finset (FinitePlace ℚ) := {v2, v3}

theorem prod_S23 {M : Type*} [CommMonoid M] (f : FinitePlace ℚ → M) :
    ∏ v ∈ S23, f v = f v2 * f v3 := by
  classical
  rw [S23]; convert Finset.prod_pair v2_ne_v3

theorem sum_S23 {M : Type*} [AddCommMonoid M] (f : FinitePlace ℚ → M) :
    ∑ v ∈ S23, f v = f v2 + f v3 := by
  classical
  rw [S23]; convert Finset.sum_pair v2_ne_v3

/-- The constant in `large` for `K = ℚ`, `d = 1`, `S = {v₂, v₃}`. -/
theorem large_const_two_three :
    Real.log |((discr ℚ : ℤ) : ℝ)| +
      (∑ v ∈ S23,
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / ((1 : ℕ) : ℝ) = Real.log 6 := by
  rw [sum_S23, absNorm_v2, absNorm_v3, discr_rat]
  simp only [Int.cast_one, abs_one, Real.log_one, Nat.cast_one, div_one, zero_add]
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

/-! ## 3. Heights of primitive integer vectors -/

/-- Mathlib: the height of a primitive integer vector is its sup norm. -/
theorem mulHeight_primitive {ι : Type*} [Fintype ι] [Nonempty ι] {z : ι → ℤ}
    (hz : Finset.univ.gcd z = 1) :
    mulHeight (((↑) : ℤ → ℚ) ∘ z) = ⨆ i, |z i| :=
  Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz

theorem nonempty_of_gcd {ι : Type*} [Fintype ι] {z : ι → ℤ} (hz : Finset.univ.gcd z = 1) :
    Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp [Finset.univ_eq_empty] at hz

/-- Every nonzero rational vector is a nonzero multiple of a primitive integer vector. -/
theorem exists_primitive {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∃ z : ι → ℤ, Finset.univ.gcd z = 1 ∧ ∃ c : ℚ, c ≠ 0 ∧ ((↑) : ℤ → ℚ) ∘ z = c • x := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  set D : ℕ := ∏ j, (x j).den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (x j).den_nz
  set y : ι → ℤ := fun i => (x i).num * ∏ j ∈ Finset.univ.erase i, ((x j).den : ℤ) with hy
  have hyx : ∀ i, (y i : ℚ) = D * x i := by
    intro i
    simp only [hy, hD]; push_cast
    rw [← Rat.mul_den_eq_num, ← Finset.mul_prod_erase Finset.univ (fun j => ((x j).den : ℚ))
      (Finset.mem_univ i)]
    ring
  obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd y ⟨i₀, Finset.mem_univ _⟩
  set G := Finset.univ.gcd y
  have hG : G ≠ 0 := by
    intro h0
    have := hg i₀ (Finset.mem_univ _)
    rw [h0, zero_mul, hy] at this
    have h2 : (y i₀ : ℚ) = 0 := by simp [hy, this]
    rw [hyx] at h2
    exact hi₀ ((mul_eq_zero.mp h2).resolve_left hD0)
  refine ⟨g, hg1, D / G, div_ne_zero hD0 (by exact_mod_cast hG), funext fun i => ?_⟩
  have := hg i (Finset.mem_univ _)
  have hq : (y i : ℚ) = G * g i := by exact_mod_cast this
  rw [hyx] at hq
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  have hGq : (G : ℚ) ≠ 0 := by exact_mod_cast hG
  field_simp
  linarith [hq]

/-- `logHeight (1, l)` is `log max |zᵢ|` for any primitive integer multiple `z` of `(1, l)`. -/
theorem logHeight_cons_one {n : ℕ} (l : Fin n → ℚ) {z : Fin (n + 1) → ℤ}
    (hz : Finset.univ.gcd z = 1) {c : ℚ} (hc : c ≠ 0)
    (h : ((↑) : ℤ → ℚ) ∘ z = c • (Fin.cons 1 l : Fin (n + 1) → ℚ)) :
    logHeight (Fin.cons 1 l : Fin (n + 1) → ℚ) = Real.log ((⨆ i, |z i| : ℤ) : ℝ) := by
  rw [← logHeight_smul_eq_logHeight _ hc, ← h]
  exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hz

/-- Existence form: `logHeight (1, l) = log max |zᵢ|` for a primitive `z` proportional to
`(1, l)`. -/
theorem exists_logHeight_cons_one {n : ℕ} (l : Fin n → ℚ) :
    ∃ z : Fin (n + 1) → ℤ, Finset.univ.gcd z = 1 ∧
      (∃ c : ℚ, c ≠ 0 ∧ ((↑) : ℤ → ℚ) ∘ z = c • (Fin.cons 1 l : Fin (n + 1) → ℚ)) ∧
      logHeight (Fin.cons 1 l : Fin (n + 1) → ℚ) = Real.log ((⨆ i, |z i| : ℤ) : ℝ) := by
  have hx : (Fin.cons 1 l : Fin (n + 1) → ℚ) ≠ 0 := fun h0 => by
    have := congrFun h0 0; simp at this
  obtain ⟨z, hz, c, hc, h⟩ := exists_primitive hx
  exact ⟨z, hz, ⟨c, hc, h⟩, logHeight_cons_one l hz hc h⟩

/-! ## 4. The `small` expression over `ℚ` for primitive integer `x` -/

theorem iSup_finitePlace_primitive {n : ℕ} {z : Fin n → ℤ} (hz : Finset.univ.gcd z = 1)
    (v : FinitePlace ℚ) : ⨆ j, v ((((↑) : ℤ → ℚ) ∘ z) j) = 1 := by
  have := nonempty_of_gcd hz
  exact Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one v hz

theorem iSup_infinitePlace_primitive {n : ℕ} {z : Fin n → ℤ} (hz : Finset.univ.gcd z = 1)
    (w : InfinitePlace ℚ) :
    ⨆ j, w ((((↑) : ℤ → ℚ) ∘ z) j) = ((⨆ j, |z j| : ℤ) : ℝ) := by
  have := nonempty_of_gcd hz
  have h := mulHeight_primitive hz
  rw [NumberField.mulHeight_eq (by
      intro h0
      have hz0 : ∀ j ∈ Finset.univ, z j = 0 := fun j _ => by
        have := congrFun h0 j; simpa using this
      rw [Finset.gcd_eq_zero_iff.mpr hz0] at hz
      exact zero_ne_one hz)] at h
  simp only [Fintype.prod_unique, infinitePlace_mult, pow_one, iSup_finitePlace_primitive hz,
    finprod_one, mul_one] at h
  rw [infinitePlace_eq w]; exact h

/-- **The `small` expression for `K = ℚ`, `S` arbitrary, `x` primitive integer.** -/
theorem small_lhs_primitive {n : ℕ} (S : Finset (FinitePlace ℚ))
    (L : InfinitePlace ℚ → Fin n → Fin n → ℚ) (M : FinitePlace ℚ → Fin n → Fin n → ℚ)
    {z : Fin n → ℤ} (hz : Finset.univ.gcd z = 1) :
    (∏ w : InfinitePlace ℚ, ∏ i, (w (L w i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) /
        ⨆ j, w ((((↑) : ℤ → ℚ) ∘ z) j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) / ⨆ j, v ((((↑) : ℤ → ℚ) ∘ z) j) =
    (∏ i, |((L Rat.infinitePlace i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z) : ℚ) : ℝ)|) /
        ((⨆ j, |z j| : ℤ) : ℝ) ^ n *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) := by
  simp only [iSup_infinitePlace_primitive hz, iSup_finitePlace_primitive hz]
  simp only [Fintype.prod_unique, infinitePlace_mult, pow_one, div_one, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, infinitePlace_apply']
  rw [card_infinitePlace, pow_one, infinitePlace_eq default]

/-- **`S = {v₂, v₃}`**: the `small` expression in terms of `|·|` and `padicNorm`. -/
theorem small_lhs_two_three {n : ℕ}
    (L : InfinitePlace ℚ → Fin n → Fin n → ℚ) (M : FinitePlace ℚ → Fin n → Fin n → ℚ)
    {z : Fin n → ℤ} (hz : Finset.univ.gcd z = 1) :
    (∏ w : InfinitePlace ℚ, ∏ i, (w (L w i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) /
        ⨆ j, w ((((↑) : ℤ → ℚ) ∘ z) j)) ^ w.mult) *
      ∏ v ∈ S23, ∏ i,
        v (M v i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) / ⨆ j, v ((((↑) : ℤ → ℚ) ∘ z) j) =
    (∏ i, |((L Rat.infinitePlace i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z) : ℚ) : ℝ)|) /
        ((⨆ j, |z j| : ℤ) : ℝ) ^ n *
      ((∏ i, ((padicNorm 2 (M v2 i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) : ℚ) : ℝ)) *
        ∏ i, ((padicNorm 3 (M v3 i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) : ℚ) : ℝ)) := by
  rw [small_lhs_primitive _ L M hz, prod_S23]
  simp only [v2_apply, v3_apply]

/-- The coordinate forms `eᵢ` (`Pi.single i 1`) are linearly independent. -/
theorem coord_linearIndependent (n : ℕ) :
    LinearIndependent ℚ (fun i : Fin n => (Pi.single i 1 : Fin n → ℚ)) := by
  convert (Pi.basisFun ℚ (Fin n)).linearIndependent using 1
  funext i; exact (Pi.basisFun_apply ℚ (Fin n) i).symm

/-- **The L3 template**: coordinate forms at `∞`, `2` and `3`. -/
theorem small_lhs_coord {n : ℕ} {z : Fin n → ℤ} (hz : Finset.univ.gcd z = 1) :
    (∏ w : InfinitePlace ℚ, ∏ i, (w ((Pi.single i 1 : Fin n → ℚ) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) /
        ⨆ j, w ((((↑) : ℤ → ℚ) ∘ z) j)) ^ w.mult) *
      ∏ v ∈ S23, ∏ i,
        v ((Pi.single i 1 : Fin n → ℚ) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) /
          ⨆ j, v ((((↑) : ℤ → ℚ) ∘ z) j) =
    (∏ i, |((z i : ℤ) : ℝ)|) / ((⨆ j, |z j| : ℤ) : ℝ) ^ n *
      ((∏ i, ((padicNorm 2 (z i : ℚ) : ℚ) : ℝ)) * ∏ i, ((padicNorm 3 (z i : ℚ) : ℚ) : ℝ)) := by
  rw [small_lhs_two_three (fun _ i => Pi.single i 1) (fun _ i => Pi.single i 1) hz]
  simp [single_dotProduct]

/-! ## 5. The instantiation for `K = ℚ`, `S = {v₂, v₃}` -/

section Schmidt

open Height NumberField Module

set_option linter.unusedVariables false in
/-- Verbatim copy of lsernau/abc-lean `Statements.schmidt_subspace_effective`
(Statements.lean l.936–957; body identical by diff), used only as a hypothesis. -/
def SchmidtSubspaceEffective : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {d n R : ℕ}
    (degree : finrank ℚ K = d) (forms : Finset (Fin n → K)) (card : forms.card = R) {η : ℝ}
    (height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n + 1) → K) / d ≤ η)
    (S : Finset (FinitePlace K))
    (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K)
    (infinite_mem : ∀ (w : InfinitePlace K) (i : Fin n), L w i ∈ forms)
    (finite_mem : ∀ v ∈ S, ∀ i, M v i ∈ forms)
    (infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w))
    (finite_independent : ∀ v ∈ S, LinearIndependent K (M v))
    (t : ℕ) {x : Fin n → K} (hx : x ≠ 0) {H : ℝ} (le_H : mulHeight x ≤ H)
    (small : (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t + 1)) : ℝ))
    (large :
      2 ^ ((16 * (n + R + 1)) ^ (3 * n + 37) * (t + 1) ^ 4 *
          (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 3) *
        (1 + η + Real.log |(discr K : ℝ)| +
          (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / d) ≤ Real.log H / d),
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y / d ≤ 4 ^ n * (n + 1) ^ 2 * (1 + η)

open Classical in
/-- The family of forms used at the finite places: `M₂` at `v₂`, `M₃` elsewhere. -/
noncomputable def finiteForms {n : ℕ} (M₂ M₃ : Fin n → Fin n → ℚ) :
    FinitePlace ℚ → Fin n → Fin n → ℚ :=
  fun v => if v = v2 then M₂ else M₃

theorem finiteForms_v2 {n : ℕ} (M₂ M₃ : Fin n → Fin n → ℚ) : finiteForms M₂ M₃ v2 = M₂ := by
  simp [finiteForms]

theorem finiteForms_v3 {n : ℕ} (M₂ M₃ : Fin n → Fin n → ℚ) : finiteForms M₂ M₃ v3 = M₃ := by
  simp [finiteForms, v2_ne_v3.symm]

theorem mem_S23 {v : FinitePlace ℚ} (hv : v ∈ S23) : v = v2 ∨ v = v3 := by
  classical
  simpa [S23] using hv

/-- **`schmidt_subspace_effective` over `ℚ` with `S = {2, 3}`, in elementary terms.**
For a primitive integer vector `z` (gcd 1), forms `L` (at `∞`), `M₂` (at 2), `M₃` (at 3) from a
set of `R` rational forms with `h(1, l) ≤ η`, each family linearly independent: if
`‖z‖ ≤ H`, `∏|Lᵢ z| / ‖z‖ⁿ · ∏|M₂ᵢ z|₂ · ∏|M₃ᵢ z|₃ ≤ H^{-(n + 1/(t+1))}` and
`2^{(16(n+R+1))^{3n+37}(t+1)^4(⌊log₂(2(t+1))⌋+1)^3} (1 + η + log 6) ≤ log H`, then `z` lies on a
rational hyperplane `y ⬝ z = 0` with `h(y) ≤ 4ⁿ(n+1)²(1+η)`. -/
theorem schmidt_rat_two_three (hS : SchmidtSubspaceEffective) {n R : ℕ}
    (forms : Finset (Fin n → ℚ)) (card : forms.card = R) {η : ℝ}
    (height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n + 1) → ℚ) ≤ η)
    (L M₂ M₃ : Fin n → Fin n → ℚ)
    (L_mem : ∀ i, L i ∈ forms) (M₂_mem : ∀ i, M₂ i ∈ forms) (M₃_mem : ∀ i, M₃ i ∈ forms)
    (L_ind : LinearIndependent ℚ L) (M₂_ind : LinearIndependent ℚ M₂)
    (M₃_ind : LinearIndependent ℚ M₃)
    (t : ℕ) {z : Fin n → ℤ} (hz : Finset.univ.gcd z = 1) {H : ℝ}
    (le_H : (((⨆ j, |z j| : ℤ)) : ℝ) ≤ H)
    (small : (∏ i, |((L i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z) : ℚ) : ℝ)|) / ((⨆ j, |z j| : ℤ) : ℝ) ^ n *
      ((∏ i, ((padicNorm 2 (M₂ i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) : ℚ) : ℝ)) *
        ∏ i, ((padicNorm 3 (M₃ i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z)) : ℚ) : ℝ)) ≤
        H ^ (-(n + 1 / (t + 1)) : ℝ))
    (large :
      2 ^ ((16 * (n + R + 1)) ^ (3 * n + 37) * (t + 1) ^ 4 *
          (Nat.log 2 ((1 + 1) * (t + 1)) + 1) ^ 3) * (1 + η + Real.log 6) ≤ Real.log H) :
    ∃ y : Fin n → ℚ, y ≠ 0 ∧ y ⬝ᵥ (((↑) : ℤ → ℚ) ∘ z) = 0 ∧
      logHeight y ≤ 4 ^ n * (n + 1) ^ 2 * (1 + η) := by
  have := nonempty_of_gcd hz
  have hx : (((↑) : ℤ → ℚ) ∘ z) ≠ 0 := by
    intro h0
    have hz0 : ∀ j ∈ Finset.univ, z j = 0 := fun j _ => by
      have := congrFun h0 j; simpa using this
    rw [Finset.gcd_eq_zero_iff.mpr hz0] at hz
    exact zero_ne_one hz
  have key := @hS ℚ _ _ 1 n R finrank_rat forms card η
    (by intro l hl; simpa using height_le l hl) S23 (fun _ => L) (finiteForms M₂ M₃)
    (fun _ i => L_mem i)
    (by
      intro v hv i
      rcases mem_S23 hv with rfl | rfl
      · rw [finiteForms_v2]; exact M₂_mem i
      · rw [finiteForms_v3]; exact M₃_mem i)
    (fun _ => L_ind)
    (by
      intro v hv
      rcases mem_S23 hv with rfl | rfl
      · rw [finiteForms_v2]; exact M₂_ind
      · rw [finiteForms_v3]; exact M₃_ind)
    t (((↑) : ℤ → ℚ) ∘ z) hx H (by rw [mulHeight_primitive hz]; exact le_H)
    (by
      rw [small_lhs_two_three (fun _ => L) (finiteForms M₂ M₃) hz, finiteForms_v2,
        finiteForms_v3]
      exact small)
    (by
      have hc := large_const_two_three
      rw [show ∀ a b c e : ℝ, a + b + c + e = a + b + (c + e) from fun _ _ _ _ => by ring, hc]
      simpa using large)
  obtain ⟨y, hy, hyx, hh⟩ := key
  exact ⟨y, hy, hyx, by simpa using hh⟩

end Schmidt

end CollatzConjecture.Ledger.RatPlacesHeights
