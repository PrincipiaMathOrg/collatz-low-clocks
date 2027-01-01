import Collatz.Community.Ledger.RunArcLemmaS

/-!
# Corollary W: a weak abc inequality from `schmidt_subspace_effective`

CONDITIONAL on the lsernau/abc-lean statement `schmidt_subspace_effective`, taken as the
hypothesis `hS : SchmidtSubspaceEffective` (ledger `RatPlacesHeights`, verbatim copy). No axiom
is added. Source: notes/swarm/referee-subspace.md §2 (Corollary W), confirmed by critic-394.

**`weak_abc`**: for coprime positive integers `a + b = c`,
`log c < C(2,3,1) · (1 + log rad(abc))`, with `C(2,3,1) = RunArcLemmaS.Cst 2 3 1
= 2^{(16·6)^{43}·2^4·(⌊log₂ 4⌋+1)^3} = 2^{96^{43}·432}` and `rad N = ∏_{p ∣ N} p`.

Instantiation: `K = ℚ`, `d = 1`, `n = 2`, forms `{(1,−1), (0,1), (1,0)}` (`R = 3`, `η = 0`),
`x = (a, c)` with `a ≥ b` (WLOG), `H = c`, `t = 1`, `S = {v_p : p ∣ abc}` (`Sof`).
Forms `(x₁ − x₂, x₂)` at `∞` and at `p ∣ b`, `(x₁, x₂)` at `p ∣ ac` (`MW`).

* `small_lhs_eq` : the `small` product is exactly `1/(a c²)`; it is `≤ c^{−5/2}` once `a² ≥ c`.
* `sum_log_absNorm_Sof` : `∑_{v ∈ S} log N(v) = log rad(abc)`, so `large` reads
  `C(2,3,1)(1 + log rad(abc)) ≤ log c`.
* `logHeight_of_orth` (hyperplane exclusion at `n = 2`) : every nonzero `y ⊥ (a, c)` is a
  multiple of `(c, −a)`, so `logHeight y = log c`; the alternative `log c ≤ 4²·3² = 144`
  contradicts `large` because `C(2,3,1) > 144` (`Cst_two_three_one_gt`).
-/

namespace CollatzConjecture.Ledger.WeakAbcOfSubspace

open CollatzConjecture.Ledger.RatPlacesHeights CollatzConjecture.Ledger.RunArcLemmaS Finset
  Height NumberField

/-! ## 1. Small facts on primitive integer pairs -/

theorem gcd_fin_two (x y : ℤ) :
    (univ : Finset (Fin 2)).gcd ![x, y] = ((Int.gcd x y : ℕ) : ℤ) := by
  rw [Fin.univ_succ]; simp
  rw [(normalize_associated y).gcd_eq_right x, Int.coe_gcd]

theorem gcd_eq_one_of_entry {n : ℕ} {z : Fin n → ℤ} (i : Fin n) (hi : z i = 1) :
    (univ : Finset (Fin n)).gcd z = 1 := by
  have h1 : (univ : Finset (Fin n)).gcd z ∣ 1 := hi ▸ Finset.gcd_dvd (mem_univ i)
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1) with h | h
  · exact h
  · exfalso
    have := Finset.normalize_gcd (s := (univ : Finset (Fin n))) (f := z)
    rw [h, Int.normalize_of_nonpos (by norm_num)] at this; norm_num at this

theorem iSup_abs_fin_two_left {x y : ℤ} (hxy : |y| ≤ |x|) :
    (⨆ j, |(![x, y] : Fin 2 → ℤ) j|) = |x| := by
  apply le_antisymm
  · exact ciSup_le fun j => by fin_cases j <;> simp [hxy]
  · exact le_ciSup_of_le (Finite.bddAbove_range _) 0 (by simp)

theorem iSup_abs_fin_two_right {x y : ℤ} (hxy : |x| ≤ |y|) :
    (⨆ j, |(![x, y] : Fin 2 → ℤ) j|) = |y| := by
  apply le_antisymm
  · exact ciSup_le fun j => by fin_cases j <;> simp [hxy]
  · exact le_ciSup_of_le (Finite.bddAbove_range _) 1 (by simp)

theorem logHeight_eq_zero_of_entry {z : Fin 3 → ℤ} (h0 : z 0 = 1) (hle : ∀ i, |z i| ≤ 1) :
    logHeight (((↑) : ℤ → ℚ) ∘ z) = 0 := by
  rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one (gcd_eq_one_of_entry 0 h0)]
  have : (⨆ i, |z i|) = 1 := le_antisymm (ciSup_le hle)
    (le_ciSup_of_le (Finite.bddAbove_range _) 0 (by simp [h0]))
  rw [this]; simp

/-- **Hyperplane exclusion at `n = 2`.** For coprime `a, c` with `0 < a ≤ c`, every nonzero
`y ∈ ℚ²` with `y ⬝ (a, c) = 0` has `logHeight y = log c` (it is a multiple of `(c, −a)`). -/
theorem logHeight_of_orth {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (hcop : Nat.Coprime a c)
    {y : Fin 2 → ℚ} (hy : y ≠ 0)
    (hyx : y ⬝ᵥ (((↑) : ℤ → ℚ) ∘ ![(a : ℤ), (c : ℤ)]) = 0) :
    logHeight y = Real.log c := by
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hdot : y 0 * a + y 1 * c = 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using hyx
  set μ : ℚ := -(y 1) / a with hμ
  have hyw : y = μ • (((↑) : ℤ → ℚ) ∘ ![(c : ℤ), -(a : ℤ)]) := by
    funext i; fin_cases i
    · simp [hμ]; field_simp; linarith
    · simp [hμ]; field_simp
  have hμ0 : μ ≠ 0 := by
    intro h0; apply hy; rw [hyw, h0, zero_smul]
  have hg : (univ : Finset (Fin 2)).gcd ![(c : ℤ), -(a : ℤ)] = 1 := by
    rw [gcd_fin_two, Int.gcd_neg, Int.gcd_natCast_natCast, Nat.gcd_comm, hcop]; rfl
  rw [hyw, logHeight_smul_eq_logHeight _ hμ0, Rat.logHeight_eq_max_abs_of_gcd_eq_one hg,
    iSup_abs_fin_two_left (by simp [hac])]
  simp

/-! ## 2. The forms -/

/-- `x₁ − x₂`. -/
def fD : Fin 2 → ℚ := ![1, -1]
/-- `x₂`. -/
def fE : Fin 2 → ℚ := ![0, 1]
/-- `x₁`. -/
def fU : Fin 2 → ℚ := ![1, 0]

open Classical in
/-- The three forms. -/
noncomputable def formsW : Finset (Fin 2 → ℚ) := {fD, fE, fU}

/-- `(x₁ − x₂, x₂)`: used at `∞` and at `p ∣ b`. -/
def LW : Fin 2 → Fin 2 → ℚ := ![fD, fE]
/-- `(x₁, x₂)`: used at `p ∣ ac`. -/
def MU : Fin 2 → Fin 2 → ℚ := ![fU, fE]

theorem card_formsW : formsW.card = 3 := by
  classical
  have h1 : fD ≠ fE := fun h => by have := congrFun h 0; simp [fD, fE] at this
  have h2 : fD ≠ fU := fun h => by have := congrFun h 1; simp [fD, fU] at this
  have h3 : fE ≠ fU := fun h => by have := congrFun h 0; simp [fE, fU] at this
  rw [formsW, card_insert_of_notMem (by simp [h1, h2]), card_pair h3]

theorem logHeight_formsW : ∀ l ∈ formsW, logHeight (Fin.cons 1 l : Fin (2 + 1) → ℚ) ≤ 0 := by
  classical
  intro l hl
  simp only [formsW, mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · have : (Fin.cons 1 fD : Fin 3 → ℚ) = ((↑) : ℤ → ℚ) ∘ ![1, 1, -1] := by
      funext i; fin_cases i <;> simp [fD]
    rw [this, logHeight_eq_zero_of_entry rfl (by intro i; fin_cases i <;> simp)]
  · have : (Fin.cons 1 fE : Fin 3 → ℚ) = ((↑) : ℤ → ℚ) ∘ ![1, 0, 1] := by
      funext i; fin_cases i <;> simp [fE]
    rw [this, logHeight_eq_zero_of_entry rfl (by intro i; fin_cases i <;> simp)]
  · have : (Fin.cons 1 fU : Fin 3 → ℚ) = ((↑) : ℤ → ℚ) ∘ ![1, 1, 0] := by
      funext i; fin_cases i <;> simp [fU]
    rw [this, logHeight_eq_zero_of_entry rfl (by intro i; fin_cases i <;> simp)]

theorem LW_independent : LinearIndependent ℚ LW := by
  rw [LW, LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp [fD, fE] at h0 h1
  constructor <;> linarith

theorem MU_independent : LinearIndependent ℚ MU := by
  rw [MU, LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0; have h1 := congrFun h 1
  simp [fU, fE] at h0 h1
  constructor <;> linarith

/-! ## 3. The places `S = {p ∣ N}` -/

/-- The radical `rad N = ∏_{p ∣ N} p`. -/
def rad (N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p

/-- The finite place at a prime factor of `N`. -/
noncomputable def pf {N : ℕ} (p : N.primeFactors) : FinitePlace ℚ :=
  place (⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : Nat.Primes)

theorem pf_injective (N : ℕ) : Function.Injective (pf (N := N)) := by
  intro p q h
  have := congrArg Subtype.val (place_injective h)
  exact Subtype.ext this

theorem absNorm_pf {N : ℕ} (p : N.primeFactors) :
    Ideal.absNorm (pf p).maximalIdeal.asIdeal = p.1 := absNorm_place _

/-- `S = {v_p : p ∣ N}`. -/
noncomputable def Sof (N : ℕ) : Finset (FinitePlace ℚ) := by
  classical exact N.primeFactors.attach.image pf

theorem prod_Sof {M : Type*} [CommMonoid M] (N : ℕ) (f : FinitePlace ℚ → M) :
    ∏ v ∈ Sof N, f v = ∏ p ∈ N.primeFactors.attach, f (pf p) := by
  classical
  rw [Sof, prod_image (fun p _ q _ h => pf_injective N h)]

theorem sum_Sof {M : Type*} [AddCommMonoid M] (N : ℕ) (f : FinitePlace ℚ → M) :
    ∑ v ∈ Sof N, f v = ∑ p ∈ N.primeFactors.attach, f (pf p) := by
  classical
  rw [Sof, sum_image (fun p _ q _ h => pf_injective N h)]

theorem mem_Sof {N : ℕ} {v : FinitePlace ℚ} (hv : v ∈ Sof N) : ∃ p, v = pf (N := N) p := by
  classical
  rw [Sof, mem_image] at hv
  obtain ⟨p, -, rfl⟩ := hv; exact ⟨p, rfl⟩

/-- `∑_{v ∈ S} log N(v) = log rad N`. -/
theorem sum_log_absNorm_Sof (N : ℕ) :
    ∑ v ∈ Sof N, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) = Real.log (rad N) := by
  rw [sum_Sof, rad, Nat.cast_prod, Real.log_prod (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos; positivity)]
  rw [← sum_attach N.primeFactors (fun p => Real.log (p : ℝ))]
  refine sum_congr rfl fun p _ => ?_
  rw [absNorm_pf]

/-- `∏_{p ∣ N} |N|_p = 1/N`. -/
theorem prod_padicNorm_primeFactors {N : ℕ} (hN : N ≠ 0) :
    ∏ p ∈ N.primeFactors, padicNorm p (N : ℚ) = (N : ℚ)⁻¹ := by
  have key : ∀ p ∈ N.primeFactors, padicNorm p (N : ℚ) = ((p : ℚ) ^ N.factorization p)⁻¹ := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hN), padicValRat.of_nat,
      Nat.factorization_def _ hpp, zpow_neg, zpow_natCast]
  rw [prod_congr rfl key, prod_inv_distrib]
  congr 1
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  push_cast; rfl

/-- The forms at the finite places: `(x₁ − x₂, x₂)` where `|b|_v < 1`, `(x₁, x₂)` elsewhere. -/
noncomputable def MW (b : ℕ) : FinitePlace ℚ → Fin 2 → Fin 2 → ℚ := by
  classical exact fun v => if v (b : ℚ) < 1 then LW else MU

/-- **Per-place factor.** For coprime `a + b = c` and any prime `p`, the forms `MW b` at `v_p`
contribute `|a|_p |b|_p |c|_p`. -/
theorem place_factor {a b c : ℕ} (habc : a + b = c) (hcop : Nat.Coprime a b)
    (p : Nat.Primes) :
    ∏ i, place p (MW b (place p) i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ ![(a : ℤ), (c : ℤ)])) =
      ((padicNorm (p : ℕ) (((a * b * c : ℕ)) : ℚ) : ℚ) : ℝ) := by
  classical
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hc : (c : ℚ) = a + b := by rw [← habc]; push_cast; ring
  have hnot : ¬ ((p : ℕ) ∣ a ∧ (p : ℕ) ∣ b) := fun ⟨h1, h2⟩ =>
    p.2.not_dvd_one (hcop ▸ Nat.dvd_gcd h1 h2)
  rw [Fin.prod_univ_two]
  simp only [MW, place_apply]
  push_cast
  rw [padicNorm.mul, padicNorm.mul]
  have hb1 : (padicNorm (p : ℕ) (b : ℚ) < 1) ↔ (p : ℕ) ∣ b := padicNorm.nat_lt_one_iff b
  by_cases hpb : (p : ℕ) ∣ b
  · have hv : ((padicNorm (p : ℕ) (b : ℚ) : ℚ) : ℝ) < 1 := by exact_mod_cast hb1.mpr hpb
    have ha1 : padicNorm (p : ℕ) (a : ℚ) = 1 :=
      (padicNorm.nat_eq_one_iff a).mpr (fun h => hnot ⟨h, hpb⟩)
    simp only [hv, ↓reduceIte]
    simp [LW, fD, fE, dotProduct, Fin.sum_univ_two, hc, ha1]
  · have hv : ¬ ((padicNorm (p : ℕ) (b : ℚ) : ℚ) : ℝ) < 1 := by
      intro h; exact hpb (hb1.mp (by exact_mod_cast h))
    have hb2 : padicNorm (p : ℕ) (b : ℚ) = 1 := (padicNorm.nat_eq_one_iff b).mpr hpb
    simp only [hv, ↓reduceIte]
    simp [MU, fU, fE, dotProduct, Fin.sum_univ_two, hc, hb2]

/-! ## 4. The product of forms: `P(a, c) = 1/(a c²)` -/

/-- **Product identity.** For coprime `a + b = c` with `0 < b ≤ a`, `x = (a, c)`, forms
`(x₁ − x₂, x₂)` at `∞` and at `p ∣ b`, `(x₁, x₂)` at `p ∣ ac`, and `S = {p ∣ abc}`, the
`small` expression of `schmidt_subspace_effective` equals `1/(a c²)`. -/
theorem small_lhs_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (hcop : Nat.Coprime a b) :
    (∏ w : InfinitePlace ℚ, ∏ i, (w (LW i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ ![(a : ℤ), (c : ℤ)])) /
        ⨆ j, w ((((↑) : ℤ → ℚ) ∘ ![(a : ℤ), (c : ℤ)]) j)) ^ w.mult) *
      ∏ v ∈ Sof (a * b * c), ∏ i, v (MW b v i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ ![(a : ℤ), (c : ℤ)])) /
        ⨆ j, v ((((↑) : ℤ → ℚ) ∘ ![(a : ℤ), (c : ℤ)]) j) =
    ((a : ℝ) * (c : ℝ) ^ 2)⁻¹ := by
  have hac : Nat.Coprime a c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hz : (univ : Finset (Fin 2)).gcd ![(a : ℤ), (c : ℤ)] = 1 := by
    rw [gcd_fin_two, Int.gcd_natCast_natCast, hac]; rfl
  have hle : a ≤ c := by omega
  have key := small_lhs_primitive (Sof (a * b * c)) (fun _ => LW) (MW b) hz
  rw [key, iSup_abs_fin_two_right (by simp [hle]), prod_Sof]
  have hfin : ∀ p ∈ (a * b * c).primeFactors.attach,
      ∏ i, pf p (MW b (pf p) i ⬝ᵥ (((↑) : ℤ → ℚ) ∘ ![(a : ℤ), (c : ℤ)])) =
        ((padicNorm p.1 (((a * b * c : ℕ)) : ℚ) : ℚ) : ℝ) :=
    fun p _ => place_factor habc hcop _
  rw [prod_congr rfl hfin, prod_attach (a * b * c).primeFactors
    (fun p => ((padicNorm p (((a * b * c : ℕ)) : ℚ) : ℚ) : ℝ)), ← Rat.cast_prod,
    prod_padicNorm_primeFactors (Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hb.ne') (by omega))]
  have hc : (c : ℝ) = a + b := by rw [← habc]; push_cast; ring
  simp [LW, fD, fE, dotProduct, Fin.sum_univ_two]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc0 : (0 : ℝ) < c := by rw [hc]; positivity
  rw [show (a : ℝ) + -c = -b by rw [hc]; ring, abs_neg, abs_of_pos hb']
  field_simp

/-! ## 5. Corollary W -/

/-- `C(2,3,1) = 2^{96^{43}·16·27} > 144`. -/
theorem Cst_two_three_one_gt : (144 : ℝ) < Cst 2 3 1 := by
  unfold Cst
  have hE : 8 ≤ (16 * (2 + 3 + 1)) ^ (3 * 2 + 37) * (1 + 1) ^ 4 *
      (Nat.log 2 ((1 + 1) * (1 + 1)) + 1) ^ 3 := by
    calc 8 ≤ (16 * (2 + 3 + 1)) ^ (3 * 2 + 37) := by norm_num
      _ ≤ (16 * (2 + 3 + 1)) ^ (3 * 2 + 37) * (1 + 1) ^ 4 := Nat.le_mul_of_pos_right _ (by norm_num)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  calc (144 : ℝ) < 2 ^ 8 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hE

-- `Cst` is a tower of exponentials; never let elaboration or linters unfold it.
attribute [local irreducible] Cst

theorem one_le_rad (N : ℕ) : 1 ≤ rad N := by
  unfold rad
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- **Corollary W, normalised (`b ≤ a`).** -/
theorem weak_abc_of_le (hS : SchmidtSubspaceEffective) {a b c : ℕ} (hb : 0 < b) (hba : b ≤ a)
    (habc : a + b = c) (hcop : Nat.Coprime a b) :
    Real.log c < Cst 2 3 1 * (1 + Real.log (rad (a * b * c))) := by
  classical
  by_contra hcon
  push Not at hcon
  have hrad : 0 ≤ Real.log (rad (a * b * c)) :=
    Real.log_nonneg (by exact_mod_cast one_le_rad _)
  have hC := Cst_two_three_one_gt
  have hlogc : 144 < Real.log c := by nlinarith
  have ha : 0 < a := by omega
  have hc0 : (0 : ℝ) < c := by
    have : 0 < c := by omega
    exact_mod_cast this
  have hc144 : (144 : ℝ) < c := by
    have := Real.log_le_sub_one_of_pos hc0; linarith
  have hc144' : 144 < c := by exact_mod_cast hc144
  have hca : c ≤ a ^ 2 := by nlinarith
  have hle : a ≤ c := by omega
  have hac : Nat.Coprime a c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hz : (univ : Finset (Fin 2)).gcd ![(a : ℤ), (c : ℤ)] = 1 := by
    rw [gcd_fin_two, Int.gcd_natCast_natCast, hac]; rfl
  have hx : (((↑) : ℤ → ℚ) ∘ ![(a : ℤ), (c : ℤ)]) ≠ 0 := by
    intro h0; have := congrFun h0 1; simp at this; omega
  have hsmall : ((a : ℝ) * (c : ℝ) ^ 2)⁻¹ ≤ (c : ℝ) ^ (-(((2 : ℕ) : ℝ) + 1 / (((1 : ℕ) : ℝ) + 1))) := by
    have hexp : (c : ℝ) ^ (-(((2 : ℕ) : ℝ) + 1 / (((1 : ℕ) : ℝ) + 1))) =
        ((c : ℝ) ^ 2 * Real.sqrt c)⁻¹ := by
      rw [Real.rpow_neg hc0.le, show (((2 : ℕ) : ℝ) + 1 / (((1 : ℕ) : ℝ) + 1)) = (2 : ℕ) + 1 / 2 by
        norm_num, Real.rpow_add hc0, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [hexp]
    have hs : Real.sqrt c ≤ a := Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hca⟩
    have hs0 : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
    apply inv_anti₀ (by positivity)
    rw [mul_comm (a : ℝ)]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  obtain ⟨y, hy0, hyx, hy⟩ := @hS ℚ _ _ 1 2 3 finrank_rat formsW card_formsW 0
    (by intro l hl; simpa using logHeight_formsW l hl) (Sof (a * b * c)) (fun _ => LW) (MW b)
    (fun _ i => by fin_cases i <;> simp [LW, formsW])
    (by intro v _ i; unfold MW; split_ifs <;> fin_cases i <;> simp [LW, MU, formsW])
    (fun _ => LW_independent)
    (by intro v _; unfold MW; split_ifs; exacts [LW_independent, MU_independent])
    1 _ hx (c : ℝ)
    (by rw [Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz, iSup_abs_fin_two_right (by simp [hle])]
        simp)
    (by rw [small_lhs_eq ha hb habc hcop]; exact hsmall)
    (by
      rw [sum_log_absNorm_Sof, RatPlacesHeights.discr_rat]
      simp only [Int.cast_one, abs_one, Real.log_one, Nat.cast_one, div_one, add_zero]
      unfold Cst at hcon
      exact hcon)
  have := logHeight_of_orth ha hle hac hy0 hyx
  rw [this] at hy
  norm_num at hy
  linarith

/-- **Corollary W (weak abc from `schmidt_subspace_effective`).** For coprime positive integers
`a + b = c`, `log c < C(2,3,1) · (1 + log rad(abc))`, `C(2,3,1) = 2^{96^{43}·16·27}`. -/
theorem weak_abc (hS : SchmidtSubspaceEffective) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (habc : a + b = c) (hcop : Nat.Coprime a b) :
    Real.log c < Cst 2 3 1 * (1 + Real.log (rad (a * b * c))) := by
  rcases le_total b a with h | h
  · exact weak_abc_of_le hS hb h habc hcop
  · rw [show a * b * c = b * a * c by ring]
    exact weak_abc_of_le hS ha h (by omega) hcop.symm

end CollatzConjecture.Ledger.WeakAbcOfSubspace
