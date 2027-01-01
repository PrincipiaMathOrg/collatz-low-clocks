import Collatz.Community.Ledger.EffectiveSeparationCore
import Collatz.Community.Ledger.RunArcDescent

/-!
# Theorem S-eff: `lem_rate_separation` (p = 2) at every `m ≥ m₁(R, C, ε, ε′)`

CONDITIONAL on the lsernau/abc-lean statement `schmidt_subspace_effective` (abc-lean @6b1a33c,
`Statements.lean` l.936–957), taken as the explicit hypothesis
`hS : SchmidtSubspaceEffective` (the verbatim copy in ledger `RatPlacesHeights`). No axiom is
added; abc-lean is not imported.

Source: effsub (`notes/swarm/effsub.md` §4, Theorem S-eff; critics 390, 392), used in eff-sep
Theorem 1 (critics 475, 476). The separation lemma is Plasma's `lem_rate_separation`
(paper p03, tex L661); credit to Plasma for the lemma and its proof skeleton (steps 1–6 below),
and to the abc-lean authors for the effective Subspace statement.

Proof, all elementary over `ℤ` given `hS`:
* step 1 (sublist): keep the indices with `Δᵢ = nᵢ − nᵢ′ ≠ 0`, enumerated by `idx`;
* steps 2–3: `X_j = 3^{b_k} D − Σ_{i≤j} σᵢ 2^{aᵢ} 3^{b_k−bᵢ} Δᵢ`; `2^{a_{j+1}} ∣ X_j`,
  `X_k ≠ 0` (3-adic), `ν₂(X_j) + ⌊εm⌋ < ν₂(X_{j+1})` (`gap_step`);
* steps 4–6: forms `e₀, e_j − e_{j−1}` at `∞`, coordinates at `2, 3` (height 0, independent);
  `P(x₀) ≤ |D| Π|Δᵢ| / 2^N ≤ 2^{−ε′m}` (pairwise telescoping), `‖x₀‖ ≤ (R+1)·6^{Cm}`;
* final step: ledger `EffectiveSeparationCore.no_small_product_of_gap_exp`
  (= `RunArcLemmaS.lemmaS` + Lemma T `ValuationGapKernel.lemmaT_logHeight_false`).

Main statement: `separation_effective`. Threshold: `m₁ R C ε ε′`
`= max(1, 2·4^{R+1}(R+2)²/ε, 4(R+2)·Cst(R+1, 2R+2, t)(1 + log 6)/ε′ + 1)`,
`t = ⌈4(R + 5C)/ε′⌉`, `Cst n R t = 2^{(16(n+R+1))^{3n+37}(t+1)⁴(⌊log₂(2(t+1))⌋+1)³}`.
-/

namespace CollatzConjecture.Ledger.SeparationEffective

open CollatzConjecture.Ledger.RatPlacesHeights CollatzConjecture.Ledger.RunArcLemmaS
  CollatzConjecture.Ledger.ValuationGapKernel CollatzConjecture.Ledger.EffectiveSeparationCore
  CollatzConjecture.Ledger.RunArcDescent Finset Height

attribute [local irreducible] Cst

/-! ## Part 1. The integer chain `X_j` (effsep steps 2–3) -/

section Chain

variable (a b : ℕ → ℕ) (σ Δ : ℕ → ℤ) (B : ℕ) (D : ℤ)

/-- The `i`-th term `σᵢ 2^{aᵢ} 3^{B−bᵢ} Δᵢ`. -/
def term (i : ℕ) : ℤ := σ i * 2 ^ a i * 3 ^ (B - b i) * Δ i

/-- `X_j = 3^B D − Σ_{1≤i≤j} σᵢ 2^{aᵢ} 3^{B−bᵢ} Δᵢ` (this is `3^B z_j` in the tex proof). -/
def X (j : ℕ) : ℤ := 3 ^ B * D - ∑ i ∈ Icc 1 j, term a b σ Δ B i

theorem X_zero : X a b σ Δ B D 0 = 3 ^ B * D := by simp [X]

theorem X_succ (j : ℕ) :
    X a b σ Δ B D (j + 1) = X a b σ Δ B D j - term a b σ Δ B (j + 1) := by
  unfold X
  rw [Finset.sum_Icc_succ_top (by omega)]; ring

variable {a b σ Δ B D}

/-- Downward divisibility: `2^{a_{j+1}} ∣ X_j` for `j ≤ k`. -/
theorem dvd_two {k : ℕ} (hk : (2 : ℤ) ^ a (k + 1) ∣ X a b σ Δ B D k)
    (ham : ∀ i j, 1 ≤ i → i ≤ j → j ≤ k + 1 → a i ≤ a j) :
    ∀ j ≤ k, (2 : ℤ) ^ a (j + 1) ∣ X a b σ Δ B D j := by
  have key : ∀ d ≤ k, (2 : ℤ) ^ a (k - d + 1) ∣ X a b σ Δ B D (k - d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hk
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have e : k - d = (k - (d + 1)) + 1 := by omega
      rw [e] at h1
      have hT : (2 : ℤ) ^ a (k - (d + 1) + 1) ∣ term a b σ Δ B (k - (d + 1) + 1) := by
        unfold term
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_mul_left _ _) _) _
      have hX : (2 : ℤ) ^ a (k - (d + 1) + 1) ∣ X a b σ Δ B D (k - (d + 1) + 1) :=
        (pow_dvd_pow 2 (ham _ _ (by omega) (by omega) (by omega))).trans h1
      rw [X_succ] at hX
      have := dvd_add hX hT
      simpa using this
  intro j hj
  have := key (k - j) (by omega)
  rwa [show k - (k - j) = j by omega] at this

/-- `3^{B−b_j} ∣ X_j` when `b` is monotone on `[0, k]` and `j ≤ k`. -/
theorem dvd_three {k : ℕ} (hbm : ∀ i j, i ≤ j → j ≤ k → b i ≤ b j) :
    ∀ j ≤ k, (3 : ℤ) ^ (B - b j) ∣ X a b σ Δ B D j := by
  intro j hj
  unfold X
  refine dvd_sub (Dvd.dvd.mul_right (pow_dvd_pow 3 (Nat.sub_le _ _)) _) (Finset.dvd_sum ?_)
  intro i hi
  rw [Finset.mem_Icc] at hi
  unfold term
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left
    (pow_dvd_pow 3 (Nat.sub_le_sub_left (hbm i j hi.2 hj) _)) _) _

theorem isCoprime_sign_two_pow {s : ℤ} (hs : s = 1 ∨ s = -1) (e f : ℕ) :
    IsCoprime ((3 : ℤ) ^ e) (s * 2 ^ f) := by
  have hu : IsCoprime ((3 : ℤ) ^ e) s := by
    rcases hs with h | h <;> subst h
    · exact isCoprime_one_right
    · exact isCoprime_one_right.neg_right
  refine IsCoprime.mul_right hu ?_
  exact IsCoprime.pow (by norm_num [Int.isCoprime_iff_gcd_eq_one])

theorem isCoprime_sign_three_pow {s : ℤ} (hs : s = 1 ∨ s = -1) (e f : ℕ) :
    IsCoprime ((2 : ℤ) ^ e) (s * 3 ^ f) := by
  have hu : IsCoprime ((2 : ℤ) ^ e) s := by
    rcases hs with h | h <;> subst h
    · exact isCoprime_one_right
    · exact isCoprime_one_right.neg_right
  refine IsCoprime.mul_right hu ?_
  exact IsCoprime.pow (by norm_num [Int.isCoprime_iff_gcd_eq_one])

/-- The last coordinate is nonzero (3-adic argument, `ν₃(Δ_k) < b_k − b_{k−1}`). -/
theorem X_last_ne_zero {k : ℕ} (hk : 1 ≤ k) (hσ : σ k = 1 ∨ σ k = -1) (hΔ : Δ k ≠ 0)
    (hbm : ∀ i j, i ≤ j → j ≤ k → b i ≤ b j)
    (h3 : |Δ k| < (3 : ℤ) ^ (b k - b (k - 1))) :
    X a b σ Δ (b k) D k ≠ 0 := by
  intro h0
  have e : k = (k - 1) + 1 := by omega
  have hd := dvd_three (a := a) (σ := σ) (Δ := Δ) (B := b k) (D := D) hbm (k - 1) (by omega)
  have hX := X_succ a b σ Δ (b k) D (k - 1)
  rw [← e, h0] at hX
  have hT : term a b σ Δ (b k) k = X a b σ Δ (b k) D (k - 1) := by
    linarith
  rw [← hT] at hd
  unfold term at hd
  rw [Nat.sub_self, pow_zero, mul_one] at hd
  have hd' : (3 : ℤ) ^ (b k - b (k - 1)) ∣ Δ k :=
    (isCoprime_sign_two_pow hσ _ (a k)).dvd_of_dvd_mul_left hd
  have := Int.le_of_dvd (abs_pos.mpr hΔ) ((dvd_abs _ _).mpr hd')
  linarith

/-- One step of the 2-adic analysis (effsep step 3). -/
theorem gap_step {j g : ℕ} (hσ : σ (j + 1) = 1 ∨ σ (j + 1) = -1) (hΔ : Δ (j + 1) ≠ 0)
    (hgap : (2 : ℤ) ^ (a (j + 1) + g) * |Δ (j + 1)| < 2 ^ a (j + 2))
    (hdv : (2 : ℤ) ^ a (j + 2) ∣ X a b σ Δ B D (j + 1)) (hne : X a b σ Δ B D (j + 1) ≠ 0) :
    X a b σ Δ B D j ≠ 0 ∧
      padicValInt 2 (X a b σ Δ B D j) + g < padicValInt 2 (X a b σ Δ B D (j + 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set T := term a b σ Δ B (j + 1) with hTdef
  have hT0 : T ≠ 0 := by
    have hs : σ (j + 1) ≠ 0 := by rcases hσ with h | h <;> simp [h]
    simp only [hTdef, term]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs (by positivity)) (by positivity)) hΔ
  set v := padicValInt 2 T
  have hvT : (2 : ℤ) ^ v ∣ T := by exact_mod_cast padicValInt_dvd T
  have hvT' : ¬ (2 : ℤ) ^ (v + 1) ∣ T := by
    intro h
    have := (padicValInt_dvd_iff (p := 2) (v + 1) T).mp (by exact_mod_cast h)
    rcases this with h | h
    · exact hT0 h
    · omega
  -- `2^v ≤ 2^{a_{j+1}} |Δ_{j+1}|`
  have hv1 : (2 : ℤ) ^ v ∣ 2 ^ a (j + 1) * Δ (j + 1) := by
    have e : T = (σ (j + 1) * 3 ^ (B - b (j + 1))) * (2 ^ a (j + 1) * Δ (j + 1)) := by
      simp only [hTdef, term]; ring
    rw [e] at hvT
    exact (isCoprime_sign_three_pow hσ v _).dvd_of_dvd_mul_left hvT
  have hv2 : (2 : ℤ) ^ v ≤ 2 ^ a (j + 1) * |Δ (j + 1)| := by
    have h := Int.le_of_dvd (by positivity) ((dvd_abs _ _).mpr hv1)
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ a (j + 1))] at h
  have hv3 : v + g < a (j + 2) := by
    have : (2 : ℤ) ^ (v + g) < 2 ^ a (j + 2) := by
      calc (2 : ℤ) ^ (v + g) = 2 ^ v * 2 ^ g := pow_add _ _ _
        _ ≤ 2 ^ a (j + 1) * |Δ (j + 1)| * 2 ^ g :=
            mul_le_mul_of_nonneg_right hv2 (by positivity)
        _ = 2 ^ (a (j + 1) + g) * |Δ (j + 1)| := by rw [pow_add]; ring
        _ < _ := hgap
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp this
  have hval1 : a (j + 2) ≤ padicValInt 2 (X a b σ Δ B D (j + 1)) := by
    rcases (padicValInt_dvd_iff (p := 2) (a (j + 2)) _).mp (by exact_mod_cast hdv) with h | h
    · exact absurd h hne
    · exact h
  have hXj : X a b σ Δ B D j = X a b σ Δ B D (j + 1) + T := by
    rw [X_succ]; ring
  have hd1 : (2 : ℤ) ^ (v + 1) ∣ X a b σ Δ B D (j + 1) :=
    (pow_dvd_pow 2 (by omega)).trans hdv
  have hA : (2 : ℤ) ^ v ∣ X a b σ Δ B D j := by
    rw [hXj]; exact dvd_add ((pow_dvd_pow 2 (by omega)).trans hd1) hvT
  have hB' : ¬ (2 : ℤ) ^ (v + 1) ∣ X a b σ Δ B D j := by
    intro h; rw [hXj] at h
    have := dvd_sub h hd1
    rw [add_sub_cancel_left] at this
    exact hvT' this
  have hne' : X a b σ Δ B D j ≠ 0 := by
    intro h0; rw [h0] at hB'; exact hB' (dvd_zero _)
  refine ⟨hne', ?_⟩
  have hval : padicValInt 2 (X a b σ Δ B D j) = v := by
    have h1 := (padicValInt_dvd_iff (p := 2) v _).mp (by exact_mod_cast hA)
    have h2 : ¬ (v + 1 ≤ padicValInt 2 (X a b σ Δ B D j)) := by
      intro h
      exact hB' (by exact_mod_cast (padicValInt_dvd_iff (p := 2) (v + 1) _).mpr (Or.inr h))
    rcases h1 with h | h
    · exact absurd h hne'
    · omega
  omega

end Chain

/-! ## Part 2. The forms and the vector (effsep steps 4–6) -/

section Forms

/-- Integer coefficients of the archimedean system: `e₀`, and `e_j − e_{j−1}` for `j ≥ 1`. -/
def Lz {n : ℕ} (j : Fin n) : Fin n → ℤ :=
  fun l => (if l = j then 1 else 0) - (if (l : ℕ) + 1 = j then 1 else 0)

/-- The archimedean system over `ℚ`. -/
def Lq {n : ℕ} (j : Fin n) : Fin n → ℚ := fun l => ((Lz j l : ℤ) : ℚ)

/-- The coordinate system (used at `2` and at `3`). -/
def Eq {n : ℕ} (j : Fin n) : Fin n → ℚ := Pi.single j 1

theorem abs_Lz_le {n : ℕ} (j l : Fin n) : |Lz j l| ≤ 1 := by
  unfold Lz
  have : ¬ (l = j ∧ (l : ℕ) + 1 = j) := fun ⟨h1, h2⟩ => by rw [h1] at h2; omega
  split_ifs <;> simp_all

theorem Eq_dot {n : ℕ} (j : Fin n) (x : Fin n → ℤ) :
    Eq j ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = x j := by
  simp [Eq, single_dotProduct]

theorem Lq_dot_zero {k : ℕ} (x : Fin (k + 1) → ℤ) :
    Lq 0 ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = x 0 := by
  simp [dotProduct, Lq, Lz, ite_mul]

theorem Lq_dot_succ {k : ℕ} (x : Fin (k + 1) → ℤ) (i : Fin k) :
    Lq i.succ ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) = x i.succ - x i.castSucc := by
  have hc : ∀ l : Fin (k + 1), ((l : ℕ) + 1 = ((i.succ : Fin (k + 1)) : ℕ)) ↔ l = i.castSucc := by
    intro l; simp [Fin.ext_iff]
  simp only [dotProduct, Lq, Lz, Function.comp_apply]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, hc]
  simp

theorem Lq_linearIndependent (n : ℕ) : LinearIndependent ℚ (fun j : Fin n => Lq j) := by
  have htri : (Matrix.of fun j l : Fin n => Lq j l).IsLowerTriangular := by
    intro i j hij
    change j > i at hij
    simp only [Matrix.of_apply, Lq, Lz]
    have h1 : ¬ j = i := fun h => by rw [h] at hij; exact lt_irrefl _ hij
    have h2 : ¬ (j : ℕ) + 1 = i := fun h => by
      have : (i : ℕ) < j := hij; omega
    simp [h1, h2]
  have hdet : (Matrix.of fun j l : Fin n => Lq j l).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    simp [Lq, Lz]
  have := Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun j l : Fin n => Lq j l)
    (by rw [hdet]; exact one_ne_zero)
  exact this

theorem coordE_linearIndependent (n : ℕ) : LinearIndependent ℚ (fun j : Fin n => Eq j) :=
  coord_linearIndependent n

/-- The finite set of forms. -/
noncomputable def forms (n : ℕ) : Finset (Fin n → ℚ) :=
  (univ.image fun j : Fin n => Lq j) ∪ univ.image fun j : Fin n => Eq j

theorem card_forms_le (n : ℕ) : (forms n).card ≤ 2 * n := by
  unfold forms
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := (univ : Finset (Fin n))) (f := fun j : Fin n => Lq j)
  have h2 := card_image_le (s := (univ : Finset (Fin n))) (f := fun j : Fin n => Eq j)
  simp only [card_univ, Fintype.card_fin] at h1 h2
  omega

theorem forms_height (n : ℕ) :
    ∀ l ∈ forms n, logHeight (Fin.cons 1 l : Fin (n + 1) → ℚ) ≤ 0 := by
  intro l hl
  have hR : RatBd l 1 := by
    unfold forms at hl
    rcases mem_union.mp hl with h | h
    · obtain ⟨j, -, rfl⟩ := mem_image.mp h
      refine ⟨1, one_ne_zero, Lz j, fun i => by simp [Lq], by simp, fun i => ?_⟩
      have := abs_Lz_le j i
      exact_mod_cast this
    · obtain ⟨j, -, rfl⟩ := mem_image.mp h
      exact ratBd_single j
  simpa using hR.logHeight_le

end Forms

/-- Factor bound: `|w| ≤ 2^α 3^β c`, `2^α ∣ y`, `3^β ∣ z` give `|w| |y|₂ |z|₃ ≤ c`. -/
theorem factor_le {w y z : ℤ} {α β : ℕ} {c : ℝ} (hw : |(w : ℝ)| ≤ 2 ^ α * 3 ^ β * c)
    (hy : (2 : ℤ) ^ α ∣ y) (hz : (3 : ℤ) ^ β ∣ z) :
    |(w : ℝ)| * ((padicNorm 2 (y : ℚ) : ℚ) : ℝ) * ((padicNorm 3 (z : ℚ) : ℚ) : ℝ) ≤ c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : padicNorm 2 (y : ℚ) ≤ ((2 : ℕ) : ℚ) ^ (-(α : ℤ)) :=
    padicNorm.dvd_iff_norm_le.mp (by exact_mod_cast hy)
  have h3 : padicNorm 3 (z : ℚ) ≤ ((3 : ℕ) : ℚ) ^ (-(β : ℤ)) :=
    padicNorm.dvd_iff_norm_le.mp (by exact_mod_cast hz)
  have h2' : ((padicNorm 2 (y : ℚ) : ℚ) : ℝ) ≤ ((2 : ℝ) ^ α)⁻¹ := by
    have := (Rat.cast_le (K := ℝ)).mpr h2
    simpa [zpow_neg] using this
  have h3' : ((padicNorm 3 (z : ℚ) : ℚ) : ℝ) ≤ ((3 : ℝ) ^ β)⁻¹ := by
    have := (Rat.cast_le (K := ℝ)).mpr h3
    simpa [zpow_neg] using this
  have p2 : (0 : ℝ) ≤ ((padicNorm 2 (y : ℚ) : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
  have p3 : (0 : ℝ) ≤ ((padicNorm 3 (z : ℚ) : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
  have hc : 0 ≤ c := by
    have : 0 ≤ (2 : ℝ) ^ α * 3 ^ β * c := (abs_nonneg _).trans hw
    by_contra hneg
    push Not at hneg
    have : (2 : ℝ) ^ α * 3 ^ β * c < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  calc |(w : ℝ)| * ((padicNorm 2 (y : ℚ) : ℚ) : ℝ) * ((padicNorm 3 (z : ℚ) : ℚ) : ℝ)
      ≤ (2 ^ α * 3 ^ β * c) * ((2 : ℝ) ^ α)⁻¹ * ((3 : ℝ) ^ β)⁻¹ := by
        gcongr
    _ = c := by field_simp

/-! ## Part 3. The vector `x₀` and its properties -/

section Vector

/-- The vector `x₀ = (X_0, …, X_k) ∈ ℤ^{k+1}` (with `B = b_k`). -/
def xvec (a b : ℕ → ℕ) (σ Δ : ℕ → ℤ) (D : ℤ) (k : ℕ) : Fin (k + 1) → ℤ :=
  fun j => X a b σ Δ (b k) D j

/-- Hypotheses on a violation with all differences nonzero (after the sublist reduction). -/
structure ChainHyp (a b : ℕ → ℕ) (σ Δ : ℕ → ℤ) (D : ℤ) (k g : ℕ) : Prop where
  hk : 1 ≤ k
  hσ : ∀ i, 1 ≤ i → i ≤ k → σ i = 1 ∨ σ i = -1
  hΔ : ∀ i, 1 ≤ i → i ≤ k → Δ i ≠ 0
  ham : ∀ i j, 1 ≤ i → i ≤ j → j ≤ k + 1 → a i ≤ a j
  hbm : ∀ i j, i ≤ j → j ≤ k → b i ≤ b j
  hgap : ∀ i, 1 ≤ i → i ≤ k → (2 : ℤ) ^ (a i + g) * |Δ i| < 2 ^ a (i + 1)
  h3 : |Δ k| < (3 : ℤ) ^ (b k - b (k - 1))
  hcong : (2 : ℤ) ^ a (k + 1) ∣ X a b σ Δ (b k) D k

variable {a b : ℕ → ℕ} {σ Δ : ℕ → ℤ} {D : ℤ} {k g : ℕ}

theorem ChainHyp.ne_zero (h : ChainHyp a b σ Δ D k g) :
    ∀ j ≤ k, X a b σ Δ (b k) D j ≠ 0 := by
  have key : ∀ d ≤ k, X a b σ Δ (b k) D (k - d) ≠ 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using X_last_ne_zero (a := a) (D := D) h.hk (h.hσ k h.hk le_rfl)
        (h.hΔ k h.hk le_rfl) h.hbm h.h3
    | succ d ih =>
      intro hd
      have e : k - d = (k - (d + 1)) + 1 := by omega
      have h1 := ih (by omega)
      rw [e] at h1
      exact (gap_step (j := k - (d + 1)) (g := g) (h.hσ _ (by omega) (by omega))
        (h.hΔ _ (by omega) (by omega)) (h.hgap _ (by omega) (by omega))
        (dvd_two h.hcong h.ham _ (by omega)) h1).1
  intro j hj
  have := key (k - j) (by omega)
  rwa [show k - (k - j) = j by omega] at this

theorem ChainHyp.gap (h : ChainHyp a b σ Δ D k g) (j : ℕ) (hj : j < k) :
    padicValInt 2 (X a b σ Δ (b k) D j) + g < padicValInt 2 (X a b σ Δ (b k) D (j + 1)) :=
  (gap_step (j := j) (g := g) (h.hσ _ (by omega) (by omega))
    (h.hΔ _ (by omega) (by omega)) (h.hgap _ (by omega) (by omega))
    (dvd_two h.hcong h.ham _ (by omega)) (h.ne_zero (j + 1) (by omega))).2

theorem ChainHyp.xvec_ne_zero (h : ChainHyp a b σ Δ D k g) (j : Fin (k + 1)) :
    xvec a b σ Δ D k j ≠ 0 :=
  h.ne_zero j (by omega)

theorem ChainHyp.xvec_gap (h : ChainHyp a b σ Δ D k g) (i j : Fin (k + 1))
    (hij : (i : ℕ) + 1 = j) :
    padicValInt 2 (xvec a b σ Δ D k i) + g < padicValInt 2 (xvec a b σ Δ D k j) := by
  unfold xvec
  rw [← hij]
  exact h.gap i (by omega)

theorem abs_term (hσ : σ i = 1 ∨ σ i = -1) (B : ℕ) :
    |term a b σ Δ B i| = 2 ^ a i * 3 ^ (B - b i) * |Δ i| := by
  unfold term
  rcases hσ with hs | hs <;> rw [hs] <;> simp [abs_mul]

/-- The product of the forms: `P(x₀) ≤ |D| / 2^N · Π |Δᵢ|` (effsep step 5; telescoping). -/
theorem ChainHyp.pprod_le (h : ChainHyp a b σ Δ D k g) :
    Pprod (fun j => Lq j) (fun j => Eq j) (fun j => Eq j) (xvec a b σ Δ D k) ≤
      |(D : ℝ)| / 2 ^ a (k + 1) * ∏ i ∈ Icc 1 k, |(Δ i : ℝ)| := by
  set x := xvec a b σ Δ D k with hx
  set N := a (k + 1)
  unfold Pprod
  simp only [Eq_dot]
  rw [Fin.prod_univ_succ (f := fun j => |((Lq j ⬝ᵥ (((↑) : ℤ → ℚ) ∘ x) : ℚ) : ℝ)|),
    Fin.prod_univ_castSucc (f := fun j => ((padicNorm 2 ((x j : ℤ) : ℚ) : ℚ) : ℝ)),
    Fin.prod_univ_succ (f := fun j => ((padicNorm 3 ((x j : ℤ) : ℚ) : ℚ) : ℝ))]
  simp only [Lq_dot_zero, Lq_dot_succ]
  set p2 := fun j => ((padicNorm 2 ((x j : ℤ) : ℚ) : ℚ) : ℝ)
  set p3 := fun j => ((padicNorm 3 ((x j : ℤ) : ℚ) : ℚ) : ℝ)
  have hshift : ∏ i ∈ Icc 1 k, |(Δ i : ℝ)| = ∏ i : Fin k, |(Δ ((i : ℕ) + 1) : ℝ)| := by
    rw [Fin.prod_univ_eq_prod_range (fun i => |(Δ (i + 1) : ℝ)|) k, Finset.range_eq_Ico,
      Finset.prod_Ico_add' (fun i => |(Δ i : ℝ)|) 0 k 1]
    rw [Finset.Ico_add_one_right_eq_Icc]
  rw [hshift]
  have hre : |(((x 0 : ℤ) : ℚ) : ℝ)| * (∏ i : Fin k,
        |((((x i.succ : ℤ) : ℚ) - ((x i.castSucc : ℤ) : ℚ) : ℚ) : ℝ)|) *
      ((∏ i : Fin k, p2 i.castSucc) * p2 (Fin.last k) * (p3 0 * ∏ i : Fin k, p3 i.succ)) =
      (|((x 0 : ℤ) : ℝ)| * p2 (Fin.last k) * p3 0) *
        ∏ i : Fin k, (|((x i.succ - x i.castSucc : ℤ) : ℝ)| * p2 i.castSucc * p3 i.succ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    push_cast
    ring
  rw [hre]
  have hc0 : 0 ≤ |(D : ℝ)| / 2 ^ N := by positivity
  apply mul_le_mul _ _ (prod_nonneg fun i _ => mul_nonneg (mul_nonneg (abs_nonneg _)
    (by simp only [p2]; exact_mod_cast padicNorm.nonneg _))
    (by simp only [p3]; exact_mod_cast padicNorm.nonneg _)) hc0
  · -- the factor `j = 0`
    simp only [p2, p3, hx, xvec, Fin.val_zero, Fin.val_last]
    refine factor_le (α := N) (β := b k) ?_ h.hcong ?_
    · rw [X_zero]; push_cast; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ b k)]
      field_simp; rfl
    · rw [X_zero]; exact dvd_mul_right _ _
  · refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (mul_nonneg (abs_nonneg _)
      (by simp only [p2]; exact_mod_cast padicNorm.nonneg _))
      (by simp only [p3]; exact_mod_cast padicNorm.nonneg _)) (fun i _ => ?_)
    simp only [p2, p3, hx, xvec, Fin.val_succ, Fin.val_castSucc]
    refine factor_le (α := a ((i : ℕ) + 1)) (β := b k - b ((i : ℕ) + 1)) ?_
      (dvd_two h.hcong h.ham _ (by omega)) (dvd_three h.hbm _ (by omega))
    rw [X_succ, show X a b σ Δ (b k) D i - term a b σ Δ (b k) (i + 1) - X a b σ Δ (b k) D i =
      -term a b σ Δ (b k) (i + 1) by ring]
    have := abs_term (a := a) (b := b) (Δ := Δ) (h.hσ ((i : ℕ) + 1) (by omega) (by omega)) (b k)
    rw [Int.cast_neg, abs_neg, ← Int.cast_abs, this]
    push_cast; exact le_rfl

/-- The sup norm: `‖x₀‖ ≤ 3^{b_k} (|D| + k 2^N)`. -/
theorem ChainHyp.nrm_le (h : ChainHyp a b σ Δ D k g) :
    nrm (xvec a b σ Δ D k) ≤ (3 : ℝ) ^ b k * (|(D : ℝ)| + k * 2 ^ a (k + 1)) := by
  have hT : ∀ i ∈ Icc 1 k, |term a b σ Δ (b k) i| ≤ 3 ^ b k * 2 ^ a (k + 1) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [abs_term (h.hσ i hi.1 hi.2)]
    have h1 : (2 : ℤ) ^ a i * |Δ i| < 2 ^ a (i + 1) := by
      have := h.hgap i hi.1 hi.2
      calc (2 : ℤ) ^ a i * |Δ i| ≤ 2 ^ (a i + g) * |Δ i| :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)
        _ < _ := this
    have h2 : (2 : ℤ) ^ a (i + 1) ≤ 2 ^ a (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (h.ham _ _ (by omega) (by omega) le_rfl)
    have h3 : (3 : ℤ) ^ (b k - b i) ≤ 3 ^ b k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    calc (2 : ℤ) ^ a i * 3 ^ (b k - b i) * |Δ i| = 3 ^ (b k - b i) * (2 ^ a i * |Δ i|) := by ring
      _ ≤ 3 ^ b k * 2 ^ a (k + 1) :=
        mul_le_mul h3 (h1.le.trans h2) (by positivity) (by positivity)
  have hj : ∀ j : Fin (k + 1), |xvec a b σ Δ D k j| ≤ 3 ^ b k * (|D| + k * 2 ^ a (k + 1)) := by
    intro j
    unfold xvec X
    have hs : |∑ i ∈ Icc 1 (j : ℕ), term a b σ Δ (b k) i| ≤ k * (3 ^ b k * 2 ^ a (k + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl
        (show (j : ℕ) ≤ k by omega)) (fun _ _ _ => abs_nonneg _)).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ hT).trans ?_
      simp
    calc |3 ^ b k * D - ∑ i ∈ Icc 1 (j : ℕ), term a b σ Δ (b k) i|
        ≤ |3 ^ b k * D| + |∑ i ∈ Icc 1 (j : ℕ), term a b σ Δ (b k) i| := abs_sub _ _
      _ ≤ 3 ^ b k * |D| + k * (3 ^ b k * 2 ^ a (k + 1)) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 3 ^ b k)]; linarith
      _ = _ := by ring
  unfold nrm
  have : (⨆ j, |xvec a b σ Δ D k j|) ≤ 3 ^ b k * (|D| + k * 2 ^ a (k + 1)) := ciSup_le hj
  exact_mod_cast this

end Vector

/-! ## Part 4. The contradiction from `lemmaS` and Lemma T (ledger `EffectiveSeparationCore`) -/

/-- **Core of Theorem S-eff in chain form.** A violation with all differences nonzero
(`ChainHyp`) is impossible once the scale inequalities hold. CONDITIONAL on `hS`. -/
theorem chain_false (hS : SchmidtSubspaceEffective) {a b : ℕ → ℕ} {σ Δ : ℕ → ℤ} {D : ℤ}
    {k g : ℕ} (h : ChainHyp a b σ Δ D k g) (t : ℕ) {A Bb : ℝ}
    (hg : Real.exp (4 ^ (k + 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (1 + 0)) ≤ (2 : ℝ) ^ g)
    (hP : |(D : ℝ)| / 2 ^ a (k + 1) * ∏ i ∈ Icc 1 k, |(Δ i : ℝ)| ≤ Real.exp (-A))
    (hN : (3 : ℝ) ^ b k * (|(D : ℝ)| + k * 2 ^ a (k + 1)) ≤ Real.exp Bb)
    (hab : (((k + 1 : ℕ) : ℝ) + 1 / (t + 1)) *
        (Cst (k + 1) (forms (k + 1)).card t * (1 + 0 + Real.log 6)) + Bb / (t + 1) < A) :
    False :=
  no_small_product_of_gap_exp hS (forms (k + 1)) rfl (forms_height _) (fun j => Lq j)
    (fun j => Eq j) (fun j => Eq j)
    (fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
    (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
    (Lq_linearIndependent _) (coordE_linearIndependent _) (coordE_linearIndependent _) t
    h.xvec_ne_zero h.xvec_gap hg (h.pprod_le.trans hP) (h.nrm_le.trans hN) hab

/-! ## Part 5. Monotonicity helpers and the constant -/

theorem mono_of_succ {f : ℕ → ℕ} {lo hi : ℕ} (h : ∀ i, lo ≤ i → i < hi → f i ≤ f (i + 1)) :
    ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → f i ≤ f j := by
  intro i j hlo hij hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega) (by omega))

theorem Cst_mono {n n' R R' : ℕ} (t : ℕ) (hn : n ≤ n') (hR : R ≤ R') : Cst n R t ≤ Cst n' R' t := by
  unfold Cst
  apply pow_le_pow_right₀ (by norm_num)
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  calc (16 * (n + R + 1)) ^ (3 * n + 37) ≤ (16 * (n' + R' + 1)) ^ (3 * n + 37) :=
        Nat.pow_le_pow_left (by omega) _
    _ ≤ (16 * (n' + R' + 1)) ^ (3 * n' + 37) := Nat.pow_le_pow_right (by omega) (by omega)

/-- The Subspace parameter `t(R, C, ε′) = ⌈4(R + 5C)/ε′⌉`. -/
noncomputable def tpar (R C : ℕ) (ε' : ℝ) : ℕ := ⌈4 * ((R : ℝ) + 5 * C) / ε'⌉₊

/-- **The explicit threshold** `m₁(R, C, ε, ε′)`:
`max(1, 2·4^{R+1}(R+2)²/ε, 4(R+2)·C(R+1, 2R+2, t)(1 + log 6)/ε′ + 1)`, with
`C(n, R, t) = 2^{(16(n+R+1))^{3n+37}(t+1)⁴(⌊log₂(2(t+1))⌋+1)³}` (`RunArcLemmaS.Cst`) and
`t = tpar R C ε′`. -/
noncomputable def m₁ (R C : ℕ) (ε ε' : ℝ) : ℝ :=
  max 1 (max (2 * 4 ^ (R + 1) * ((R : ℝ) + 2) ^ 2 / ε)
    (4 * ((R : ℝ) + 2) * (Cst (R + 1) (2 * R + 2) (tpar R C ε') * (1 + Real.log 6)) / ε' + 1))

/-- The scale inequalities at every `m ≥ m₁` (pure real arithmetic). -/
theorem scale_conditions {R C k card : ℕ} (hk : k ≤ R) (hcard : card ≤ 2 * (k + 1)) {ε ε' : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') {m : ℕ} (hm : m₁ R C ε ε' ≤ m) :
    Real.exp (4 ^ (k + 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (1 + 0)) ≤ (2 : ℝ) ^ ⌊ε * m⌋₊ ∧
    (((k + 1 : ℕ) : ℝ) + 1 / (tpar R C ε' + 1)) *
        (Cst (k + 1) card (tpar R C ε') * (1 + 0 + Real.log 6)) +
      (Real.log ((R : ℝ) + 1) + C * m * Real.log 6) / (tpar R C ε' + 1) <
      ε' * m * Real.log 2 := by
  set t := tpar R C ε'
  have hm1 : (1 : ℝ) ≤ m := le_trans (le_max_left _ _) hm
  have hmG : 2 * 4 ^ (R + 1) * ((R : ℝ) + 2) ^ 2 / ε ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hmK : 4 * ((R : ℝ) + 2) * (Cst (R + 1) (2 * R + 2) t * (1 + Real.log 6)) / ε' + 1 ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hkR : (k : ℝ) ≤ R := by exact_mod_cast hk
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  constructor
  · -- Lemma T condition
    set g := ⌊ε * m⌋₊
    have hg1 : ε * m < g + 1 := Nat.lt_floor_add_one _
    have hG0 : 2 * 4 ^ (R + 1) * ((R : ℝ) + 2) ^ 2 ≤ ε * m := by
      rw [div_le_iff₀ hε] at hmG; linarith
    have hG : 4 ^ (k + 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 ^ (R + 1) * ((R : ℝ) + 2) ^ 2 := by
      push_cast
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) _ (by positivity)
        (by positivity)
      nlinarith
    have h16 : (16 : ℝ) ≤ 4 ^ (R + 1) * ((R : ℝ) + 2) ^ 2 := by
      have a1 : (4 : ℝ) ≤ 4 ^ (R + 1) := by
        calc (4 : ℝ) = 4 ^ 1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      have a2 : (4 : ℝ) ≤ ((R : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith
    have hgl : 4 ^ (R + 1) * ((R : ℝ) + 2) ^ 2 ≤ g * Real.log 2 := by nlinarith
    have e2 : (2 : ℝ) ^ g = Real.exp (g * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e2, Real.exp_le_exp]
    linarith
  · have hK0 : 0 ≤ Cst (k + 1) card t * (1 + 0 + Real.log 6) := by
      have : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
      have : 0 ≤ Cst (k + 1) card t := by unfold Cst; positivity
      positivity
    have hKle : Cst (k + 1) card t * (1 + 0 + Real.log 6) ≤
        Cst (R + 1) (2 * R + 2) t * (1 + Real.log 6) := by
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (Cst_mono t (by omega) (by omega))
        (by have := Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num); linarith)
    have ht1 : (0 : ℝ) < t + 1 := by positivity
    have hfirst : (((k + 1 : ℕ) : ℝ) + 1 / (t + 1)) *
        (Cst (k + 1) card t * (1 + 0 + Real.log 6)) ≤
        ((R : ℝ) + 2) * (Cst (R + 1) (2 * R + 2) t * (1 + Real.log 6)) := by
      have : ((k + 1 : ℕ) : ℝ) + 1 / (t + 1) ≤ (R : ℝ) + 2 := by
        push_cast
        have : 1 / ((t : ℝ) + 1) ≤ 1 := by
          rw [div_le_one ht1]; have := Nat.cast_nonneg (α := ℝ) t; linarith
        linarith
      exact mul_le_mul this hKle hK0 (by positivity)
    have hsecond : (Real.log ((R : ℝ) + 1) + C * m * Real.log 6) / (t + 1) ≤ ε' * m / 4 := by
      have hl1 : Real.log ((R : ℝ) + 1) ≤ R := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < R + 1 by positivity); linarith
      have hl6 : Real.log 6 ≤ 5 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
      have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      have hnum : Real.log ((R : ℝ) + 1) + C * m * Real.log 6 ≤ ((R : ℝ) + 5 * C) * m := by
        have : (C : ℝ) * m * Real.log 6 ≤ C * m * 5 :=
          mul_le_mul_of_nonneg_left hl6 (by positivity)
        nlinarith
      have ht : 4 * ((R : ℝ) + 5 * C) / ε' ≤ t := Nat.le_ceil _
      have ht' : 4 * ((R : ℝ) + 5 * C) ≤ ε' * (t + 1) := by
        rw [div_le_iff₀ hε'] at ht; nlinarith
      rw [div_le_iff₀ ht1]
      have hm0 : (0 : ℝ) ≤ m := by linarith
      nlinarith
    have hthird : ((R : ℝ) + 2) * (Cst (R + 1) (2 * R + 2) t * (1 + Real.log 6)) < ε' * m / 4 := by
      have h1 : 4 * ((R : ℝ) + 2) * (Cst (R + 1) (2 * R + 2) t * (1 + Real.log 6)) / ε' < m := by
        linarith
      rw [div_lt_iff₀ hε'] at h1
      linarith
    have hfin : ε' * m / 2 < ε' * m * Real.log 2 := by
      have : 0 < ε' * m := by positivity
      nlinarith
    linarith

/-! ## Part 6. The sublist reduction (effsep step 1) -/

section Idx

/-- The increasing enumeration of `S`, padded: `e 0 = 0`, `e j` = the `j`-th element of `S`
for `1 ≤ j ≤ #S`, and `e j = r + 1` beyond. -/
noncomputable def idx (S : Finset ℕ) (r j : ℕ) : ℕ :=
  if j = 0 then 0 else if j ≤ S.card then Nat.nth (· ∈ S) (j - 1) else r + 1

variable {S : Finset ℕ} {r : ℕ}

theorem finite_S (S : Finset ℕ) : (Set.ofPred (· ∈ S)).Finite := S.finite_toSet

theorem card_finite_S (S : Finset ℕ) : (finite_S S).toFinset.card = S.card := by
  congr 1; ext; simp

theorem idx_zero : idx S r 0 = 0 := by simp [idx]

theorem idx_last : idx S r (S.card + 1) = r + 1 := by simp [idx]

theorem idx_mem {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ S.card) : idx S r j ∈ S := by
  have hne : j ≠ 0 := by omega
  simp only [idx, hne, h2, ite_false, ite_true]
  exact Nat.nth_mem_of_lt_card (p := (· ∈ S)) (finite_S S)
    (by rw [card_finite_S]; omega)

theorem idx_lt (hS : S ⊆ Icc 1 r) {i j : ℕ} (hij : i < j) (hj : j ≤ S.card + 1) :
    idx S r i < idx S r j := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    rw [idx_zero]
    rcases Nat.lt_or_ge S.card j with hjc | hjc
    · rw [show j = S.card + 1 by omega, idx_last]; omega
    · have := (Finset.mem_Icc.mp (hS (idx_mem (r := r) (by omega) hjc))).1; omega
  · rcases Nat.lt_or_ge S.card j with hjc | hjc
    · rw [show j = S.card + 1 by omega, idx_last]
      have := (Finset.mem_Icc.mp (hS (idx_mem (r := r) (j := i) (by omega) (by omega)))).2
      omega
    · have hi0 : i ≠ 0 := by omega
      have hj0 : j ≠ 0 := by omega
      simp only [idx, hi0, hj0, hjc, show i ≤ S.card by omega, ite_false, ite_true]
      exact Nat.nth_lt_nth_of_lt_card (p := (· ∈ S)) (finite_S S) (by omega)
        (by rw [card_finite_S]; omega)

theorem idx_le (hS : S ⊆ Icc 1 r) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.card + 1) :
    idx S r i ≤ idx S r j := by
  rcases hij.lt_or_eq with h | h
  · exact (idx_lt hS h hj).le
  · rw [h]

theorem image_idx : (Icc 1 S.card).image (idx S r) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact idx_mem (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  · intro hx
    obtain ⟨n, hn, hnx⟩ := Nat.exists_lt_card_finite_nth_eq (p := (· ∈ S)) (finite_S S) hx
    rw [card_finite_S] at hn
    refine mem_image.mpr ⟨n + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp only [idx, Nat.add_one_ne_zero, ite_false, show n + 1 ≤ S.card by omega, ite_true,
      Nat.add_sub_cancel]
    exact hnx

theorem idx_injOn (hS : S ⊆ Icc 1 r) : Set.InjOn (idx S r) (Icc 1 S.card : Set ℕ) := by
  intro i hi j hj hij
  simp only [coe_Icc, Set.mem_Icc] at hi hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact absurd hij (idx_lt hS h (by omega)).ne
  · exact absurd hij (idx_lt hS h (by omega)).ne'

end Idx

/-- Circular distance of `z ∈ ℤ/Qℤ` from `0`: `min(z, Q − z)` on least residues. -/
def circDist {Q : ℕ} (z : ZMod Q) : ℕ := min z.val (Q - z.val)

theorem exists_of_circDist_le {Q : ℕ} [NeZero Q] {z : ZMod Q} {q : ℕ} (h : circDist z ≤ q) :
    ∃ D : ℤ, |D| ≤ q ∧ (D : ZMod Q) = z := by
  have hlt := ZMod.val_lt z
  unfold circDist at h
  rcases le_total z.val (Q - z.val) with h1 | h1
  · rw [min_eq_left h1] at h
    refine ⟨z.val, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h, ?_⟩
    simp
  · rw [min_eq_right h1] at h
    refine ⟨(z.val : ℤ) - Q, ?_, ?_⟩
    · rw [abs_of_nonpos (by omega)]; omega
    · simp

/-- The coefficient `𝔠ᵢ = σᵢ 2^{aᵢ} 3^{−bᵢ}` in `ℤ/2^Nℤ`. -/
noncomputable def coef (N : ℕ) (σ : ℕ → ℤ) (a b : ℕ → ℕ) (i : ℕ) : ZMod (2 ^ N) :=
  (σ i : ZMod (2 ^ N)) * 2 ^ a i * ((3 ^ b i : ℕ) : ZMod (2 ^ N))⁻¹

theorem three_pow_mul_coef {N B bi : ℕ} (h : bi ≤ B) :
    ((3 : ZMod (2 ^ N)) ^ B) * ((3 ^ bi : ℕ) : ZMod (2 ^ N))⁻¹ = 3 ^ (B - bi) := by
  have hcop : Nat.Coprime (3 ^ bi) (2 ^ N) := Nat.Coprime.pow _ _ (by norm_num)
  have h1 := ZMod.coe_mul_inv_eq_one (3 ^ bi) hcop
  rw [show B = (B - bi) + bi by omega, pow_add, mul_assoc]
  push_cast at h1 ⊢
  rw [h1, mul_one, Nat.add_sub_cancel]

/-! ## Part 7. Theorem S-eff -/

set_option maxHeartbeats 800000 in
/-- **Theorem S-eff (effsub §4; critics 390, 392, 475, 476). CONDITIONAL on
`SchmidtSubspaceEffective` (lsernau/abc-lean `schmidt_subspace_effective`, as a hypothesis).**

`lem_rate_separation` (tex L661) for `p = 2`, `p′ = 3`, with an explicit threshold: for every
`m ≥ m₁(R, C, ε, ε′)`, all data with `r ≤ R` coefficients `𝔠ᵢ = σᵢ 2^{aᵢ} 3^{−bᵢ}`
(`σᵢ = ±1`), `0 ≤ a₁ ≤ ⋯ ≤ a_{r+1}`, `0 = b₀ ≤ b₁ ≤ ⋯ ≤ b_r`, exponents `≤ C m`,
`Q = 2^{a_{r+1}}`, `q ∣ Q`, `h = log₂(Q/q)`, intervals of `Hᵢ ≥ 2` consecutive integers with
`log₂ Hᵢ ≤ min((a_{i+1} − aᵢ) log₂ 2, (bᵢ − b_{i−1}) log₂ 3) − εm` and
`Σ log₂ Hᵢ ≤ h − ε′m`: the sums `Σ 𝔠ᵢ nᵢ` at distinct tuples have circular distance `> q`
modulo `Q`. (`b₀ = 0` is the tex convention; the proof does not need it.) -/
theorem separation_effective (hS : SchmidtSubspaceEffective) (R C : ℕ) {ε ε' : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') {m : ℕ} (hm : m₁ R C ε ε' ≤ m)
    {r : ℕ} (hr : r ≤ R) (σ : ℕ → ℤ) (a b : ℕ → ℕ)
    (hσ : ∀ i ∈ Icc 1 r, σ i = 1 ∨ σ i = -1)
    (ha : ∀ i ∈ Icc 1 r, a i ≤ a (i + 1)) (_hb0 : b 0 = 0)
    (hb : ∀ i ∈ Icc 1 r, b (i - 1) ≤ b i)
    (hN : a (r + 1) ≤ C * m) (hbr : b r ≤ C * m)
    {q : ℕ} (hq : 0 < q) (hqQ : q ∣ 2 ^ a (r + 1))
    (H : ℕ → ℕ) (hH : ∀ i ∈ Icc 1 r, 2 ≤ H i)
    (hwidth : ∀ i ∈ Icc 1 r, Real.logb 2 (H i) ≤
      min (((a (i + 1) : ℝ) - a i) * Real.logb 2 2) (((b i : ℝ) - b (i - 1)) * Real.logb 2 3) -
        ε * m)
    (hsum : ∑ i ∈ Icc 1 r, Real.logb 2 (H i) ≤
      Real.logb 2 ((2 : ℝ) ^ a (r + 1) / q) - ε' * m)
    (u n n' : ℕ → ℤ) (hn : ∀ i ∈ Icc 1 r, u i ≤ n i ∧ n i < u i + H i)
    (hn' : ∀ i ∈ Icc 1 r, u i ≤ n' i ∧ n' i < u i + H i)
    (hne : ∃ i ∈ Icc 1 r, n i ≠ n' i) :
    q < circDist (∑ i ∈ Icc 1 r, coef (a (r + 1)) σ a b i * n i -
      ∑ i ∈ Icc 1 r, coef (a (r + 1)) σ a b i * n' i) := by
  by_contra hcon
  push Not at hcon
  set N := a (r + 1) with hNdef
  have : NeZero (2 ^ N) := ⟨by positivity⟩
  obtain ⟨D, hDq, hDz⟩ := exists_of_circDist_le hcon
  set Δ : ℕ → ℤ := fun i => n i - n' i with hΔdef
  have hΔH : ∀ i ∈ Icc 1 r, |Δ i| < H i := by
    intro i hi
    have h1 := hn i hi; have h2 := hn' i hi
    simp only [hΔdef]; rw [abs_lt]; constructor <;> omega
  set S := (Icc 1 r).filter (fun i => Δ i ≠ 0) with hSdef
  have hSsub : S ⊆ Icc 1 r := filter_subset _ _
  set k := S.card with hkdef
  have hk1 : 1 ≤ k := by
    obtain ⟨i, hi, hni⟩ := hne
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, by simp only [hΔdef]; omega⟩⟩
  have hkr : k ≤ r := (card_le_card hSsub).trans (by simp)
  set e := idx S r with hedef
  -- monotonicity of `a` on `[1, r+1]` and of `b` on `[0, r]`
  have haM : ∀ i j, 1 ≤ i → i ≤ j → j ≤ r + 1 → a i ≤ a j :=
    mono_of_succ (fun i h1 h2 => ha i (mem_Icc.mpr ⟨h1, by omega⟩))
  have hbM : ∀ i j, 0 ≤ i → i ≤ j → j ≤ r → b i ≤ b j :=
    mono_of_succ (fun i _ h2 => by
      have := hb (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩); simpa using this)
  -- the index map
  have heS : ∀ j, 1 ≤ j → j ≤ k → e j ∈ S := fun j h1 h2 => idx_mem h1 h2
  have heI : ∀ j, 1 ≤ j → j ≤ k → e j ∈ Icc 1 r := fun j h1 h2 => hSsub (heS j h1 h2)
  have he_pos : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ e j := by
    intro j h1 h2
    rcases Nat.lt_or_ge k j with h | h
    · rw [show j = k + 1 by omega, hedef, idx_last]; omega
    · exact (mem_Icc.mp (heI j h1 h)).1
  have he_le : ∀ j, j ≤ k + 1 → e j ≤ r + 1 := by
    intro j h2
    rcases Nat.lt_or_ge k j with h | h
    · rw [show j = k + 1 by omega, hedef, idx_last]
    · rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, hedef, idx_zero]; omega
      · have := (mem_Icc.mp (heI j h0 h)).2; omega
  have he_le_r : ∀ j, j ≤ k → e j ≤ r := by
    intro j h
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, hedef, idx_zero]; omega
    · exact (mem_Icc.mp (heI j h0 h)).2
  have hek1 : e (k + 1) = r + 1 := idx_last
  set g := ⌊ε * m⌋₊ with hgdef
  have hgle : (g : ℝ) ≤ ε * m := Nat.floor_le (by positivity)
  -- per-index consequences of the width hypothesis
  have hHpos : ∀ i ∈ Icc 1 r, (0 : ℝ) < H i := fun i hi => by
    have := hH i hi; positivity
  have hgap0 : ∀ l ∈ Icc 1 r, (2 : ℤ) ^ (a l + g) * |Δ l| < 2 ^ a (l + 1) := by
    intro l hl
    have hw := (hwidth l hl).trans (sub_le_sub_right (min_le_left _ _) _)
    rw [Real.logb_self_eq_one (by norm_num), mul_one] at hw
    have hH2 : (H l : ℝ) ≤ (2 : ℝ) ^ (((a (l + 1) : ℝ) - a l) - ε * m) :=
      (Real.logb_le_iff_le_rpow (by norm_num) (hHpos l hl)).mp hw
    have hΔ' : (|Δ l| : ℝ) < H l := by exact_mod_cast hΔH l hl
    have : (2 : ℝ) ^ (a l + g) * |(Δ l : ℝ)| < 2 ^ a (l + 1) := by
      calc (2 : ℝ) ^ (a l + g) * |(Δ l : ℝ)| < 2 ^ (a l + g) * (H l : ℝ) :=
            mul_lt_mul_of_pos_left (by exact_mod_cast hΔ') (by positivity)
        _ ≤ 2 ^ (a l + g) * (2 : ℝ) ^ (((a (l + 1) : ℝ) - a l) - ε * m) :=
            mul_le_mul_of_nonneg_left hH2 (by positivity)
        _ = (2 : ℝ) ^ (((a l + g : ℕ) : ℝ) + (((a (l + 1) : ℝ) - a l) - ε * m)) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ ((a (l + 1) : ℕ) : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            push_cast; linarith
        _ = 2 ^ a (l + 1) := Real.rpow_natCast _ _
    exact_mod_cast this
  have h30 : ∀ l ∈ Icc 1 r, |Δ l| < (3 : ℤ) ^ (b l - b (l - 1)) := by
    intro l hl
    have hw := (hwidth l hl).trans (sub_le_sub_right (min_le_right _ _) _)
    have hH3 : (H l : ℝ) ≤ (2 : ℝ) ^ (((b l : ℝ) - b (l - 1)) * Real.logb 2 3 - ε * m) :=
      (Real.logb_le_iff_le_rpow (by norm_num) (hHpos l hl)).mp hw
    have hbl : b (l - 1) ≤ b l := hb l hl
    have e3 : (2 : ℝ) ^ (((b l : ℝ) - b (l - 1)) * Real.logb 2 3) = 3 ^ (b l - b (l - 1)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
        (by norm_num), ← Nat.cast_sub hbl, Real.rpow_natCast]
    have : (|Δ l| : ℝ) < 3 ^ (b l - b (l - 1)) := by
      calc (|Δ l| : ℝ) < H l := by exact_mod_cast hΔH l hl
        _ ≤ _ := hH3
        _ ≤ (2 : ℝ) ^ (((b l : ℝ) - b (l - 1)) * Real.logb 2 3) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        _ = _ := e3
    exact_mod_cast this
  -- the congruence
  have hz : (D : ZMod (2 ^ N)) = ∑ i ∈ Icc 1 r, coef N σ a b i * ((Δ i : ℤ) : ZMod (2 ^ N)) := by
    rw [hDz, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [hΔdef]; push_cast; ring
  have hzS : ∑ i ∈ Icc 1 r, coef N σ a b i * ((Δ i : ℤ) : ZMod (2 ^ N)) =
      ∑ j ∈ Icc 1 k, coef N σ a b (e j) * ((Δ (e j) : ℤ) : ZMod (2 ^ N)) := by
    rw [← Finset.sum_filter_of_ne (p := fun i => Δ i ≠ 0) (fun i _ h => by
      intro h0; apply h; rw [h0]; simp)]
    rw [← hSdef]
    conv_lhs => rw [← image_idx (S := S) (r := r)]
    rw [sum_image (idx_injOn hSsub)]
  set B := b (e k) with hBdef
  have hbB : ∀ j, j ≤ k → b (e j) ≤ B := fun j hj =>
    hbM _ _ (Nat.zero_le _) (idx_le hSsub hj (by omega)) (he_le_r k le_rfl)
  have hX0 : ((X (a ∘ e) (b ∘ e) (σ ∘ e) (Δ ∘ e) B D k : ℤ) : ZMod (2 ^ N)) = 0 := by
    simp only [X, term, Function.comp_apply]
    push_cast
    rw [hz, hzS, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk := (mem_Icc.mp hj).2
    unfold coef
    rw [show (3 : ZMod (2 ^ N)) ^ B * ((σ (e j) : ZMod (2 ^ N)) * 2 ^ a (e j) *
        ((3 ^ b (e j) : ℕ) : ZMod (2 ^ N))⁻¹ * ((Δ (e j) : ℤ) : ZMod (2 ^ N))) =
        (σ (e j) : ZMod (2 ^ N)) * 2 ^ a (e j) *
        ((3 : ZMod (2 ^ N)) ^ B * ((3 ^ b (e j) : ℕ) : ZMod (2 ^ N))⁻¹) *
        ((Δ (e j) : ℤ) : ZMod (2 ^ N)) by ring, three_pow_mul_coef (hbB j hjk)]
    ring
  have hcong : (2 : ℤ) ^ (a ∘ e) (k + 1) ∣ X (a ∘ e) (b ∘ e) (σ ∘ e) (Δ ∘ e) ((b ∘ e) k) D k := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hX0
    simp only [Function.comp_apply, hek1]
    push_cast at this
    exact this
  -- the chain hypotheses
  have hchain : ChainHyp (a ∘ e) (b ∘ e) (σ ∘ e) (Δ ∘ e) D k g := by
    refine ⟨hk1, fun i h1 h2 => hσ _ (heI i h1 h2),
      fun i h1 h2 => (mem_filter.mp (heS i h1 h2)).2, ?_, ?_, ?_, ?_, hcong⟩
    · intro i j h1 hij hj
      exact haM _ _ (he_pos i h1 (by omega)) (idx_le hSsub hij hj) (he_le j hj)
    · intro i j hij hj
      exact hbM _ _ (Nat.zero_le _) (idx_le hSsub hij (by omega)) (he_le_r j hj)
    · intro i h1 h2
      have hl := heI i h1 h2
      have hlt : e i < e (i + 1) := idx_lt hSsub (by omega) (by omega)
      calc (2 : ℤ) ^ ((a ∘ e) i + g) * |(Δ ∘ e) i| < 2 ^ a (e i + 1) := hgap0 _ hl
        _ ≤ 2 ^ (a ∘ e) (i + 1) := pow_le_pow_right₀ (by norm_num)
            (haM _ _ (by omega) (by omega) (he_le (i + 1) (by omega)))
    · have hl := heI k hk1 le_rfl
      have hlt : e (k - 1) < e k := idx_lt hSsub (by omega) (by omega)
      have hb' : b (e (k - 1)) ≤ b (e k - 1) :=
        hbM _ _ (Nat.zero_le _) (by omega) (by have := (mem_Icc.mp hl).2; omega)
      calc |(Δ ∘ e) k| < (3 : ℤ) ^ (b (e k) - b (e k - 1)) := h30 _ hl
        _ ≤ 3 ^ ((b ∘ e) k - (b ∘ e) (k - 1)) := pow_le_pow_right₀ (by norm_num)
            (by simp only [Function.comp_apply]; omega)
  -- the scale inequalities
  obtain ⟨hg, hab⟩ := scale_conditions (C := C) (card := (forms (k + 1)).card)
    (hkr.trans hr) (card_forms_le _) hε hε' hm
  have hqN : (q : ℝ) ≤ 2 ^ N := by
    have := Nat.le_of_dvd (by positivity) hqQ; exact_mod_cast this
  have hDq' : |(D : ℝ)| ≤ q := by exact_mod_cast hDq
  -- the product bound
  have hP : |(D : ℝ)| / 2 ^ (a ∘ e) (k + 1) * ∏ i ∈ Icc 1 k, |((Δ ∘ e) i : ℝ)| ≤
      Real.exp (-(ε' * m * Real.log 2)) := by
    simp only [Function.comp_apply, hek1]
    have e1 : ∏ i ∈ Icc 1 k, |(Δ (e i) : ℝ)| = ∏ i ∈ S, |(Δ i : ℝ)| := by
      conv_rhs => rw [← image_idx (S := S) (r := r)]
      rw [prod_image (idx_injOn hSsub)]
    have e2 : ∏ i ∈ S, |(Δ i : ℝ)| ≤ ∏ i ∈ Icc 1 r, (H i : ℝ) := by
      refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
        (fun i hi => (by exact_mod_cast (hΔH i (hSsub hi)).le :
          |(Δ i : ℝ)| ≤ (H i : ℝ)))).trans ?_
      refine Finset.prod_le_prod_of_subset_of_one_le₀ hSsub (fun i hi => (hHpos i (hSsub hi)).le)
        (fun i hi _ => ?_)
      have := hH i hi; exact_mod_cast (by omega : 1 ≤ H i)
    set P := ∏ i ∈ Icc 1 r, (H i : ℝ) with hPdef
    have hP0 : 0 < P := prod_pos fun i hi => hHpos i hi
    have hlogP : Real.logb 2 P = ∑ i ∈ Icc 1 r, Real.logb 2 (H i) :=
      Real.logb_prod _ _ fun i hi => (hHpos i hi).ne'
    have hY : (0 : ℝ) < 2 ^ N / q := by positivity
    have hPY : Real.logb 2 (P / (2 ^ N / q)) ≤ -(ε' * m) := by
      rw [Real.logb_div hP0.ne' hY.ne', hlogP]; linarith
    have hPY' := (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hP0 hY)).mp hPY
    rw [Real.rpow_def_of_pos (by norm_num)] at hPY'
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    calc |(D : ℝ)| / 2 ^ N * ∏ i ∈ Icc 1 k, |(Δ (e i) : ℝ)| ≤ q / 2 ^ N * P := by
          rw [e1]
          exact mul_le_mul (div_le_div_of_nonneg_right hDq' (by positivity)) e2
            (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = P / (2 ^ N / q) := by field_simp
      _ ≤ _ := by
          refine hPY'.trans (le_of_eq ?_); congr 1; ring
  -- the norm bound
  have hNrm : (3 : ℝ) ^ (b ∘ e) k * (|(D : ℝ)| + k * 2 ^ (a ∘ e) (k + 1)) ≤
      Real.exp (Real.log ((R : ℝ) + 1) + C * m * Real.log 6) := by
    simp only [Function.comp_apply, hek1]
    rw [Real.exp_add, Real.exp_log (by positivity),
      show (C : ℝ) * m * Real.log 6 = ((C * m : ℕ) : ℝ) * Real.log 6 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h3 : (3 : ℝ) ^ b (e k) ≤ 3 ^ (C * m) :=
      pow_le_pow_right₀ (by norm_num) ((hbM _ _ (Nat.zero_le _) (he_le_r k le_rfl) le_rfl).trans hbr)
    have h2 : (2 : ℝ) ^ N ≤ 2 ^ (C * m) := pow_le_pow_right₀ (by norm_num) hN
    have hkR : (k : ℝ) ≤ R := by exact_mod_cast hkr.trans hr
    have hin : |(D : ℝ)| + k * 2 ^ N ≤ ((R : ℝ) + 1) * 2 ^ (C * m) := by
      have : (k : ℝ) * 2 ^ N ≤ R * 2 ^ N := mul_le_mul_of_nonneg_right hkR (by positivity)
      nlinarith
    calc (3 : ℝ) ^ b (e k) * (|(D : ℝ)| + k * 2 ^ N) ≤ 3 ^ (C * m) * (((R : ℝ) + 1) * 2 ^ (C * m)) :=
          mul_le_mul h3 hin (by positivity) (by positivity)
      _ = ((R : ℝ) + 1) * 6 ^ (C * m) := by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]; ring
  exact chain_false hS hchain (tpar R C ε') hg hP hNrm hab

end CollatzConjecture.Ledger.SeparationEffective

#print axioms CollatzConjecture.Ledger.SeparationEffective.separation_effective
#print axioms CollatzConjecture.Ledger.SeparationEffective.chain_false
