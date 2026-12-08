import Mathlib

/-!
# Positive exponential kernels in the two-logarithm proof

Eric Merle, *One Obstruction, Three Faces*, Logs23, CC BY 4.0.
Source: https://github.com/ericmerle3789/one-obstruction-three-faces-lean/tree/cd92689908fabd161d06ffdb04b43bb83a5894e0/logs23/Logs23
Archive: https://doi.org/10.5281/zenodo.23498095
License: https://creativecommons.org/licenses/by/4.0/

This Principia port combines the upstream CauchyBinet, GenVandermonde, and
ExpKernel modules. It preserves Merle's mathematical statements and namespace
and adapts the import layout and proofs for Lean and Mathlib 4.36.
-/

/-!
# Logs23 · the Cauchy–Binet formula

`det (A * B) = ∑_Q det (A with the columns in Q) · det (B with the rows in Q)`, for `A : N × n`, `B : n × N`,
`Q` ranging over the `N`-element subsets of `Fin n`, listed in increasing order by `Finset.orderEmbOfFin`.
-/

namespace Logs23

open Matrix Finset Equiv

variable {R : Type*} [CommRing R]

/-- The `N`-element subsets of `Fin n`. -/
abbrev Subsets (N n : ℕ) := {Q : Finset (Fin n) // Q.card = N}

/-- The increasing enumeration of `Q`. -/
abbrev enum {N n : ℕ} (Q : Subsets N n) : Fin N → Fin n := fun i => Q.1.orderEmbOfFin Q.2 i

/-- `det (A * B)` as a sum over all maps `Fin N → Fin n`. -/
theorem det_mul_eq_sum_fun {N n : ℕ} (A : Matrix (Fin N) (Fin n) R) (B : Matrix (Fin n) (Fin N) R) :
    (A * B).det = ∑ f : Fin N → Fin n, (A.submatrix id f).det * ∏ j, B (f j) j := by
  simp only [det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum, submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem det_submatrix_eq_zero_of_not_injective {N n : ℕ} (A : Matrix (Fin N) (Fin n) R)
    {f : Fin N → Fin n} (hf : ¬ Function.Injective f) : (A.submatrix id f).det = 0 := by
  rw [Function.Injective] at hf
  push Not at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  exact det_zero_of_column_eq hne (fun k => by simp [hij])

theorem enum_injective {N n : ℕ} (Q : Subsets N n) : Function.Injective (enum Q) :=
  (Q.1.orderEmbOfFin Q.2).injective

theorem range_enum {N n : ℕ} (Q : Subsets N n) : Set.range (enum Q) = Q.1 :=
  Finset.range_orderEmbOfFin Q.1 Q.2

/-- **Cauchy–Binet.** -/
theorem det_mul_eq_sum_subsets {N n : ℕ} (A : Matrix (Fin N) (Fin n) R) (B : Matrix (Fin n) (Fin N) R) :
    (A * B).det = ∑ Q : Subsets N n, (A.submatrix id (enum Q)).det * (B.submatrix (enum Q) id).det := by
  set F : (Fin N → Fin n) → R := fun f => (A.submatrix id f).det * ∏ j, B (f j) j with hF
  -- the right side as a sum over pairs `(Q, σ)`
  have hR : ∀ Q : Subsets N n, (A.submatrix id (enum Q)).det * (B.submatrix (enum Q) id).det =
      ∑ σ : Perm (Fin N), F (enum Q ∘ σ) := by
    intro Q
    rw [det_apply' (B.submatrix (enum Q) id), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : A.submatrix id (enum Q ∘ σ) = (A.submatrix id (enum Q)).submatrix id σ := by
      ext i j; simp
    simp only [hF, h1, det_permute', submatrix_apply, id, Function.comp]
    ring
  rw [det_mul_eq_sum_fun, Finset.sum_congr rfl (fun Q _ => hR Q), ← Finset.sum_product']
  -- only injective maps contribute
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun f _ hf => by
    by_contra hinj
    exact hf (by simp [det_submatrix_eq_zero_of_not_injective A hinj]))]
  symm
  refine Finset.sum_bij (fun p _ => enum p.1 ∘ p.2) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (enum_injective p.1).comp p.2.injective
  · intro p _ q _ hpq
    have hQ : p.1 = q.1 := by
      apply Subtype.ext
      have := congrArg Set.range hpq
      simp only [Set.range_comp, Equiv.range_eq_univ, Set.image_univ] at this
      rw [range_enum, range_enum] at this
      exact_mod_cast this
    obtain ⟨Qp, σp⟩ := p
    obtain ⟨Qq, σq⟩ := q
    simp only at hQ
    subst hQ
    simp only [Prod.mk.injEq, true_and]
    ext i
    exact congrArg Fin.val (enum_injective Qp (congrFun hpq i))
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hcard : (Finset.univ.image f).card = N := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    set Q : Subsets N n := ⟨Finset.univ.image f, hcard⟩ with hQ
    have hmem : ∀ j, f j ∈ Q.1 := fun j => Finset.mem_image_of_mem f (Finset.mem_univ j)
    let τ : Fin N → Fin N := fun j => (Q.1.orderIsoOfFin Q.2).symm ⟨f j, hmem j⟩
    have hτ : ∀ j, enum Q (τ j) = f j := by
      intro j
      simp only [enum, τ]
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    have hτinj : Function.Injective τ := by
      intro a b hab
      apply hf
      rw [← hτ a, ← hτ b, hab]
    let σ : Perm (Fin N) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)
    refine ⟨(Q, σ), Finset.mem_univ _, ?_⟩
    funext j
    exact hτ j
  · intro p _
    rfl

end Logs23

/-!
# Logs23 · generalized Vandermonde determinants

For `0 < y_1 < … < y_N` and natural numbers `m_1 < … < m_N`, `det [y_j ^ m_k] > 0`.
Non-vanishing comes from Descartes' rule of signs (`Polynomial.roots_countP_pos_le_signVariations`): a nonzero
polynomial with at most `N` nonzero coefficients has at most `N − 1` positive roots. The sign is then constant on the
convex set of increasing positive tuples, and positive at `y_j = 2^(j+1)` (a Vandermonde determinant).
-/

namespace Logs23

open Matrix Finset Polynomial

/-- The number of sign variations of a list is at most its number of nonzero entries minus one. -/
theorem List.signVariations_le_length_filter (l : List ℝ) :
    l.signVariations ≤ (l.filter (· ≠ 0)).length - 1 := by
  unfold List.signVariations
  apply Nat.sub_le_sub_right
  refine ((List.destutter_sublist _ _).length_le).trans (le_of_eq ?_)
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp [sign_eq_zero_iff]

/-- A polynomial whose nonzero coefficients sit in `s` has at most `s.card − 1` sign variations. -/
theorem signVariations_le_of_support_subset (P : ℝ[X]) {s : Finset ℕ} (hs : P.support ⊆ s) :
    P.signVariations ≤ s.card - 1 := by
  refine (List.signVariations_le_length_filter _).trans (Nat.sub_le_sub_right ?_ 1)
  unfold Polynomial.coeffList
  rw [List.filter_map, List.length_map]
  set F := (List.range P.degree.succ).reverse.filter ((· ≠ 0) ∘ P.coeff) with hF
  have hnd : F.Nodup := by
    rw [hF]
    exact (List.nodup_reverse.mpr List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro i hi
  rw [List.mem_toFinset, hF, List.mem_filter] at hi
  apply hs
  rw [Polynomial.mem_support_iff]
  simpa using hi.2

/-- Generalized Vandermonde determinants with distinct positive nodes and distinct exponents do not vanish. -/
theorem det_genVandermonde_ne_zero {N : ℕ} {y : Fin N → ℝ} (hy : Function.Injective y) (hpos : ∀ j, 0 < y j)
    {m : Fin N → ℕ} (hm : Function.Injective m) : (Matrix.of fun k j => y j ^ m k).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  set P : ℝ[X] := ∑ k, C (c k) * X ^ (m k) with hP
  have hcoeff : ∀ k, P.coeff (m k) = c k := by
    intro k
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      have : m k ≠ m b := fun h => hb (hm h).symm
      simp [this]
    · simp
  have hsupp : P.support ⊆ Finset.univ.image m := by
    intro i hi
    rw [Polynomial.mem_support_iff, hP, Polynomial.finsetSum_coeff] at hi
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    rw [Polynomial.coeff_C_mul_X_pow] at hk
    by_cases hik : i = m k
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hik.symm⟩
    · simp [hik] at hk
  have hPne : P ≠ 0 := by
    intro hP0
    apply hc
    funext k
    rw [← hcoeff k, hP0, Polynomial.coeff_zero, Pi.zero_apply]
  have heval : ∀ j, P.IsRoot (y j) := by
    intro j
    have h := congrFun hcM j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
    rw [Polynomial.IsRoot, hP, Polynomial.eval_finsetSum]
    simpa using h
  -- `N` distinct positive roots
  have hle : (Finset.univ.val.map y) ≤ P.roots := by
    rw [Multiset.le_iff_subset (Multiset.Nodup.map hy Finset.univ.nodup)]
    intro x hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots hPne).mpr (heval j)
  have hcount : N ≤ P.roots.countP (0 < ·) := by
    calc N = (Finset.univ.val.map y).countP (0 < ·) := by
          rw [Multiset.countP_eq_card.mpr (fun x hx => by
            obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx
            exact hpos j)]
          simp
      _ ≤ P.roots.countP (0 < ·) := Multiset.countP_le_of_le _ hle
  have hsv := signVariations_le_of_support_subset P hsupp
  have hcard : (Finset.univ.image m).card ≤ N := by
    simpa using Finset.card_image_le (s := Finset.univ) (f := m)
  have hdesc := Polynomial.roots_countP_pos_le_signVariations P
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd (_root_.funext fun k => Fin.elim0 k) hc
    · exact h
  omega

/-- The value at the reference nodes `y_j = 2^(j+1)`. -/
theorem det_genVandermonde_ref_pos {N : ℕ} {m : Fin N → ℕ} (hm : StrictMono m) :
    0 < (Matrix.of fun k (j : Fin N) => ((2 : ℝ) ^ (j.1 + 1)) ^ m k).det := by
  set u : Fin N → ℝ := fun k => (2 : ℝ) ^ m k with hu
  have hmat : (Matrix.of fun k (j : Fin N) => ((2 : ℝ) ^ (j.1 + 1)) ^ m k) =
      Matrix.of fun k j => u k * Matrix.vandermonde u k j := by
    ext k j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, hu, ← pow_mul]
    ring_nf
  rw [hmat, Matrix.det_mul_column, Matrix.det_vandermonde]
  have hus : StrictMono u := fun a b hab => pow_lt_pow_right₀ (by norm_num) (hm hab)
  apply mul_pos
  · exact Finset.prod_pos fun k _ => by positivity
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j hj
    have : i < j := Finset.mem_Ioi.mp hj
    linarith [hus this]

/-- **Generalized Vandermonde determinants are positive** for increasing positive nodes and increasing exponents. -/
theorem det_genVandermonde_pos {N : ℕ} {y : Fin N → ℝ} (hy : StrictMono y) (hpos : ∀ j, 0 < y j)
    {m : Fin N → ℕ} (hm : StrictMono m) : 0 < (Matrix.of fun k j => y j ^ m k).det := by
  set y₀ : Fin N → ℝ := fun j => (2 : ℝ) ^ (j.1 + 1) with hy₀
  have hy₀s : StrictMono y₀ := fun a b hab => pow_lt_pow_right₀ (by norm_num) (by simpa using hab)
  set z : ℝ → Fin N → ℝ := fun t j => (1 - t) * y₀ j + t * y j with hz
  set g : ℝ → ℝ := fun t => (Matrix.of fun k j => z t j ^ m k).det with hg
  have hzs : ∀ t ∈ Set.Icc (0 : ℝ) 1, StrictMono (z t) ∧ ∀ j, 0 < z t j := by
    intro t ht
    obtain ⟨h0, h1⟩ := ht
    refine ⟨fun a b hab => ?_, fun j => ?_⟩
    · have ha := hy₀s hab
      have hb := hy hab
      simp only [hz]
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · simpa using ha
      · nlinarith
    · have : 0 < y₀ j := by positivity
      simp only [hz]
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · simpa using hpos j
      · nlinarith [hpos j]
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht =>
    det_genVandermonde_ne_zero (hzs t ht).1.injective (hzs t ht).2 hm.injective
  have hcont : Continuous g := by
    apply Continuous.matrix_det
    refine continuous_pi fun k => continuous_pi fun j => ?_
    simp only [hz, Matrix.of_apply]
    fun_prop
  have hg0 : 0 < g 0 := by
    simpa [hg, hz] using det_genVandermonde_ref_pos hm
  have hg1 : g 1 = (Matrix.of fun k j => y j ^ m k).det := by simp [hg, hz]
  rw [← hg1]
  by_contra hneg
  rw [not_lt] at hneg
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont.continuousOn ⟨hneg, hg0.le⟩
  exact hne t ht hgt

end Logs23

/-!
# Logs23 · the exponential kernel `det [exp (μ_i ζ_j)]`

For distinct positive `μ_i`, distinct positive `ζ_j` and `x ≥ 0`, the Cauchy–Binet expansion of `det [exp (μ_i x ζ_j)]`
(truncated exponential series, then `n → ∞`) has all its terms of the same sign (generalized Vandermonde
determinants). Hence
* `|det [exp (μ_i ζ_j)]| ≥ (∏_{m<N} 1/m!) |V(μ)| |V(ζ)|` (one term);
* `|det [exp (μ_i ζ_j)]| ≤ x^(−∑_{k<N} k) |det [exp (μ_i x ζ_j)]|` for `x ≥ 1` (termwise).
-/

namespace Logs23

open Matrix Finset Filter Topology Equiv
open scoped Nat

noncomputable section

/-- The Vandermonde product `∏_{i<j} (v_j − v_i)`. -/
def vprod {N : ℕ} (v : Fin N → ℝ) : ℝ := ∏ i : Fin N, ∏ j ∈ Ioi i, (v j - v i)

/-- `0 + 1 + ⋯ + (N − 1)`. -/
def tri (N : ℕ) : ℕ := ∑ k : Fin N, (k : ℕ)

/-- The sum of the elements of `Q`. -/
def esum {N n : ℕ} (Q : Subsets N n) : ℕ := ∑ k, (enum Q k : ℕ)

theorem val_le_of_strictMono {N n : ℕ} {f : Fin N → Fin n} (hf : StrictMono f) (k : Fin N) :
    (k : ℕ) ≤ f k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    have : ((f ⟨k, by omega⟩ : Fin n) : ℕ) < f ⟨k + 1, hk⟩ := h2
    simp only at h1 ⊢
    omega

theorem tri_le_esum {N n : ℕ} (Q : Subsets N n) : tri N ≤ esum Q :=
  Finset.sum_le_sum fun k _ => val_le_of_strictMono (Q.1.orderEmbOfFin Q.2).strictMono k

/-- Sign of a generalized Vandermonde determinant with distinct positive nodes: that of the permutation sorting
the nodes, for every increasing family of exponents. -/
theorem sign_mul_det_genVandermonde_pos {N : ℕ} {y : Fin N → ℝ} (hy : Function.Injective y)
    (hpos : ∀ j, 0 < y j) {e : Fin N → ℕ} (he : StrictMono e) :
    0 < ((Perm.sign (Tuple.sort y) : ℤ) : ℝ) * (Matrix.of fun k j => y j ^ e k).det := by
  set σ := Tuple.sort y
  have hmono : StrictMono (y ∘ σ) :=
    (Tuple.monotone_sort y).strictMono_of_injective (hy.comp σ.injective)
  have h := det_genVandermonde_pos hmono (fun j => hpos (σ j)) he
  have hsub : (Matrix.of fun k j => (y ∘ σ) j ^ e k) = (Matrix.of fun k j => y j ^ e k).submatrix id σ := by
    ext k j; simp
  rw [hsub, det_permute'] at h
  simpa using h

/-- The truncated matrices. -/
def Atr {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : Matrix (Fin N) (Fin n) ℝ := Matrix.of fun i m => μ i ^ (m : ℕ) / (m : ℕ)!

def Btr {N : ℕ} (ζ : Fin N → ℝ) (x : ℝ) (n : ℕ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun m j => (x * ζ j) ^ (m : ℕ)

/-- The kernel matrix. -/
def Ek {N : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => Real.exp (μ i * (x * ζ j))

theorem tendsto_Atr_mul_Btr {N : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) :
    Tendsto (fun n => Atr μ n * Btr ζ x n) atTop (𝓝 (Ek μ ζ x)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hs : HasSum (fun m : ℕ => (μ i * (x * ζ j)) ^ m / (m)!) (Real.exp (μ i * (x * ζ j))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h := hs.tendsto_sum_nat
  refine h.congr fun n => ?_
  simp only [Matrix.mul_apply, Atr, Btr, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun m => μ i ^ m / (m)! * (x * ζ j) ^ m) n]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow]; ring

theorem tendsto_det {N : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) :
    Tendsto (fun n => (Atr μ n * Btr ζ x n).det) atTop (𝓝 (Ek μ ζ x).det) :=
  ((continuous_id.matrix_det).tendsto _).comp (tendsto_Atr_mul_Btr μ ζ x)

/-- The terms of the Cauchy–Binet expansion. -/
def term {N n : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) (Q : Subsets N n) : ℝ :=
  ((Atr μ n).submatrix id (enum Q)).det * ((Btr ζ x n).submatrix (enum Q) id).det

theorem term_eq {N n : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) (Q : Subsets N n) :
    term μ ζ x Q = (∏ k, (1 / ((enum Q k : ℕ)! : ℝ))) * x ^ esum Q *
      ((Matrix.of fun k i => μ i ^ (enum Q k : ℕ)).det * (Matrix.of fun k j => ζ j ^ (enum Q k : ℕ)).det) := by
  have hA : (Atr μ n).submatrix id (enum Q) =
      Matrix.of fun i k => (1 / ((enum Q k : ℕ)! : ℝ)) * (Matrix.of fun k i => μ i ^ (enum Q k : ℕ))ᵀ i k := by
    ext i k; simp [Atr, div_eq_inv_mul]
  have hB : (Btr ζ x n).submatrix (enum Q) id =
      Matrix.of fun k j => x ^ (enum Q k : ℕ) * (Matrix.of fun k j => ζ j ^ (enum Q k : ℕ)) k j := by
    ext k j; simp [Btr, mul_pow]
  rw [term, hA, hB, det_mul_row, det_mul_column, det_transpose, esum, Finset.prod_pow_eq_pow_sum]
  ring

/-- All terms have the sign `ε := sign(sort μ) · sign(sort ζ)`. -/
theorem eps_mul_term_nonneg {N n : ℕ} {μ ζ : Fin N → ℝ} (hμ : Function.Injective μ) (hμp : ∀ i, 0 < μ i)
    (hζ : Function.Injective ζ) (hζp : ∀ j, 0 < ζ j) {x : ℝ} (hx : 0 ≤ x) (Q : Subsets N n) :
    0 ≤ ((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * ((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) * term μ ζ x Q := by
  have he : StrictMono (fun k => (enum Q k : ℕ)) := fun a b hab =>
    (Q.1.orderEmbOfFin Q.2).strictMono hab
  have h1 := sign_mul_det_genVandermonde_pos hμ hμp he
  have h2 := sign_mul_det_genVandermonde_pos hζ hζp he
  have h3 : 0 ≤ (∏ k, (1 / ((enum Q k : ℕ)! : ℝ))) * x ^ esum Q :=
    mul_nonneg (Finset.prod_nonneg fun k _ => by positivity) (pow_nonneg hx _)
  rw [term_eq]
  have : ((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * ((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) *
      ((∏ k, (1 / ((enum Q k : ℕ)! : ℝ))) * x ^ esum Q *
        ((Matrix.of fun k i => μ i ^ (enum Q k : ℕ)).det * (Matrix.of fun k j => ζ j ^ (enum Q k : ℕ)).det)) =
      ((∏ k, (1 / ((enum Q k : ℕ)! : ℝ))) * x ^ esum Q) *
        ((((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * (Matrix.of fun k i => μ i ^ (enum Q k : ℕ)).det) *
          (((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) * (Matrix.of fun k j => ζ j ^ (enum Q k : ℕ)).det)) := by ring
  rw [this]
  exact mul_nonneg h3 (mul_pos h1 h2).le

theorem term_scale {N n : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) (Q : Subsets N n) :
    term μ ζ x Q = x ^ esum Q * term μ ζ 1 Q := by
  rw [term_eq, term_eq, one_pow]; ring

/-- The leading subset `{0, …, N − 1}` of `Fin n`, `N ≤ n`. -/
def Q₀ {N n : ℕ} (h : N ≤ n) : Subsets N n :=
  ⟨Finset.univ.map (Fin.castLEEmb h), by simp⟩

theorem enum_Q₀ {N n : ℕ} (h : N ≤ n) (k : Fin N) : enum (Q₀ h) k = Fin.castLE h k := by
  have := Finset.orderEmbOfFin_unique (Q₀ h).2 (f := Fin.castLE h)
    (fun k => by simp [Q₀]) (Fin.strictMono_castLE h)
  exact (congrFun this k).symm

theorem vprod_eq_det {N : ℕ} (v : Fin N → ℝ) : (Matrix.of fun (k : Fin N) j => v j ^ (k : ℕ)).det = vprod v := by
  rw [vprod, ← Matrix.det_vandermonde, ← det_transpose]
  rfl

theorem term_Q₀ {N n : ℕ} (h : N ≤ n) (μ ζ : Fin N → ℝ) :
    term μ ζ 1 (Q₀ h) = (∏ k : Fin N, (1 / ((k : ℕ)! : ℝ))) * (vprod μ * vprod ζ) := by
  rw [term_eq]
  simp only [enum_Q₀, Fin.val_castLE, one_pow, mul_one]
  rw [vprod_eq_det ζ, ← vprod_eq_det μ]

/-- `ε · det(truncated product) = Σ ε · term` (nonnegative terms when `ε` is the sign of `eps_mul_term_nonneg`). -/
theorem eps_det_trunc {N n : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) (ε : ℝ) :
    ε * (Atr μ n * Btr ζ x n).det = ∑ Q : Subsets N n, ε * term μ ζ x Q := by
  rw [det_mul_eq_sum_subsets, Finset.mul_sum]; rfl

variable {N : ℕ} {μ ζ : Fin N → ℝ}

theorem eps_det_Ek_ge (hμ : Function.Injective μ) (hμp : ∀ i, 0 < μ i) (hζ : Function.Injective ζ)
    (hζp : ∀ j, 0 < ζ j) :
    (∏ k : Fin N, (1 / ((k : ℕ)! : ℝ))) * |vprod μ * vprod ζ| ≤
      ((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * ((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) * (Ek μ ζ 1).det := by
  set ε := ((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * ((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) with hε
  have hεabs : |ε| = 1 := by
    rw [hε, abs_mul]
    rcases Int.units_eq_one_or (Perm.sign (Tuple.sort μ)) with h | h <;>
    rcases Int.units_eq_one_or (Perm.sign (Tuple.sort ζ)) with h' | h' <;> simp [h, h']
  have hlim := (tendsto_det μ ζ 1).const_mul ε
  refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
  rw [eps_det_trunc]
  have hQ₀ := Finset.single_le_sum (f := fun Q => ε * term μ ζ 1 Q)
    (fun Q _ => eps_mul_term_nonneg hμ hμp hζ hζp zero_le_one Q) (Finset.mem_univ (Q₀ hn))
  refine le_trans (le_of_eq ?_) hQ₀
  have hpos : 0 ≤ ε * term μ ζ 1 (Q₀ hn) := eps_mul_term_nonneg hμ hμp hζ hζp zero_le_one _
  set c : ℝ := ∏ k : Fin N, (1 / ((k : ℕ)! : ℝ)) with hc
  have hc0 : 0 ≤ c := Finset.prod_nonneg fun k _ => by positivity
  have ht : term μ ζ 1 (Q₀ hn) = c * (vprod μ * vprod ζ) := term_Q₀ hn μ ζ
  calc c * |vprod μ * vprod ζ| = |ε| * (|c| * |vprod μ * vprod ζ|) := by
        rw [hεabs, abs_of_nonneg hc0, one_mul]
    _ = |ε * term μ ζ 1 (Q₀ hn)| := by rw [ht, abs_mul ε (c * _), abs_mul c]
    _ = ε * term μ ζ 1 (Q₀ hn) := abs_of_nonneg hpos

/-- **The lower bound.** -/
theorem abs_det_Ek_ge (hμ : Function.Injective μ) (hμp : ∀ i, 0 < μ i) (hζ : Function.Injective ζ)
    (hζp : ∀ j, 0 < ζ j) :
    (∏ k : Fin N, (1 / ((k : ℕ)! : ℝ))) * |vprod μ * vprod ζ| ≤ |(Ek μ ζ 1).det| := by
  refine (eps_det_Ek_ge hμ hμp hζ hζp).trans ?_
  refine (le_abs_self _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul]
  rcases Int.units_eq_one_or (Perm.sign (Tuple.sort μ)) with h | h <;>
  rcases Int.units_eq_one_or (Perm.sign (Tuple.sort ζ)) with h' | h' <;> simp [h, h']

/-- **The Schwarz-type upper bound.** -/
theorem abs_det_Ek_le (hμ : Function.Injective μ) (hμp : ∀ i, 0 < μ i) (hζ : Function.Injective ζ)
    (hζp : ∀ j, 0 < ζ j) {x : ℝ} (hx : 1 ≤ x) :
    |(Ek μ ζ 1).det| ≤ (x ^ tri N)⁻¹ * |(Ek μ ζ x).det| := by
  set ε := ((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * ((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) with hε
  have hεabs : |ε| = 1 := by
    rw [hε, abs_mul]
    rcases Int.units_eq_one_or (Perm.sign (Tuple.sort μ)) with h | h <;>
    rcases Int.units_eq_one_or (Perm.sign (Tuple.sort ζ)) with h' | h' <;> simp [h, h']
  have hx0 : 0 < x := by linarith
  -- termwise comparison, then limit
  have hfin : ∀ n, ε * (Atr μ n * Btr ζ 1 n).det ≤ (x ^ tri N)⁻¹ * (ε * (Atr μ n * Btr ζ x n).det) := by
    intro n
    rw [eps_det_trunc, eps_det_trunc, Finset.mul_sum]
    refine Finset.sum_le_sum fun Q _ => ?_
    have hnn := eps_mul_term_nonneg hμ hμp hζ hζp zero_le_one Q
    rw [term_scale μ ζ x Q]
    have hpow : x ^ tri N ≤ x ^ esum Q := pow_le_pow_right₀ hx (tri_le_esum Q)
    have hpos : 0 < x ^ tri N := by positivity
    calc ε * term μ ζ 1 Q = (x ^ tri N)⁻¹ * (x ^ tri N * (ε * term μ ζ 1 Q)) := by
          field_simp
      _ ≤ (x ^ tri N)⁻¹ * (x ^ esum Q * (ε * term μ ζ 1 Q)) := by
          gcongr
      _ = (x ^ tri N)⁻¹ * (ε * (x ^ esum Q * term μ ζ 1 Q)) := by ring
  have hlim1 := (tendsto_det μ ζ 1).const_mul ε
  have hlimx := ((tendsto_det μ ζ x).const_mul ε).const_mul (x ^ tri N)⁻¹
  have hle := le_of_tendsto_of_tendsto' hlim1 hlimx hfin
  have hnn : 0 ≤ ε * (Ek μ ζ 1).det :=
    le_trans (mul_nonneg (Finset.prod_nonneg fun k _ => by positivity) (abs_nonneg _))
      (eps_det_Ek_ge hμ hμp hζ hζp)
  calc |(Ek μ ζ 1).det| = ε * (Ek μ ζ 1).det := by
        rw [← abs_of_nonneg hnn, abs_mul, hεabs, one_mul]
    _ ≤ (x ^ tri N)⁻¹ * (ε * (Ek μ ζ x).det) := hle
    _ ≤ (x ^ tri N)⁻¹ * |(Ek μ ζ x).det| := by
        gcongr
        calc ε * (Ek μ ζ x).det ≤ |ε * (Ek μ ζ x).det| := le_abs_self _
          _ = |(Ek μ ζ x).det| := by rw [abs_mul, hεabs, one_mul]

end

end Logs23
