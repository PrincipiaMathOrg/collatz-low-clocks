import Collatz.Community.Ledger.ATGHankel

/-!
# An integral determinant test with exact column restrictions

A left inverse over the binary field lifts to an integer matrix. Its product
with an integral candidate has odd determinant on the chosen columns.
This argument puts no height bound on the even part of the error.
-/
namespace CollatzConjecture.ATG.Hankel
open Finset Matrix
noncomputable section

variable {m n : Type} [Fintype m] [Fintype n]

theorem lift_odd_det (Z : Matrix m n ℤ)
    (h : LinearIndependent (ZMod 2) (Z.map (Int.castRingHom (ZMod 2))).col) :
    Fintype.card n ≤ (Z.map (Int.castRingHom ℚ)).rank := by
  classical
  let A := Z.map (Int.castRingHom (ZMod 2))
  have hs : ∀ j : n, ∃ v, Matrix.vecMul v A = (1 : Matrix n n (ZMod 2)) j :=
    fun j => h.vecMul_surjective _
  choose v hv using hs
  let B : Matrix n m ℤ := Matrix.of fun j i => ((v j i).val : ℤ)
  have hb : B.map (Int.castRingHom (ZMod 2)) * A = 1 := by
    ext j k
    have e := congrFun (hv j) k
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, B] using e
  have hdet : (B * Z).det ≠ 0 := by
    intro he
    have hn := congrArg (Int.castRingHom (ZMod 2)) he
    rw [RingHom.map_det, map_zero] at hn
    change ((B * Z).map (Int.castRingHom (ZMod 2))).det = 0 at hn
    rw [Matrix.map_mul, hb, Matrix.det_one] at hn
    exact one_ne_zero hn
  have he : ((B * Z).map (Int.castRingHom ℚ)).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (B * Z)).det ≠ 0
    rw [← RingHom.map_det]
    change ((B * Z).det : ℚ) ≠ 0
    exact_mod_cast hdet
  rw [Matrix.map_mul] at he
  exact (Matrix.rank_of_det_ne_zero he).symm.le.trans (Matrix.rank_mul_le_right _ _)

/-- The clean columns can have arbitrary even integral discrepancy. -/
theorem clean_columns (A : Matrix m n (ZMod 2)) (Z : Matrix m n ℚ)
    (s : Finset n)
    (hc : ∀ j ∈ s, ∀ i, ∃ z : ℤ, Z i j = z ∧ A i j = z)
    (h : LinearIndependent (ZMod 2) A.col) : s.card ≤ Z.rank := by
  classical
  have he : ∀ i, ∀ j : ↥s, ∃ z : ℤ, Z i j = z ∧ A i j = z :=
    fun i j => hc j j.property i
  choose z hz using he
  let B : Matrix m (↥s) ℤ := Matrix.of z
  have hc' : (B.map (Int.castRingHom (ZMod 2))).col = A.col ∘ Subtype.val := by
    funext j i
    exact (hz i j).2.symm
  have hi : LinearIndependent (ZMod 2) (B.map (Int.castRingHom (ZMod 2))).col := by
    rw [hc']
    exact h.comp _ Subtype.val_injective
  have hb : B.map (Int.castRingHom ℚ) = Z.submatrix id Subtype.val := by
    ext i j
    exact (hz i j).1.symm
  have hg := lift_odd_det B hi
  rw [Fintype.card_coe, hb] at hg
  exact hg.trans (Z.rank_submatrix_le _ _)

/-- Squared Frobenius error multiplied by the square of the grid denominator.
Only the residual has to lie on this grid. -/
theorem grid_error (A : Matrix m n (ZMod 2)) (Z E : Matrix m n ℚ)
    (D : ℚ) (e : Matrix m n ℤ)
    (hgrid : ∀ i j, D * E i j = e i j)
    (hc : ∀ i j, e i j = 0 → ∃ z : ℤ, Z i j = z ∧ A i j = z)
    (h : LinearIndependent (ZMod 2) A.col) :
    (Fintype.card n : ℚ) ≤ (Z.rank : ℚ) + D^2 * ∑ j, ∑ i, (E i j)^2 := by
  classical
  let p := fun j => ∀ i, e i j = 0
  have hg := clean_columns A Z (univ.filter p) (by
    intro j hj i
    exact hc i j ((mem_filter.mp hj).2 i)) h
  have hl : (↑(univ.filter (fun j => ¬ p j)).card : ℚ) ≤
      D^2 * ∑ j, ∑ i, (E i j)^2 := by
    rw [← Finset.sum_boole, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    by_cases hbad : ¬ p j
    · rw [ite_eq_left hbad]
      unfold p at hbad
      push Not at hbad
      obtain ⟨i,hi⟩ := hbad
      have hone : (1 : ℤ) ≤ e i j ^ 2 := by
        rcases lt_or_gt_of_ne hi with h0|h0
        · nlinarith [show e i j ≤ -1 by omega]
        · nlinarith [show 1 ≤ e i j by omega]
      apply le_trans _ (Finset.single_le_sum
        (f := fun i => D^2 * (E i j)^2) (fun i _ => by positivity) (mem_univ i))
      rw [← mul_pow, hgrid]
      exact_mod_cast hone
    · rw [ite_eq_right hbad]
      exact Finset.sum_nonneg fun _ _ => by positivity
  have hsum := Finset.card_filter_add_card_filter_not (s := univ) p
  rw [card_univ] at hsum
  conv_lhs => rw [← hsum, Nat.cast_add]
  exact add_le_add (by exact_mod_cast hg) hl

/-- The criterion only uses one factor of two in the divisible part.
Take D = 1 for integral representatives, or D = 2^b for a dyadic grid. -/
def GridApproximation (label : ℕ → Bool) (X : ℕ) : Prop :=
  ∃ (D : ℕ) (Z E : Matrix (Fin X) (Fin (X/32)) ℚ)
    (G e : Matrix (Fin X) (Fin (X/32)) ℤ), 0 < D ∧
    (∀ i j, (D : ℚ) * E i j = e i j) ∧
    (∀ i j, column (entries ℚ label) X (X/32) j i =
      Z i j + 2 * (G i j : ℚ) + E i j) ∧
    (Z.rank : ℚ) + (D : ℚ)^2 * (∑ j, ∑ i, (E i j)^2) < ((X/32 : ℕ) : ℚ)

theorem defect_of_grid {label : ℕ → Bool} {X : ℕ} (ha : GridApproximation label X) :
    Defect label X := by
  obtain ⟨D,Z,E,G,e,hD,hgrid,hs,ht⟩ := ha
  refine ⟨ZMod 2, inferInstance, ?_⟩
  intro h
  let A : Matrix (Fin X) (Fin (X/32)) (ZMod 2) :=
    Matrix.of fun i j => column (entries (ZMod 2) label) X (X/32) j i
  have hc : ∀ i j, e i j = 0 → ∃ z : ℤ, Z i j = z ∧ A i j = z := by
    intro i j he
    have he' : E i j = 0 := (mul_eq_zero.mp (show (D : ℚ) * E i j = 0 by
      rw [hgrid,he,Int.cast_zero])).resolve_left (by positivity)
    let v : ℤ := if label (X + i.val + j.val) then 1 else 0
    refine ⟨v - 2 * G i j, ?_, ?_⟩
    · have hv : (v : ℚ) = column (entries ℚ label) X (X/32) j i := by
        simp [v, column, entries, apply_ite]
      rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hv, hs, he']
      ring
    · have h2 : (2 : ZMod 2) = 0 := by decide
      simp [A,v,column,entries,apply_ite,h2]
  have hn := grid_error A Z E D e hgrid hc h
  rw [Fintype.card_fin] at hn
  exact ht.not_ge hn

theorem stay_of_grid
    (h : ∀ M, ∃ X L, M ≤ X ∧ 3*X ≤ L ∧ GridApproximation (stayBit L) X) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_stay
  intro M
  obtain ⟨X,L,hx,hl,ha⟩ := h M
  exact ⟨X,L,hx,hl,defect_of_grid ha⟩

theorem cycle_of_grid
    (h : ∀ M, ∃ X, M ≤ X ∧ GridApproximation (cycleBit (3*X)) X) :
    NoNontrivialCycle := by
  apply noNontrivialCycle_of_cycle
  intro M
  obtain ⟨X,hx,ha⟩ := h M
  exact ⟨X,hx,defect_of_grid ha⟩

end
end CollatzConjecture.ATG.Hankel

/-!
# Arithmetic volume for the mixed-error criterion

An elementary bound on the square of a determinant in terms of the sum of
squares of entries. The proof uses the arithmetic-geometric mean applied to
the eigenvalues of the Gram matrix.
-/
noncomputable section
namespace CollatzConjecture.ATG.Volume
open Matrix Finset
variable {n m : Type} [Fintype n] [Fintype m]

def energy (A : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

theorem energy_nonneg (A : Matrix m n ℝ) : 0 ≤ energy A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem prod_le_mean [Nonempty n] (a : n → ℝ) (h : ∀ i, 0 ≤ a i) :
    ∏ i, a i ≤ ((∑ i, a i) / (Fintype.card n : ℝ)) ^ Fintype.card n := by
  have hp : 0 < (Fintype.card n : ℝ) := by positivity
  have he := Real.geom_mean_le_arith_mean univ (fun _ => 1) a (fun _ _ => le_rfl.trans zero_le_one)
    (by simpa using hp) (fun i _ => h i)
  simp only [Real.rpow_one, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at he
  have hv := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg (fun i _ => h i)) _) he (Fintype.card n)
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun i _ => h i)) (by positivity)] at hv
  exact hv

theorem det_sq_energy [Nonempty n] [DecidableEq n] (A : Matrix n n ℝ) :
    A.det ^ 2 ≤ (energy A / (Fintype.card n : ℝ)) ^ Fintype.card n := by
  have p := Matrix.posSemidef_conjTranspose_mul_self A
  have h := p.isHermitian
  have hd : A.det ^ 2 = ∏ i, h.eigenvalues i := by
    have he := h.det_eq_prod_eigenvalues
    simpa [Matrix.det_mul, pow_two] using he
  have ht : energy A = ∑ i, h.eigenvalues i := by
    have he := h.trace_eq_sum_eigenvalues
    unfold energy
    rw [Finset.sum_comm]
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two] using he
  rw [hd,ht]
  exact prod_le_mean _ p.eigenvalues_nonneg

def selectRows {K : Type} (f : n → Bool) (A B : Matrix n n K) : Matrix n n K :=
  Matrix.of fun i j => if f i then A i j else B i j

theorem det_add [DecidableEq n] {K : Type} [CommRing K] (A B : Matrix n n K) :
    (A+B).det = ∑ f : n → Bool, (selectRows f A B).det := by
  let g := fun i (b : Bool) => if b then A i else B i
  have he : (fun i => ∑ b : Bool, g i b) = (A+B : Matrix n n K) := by
    funext i j
    simp [g]
  have hp := (Matrix.detRowAlternating : (n → K) [⋀^n]→ₗ[K] K).toMultilinearMap.map_sum g
  rw [he] at hp
  refine hp.trans ?_
  refine sum_congr rfl fun f _ => ?_
  have en : (fun i => g i (f i)) = (selectRows f A B : n → n → K) := by
    funext i j
    simp [g,selectRows,ite_apply]
  rw [en]
  rfl

/-- Number of rows taken from the first matrix. -/
def chosen (f : n → Bool) : ℕ := (univ.filter (fun i => f i = true)).card

theorem complementary_count (f : n → Bool) :
    chosen f + (univ.filter (fun i => ¬ f i = true)).card = Fintype.card n := by
  simpa only [card_univ, chosen] using
    Finset.card_filter_add_card_filter_not (s := univ) (fun i => f i = true)

theorem select_energy (U E : Matrix n n ℝ) (f : n → Bool) (T : ℝ) :
    energy (selectRows f U (T • E)) ≤ energy U + T^2 * energy E := by
  unfold energy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  cases h : f i
  · simp [selectRows,h,mul_pow, sq_nonneg]
  · simp [selectRows,h]
    positivity

theorem selected_volume [Nonempty n] [DecidableEq n]
    (U E : Matrix n n ℝ) (f : n → Bool) (T : ℝ) (ht : 1 ≤ T)
    {J : ℕ} (hs : chosen f ≤ J) :
    ((selectRows f U E).det)^2 * (T ^ (Fintype.card n - J))^2 ≤
      ((energy U + T^2 * energy E) / Fintype.card n)^Fintype.card n := by
  let d := fun i => if ¬ f i = true then T else 1
  have he : selectRows f U (T • E) =
      Matrix.of fun i j => d i * selectRows f U E i j := by
    ext i j
    by_cases h : f i = true <;> simp [selectRows,d,h]
  have hle : Fintype.card n - J ≤ (univ.filter fun i => ¬ f i = true).card := by
    have := complementary_count f
    omega
  have hd : (selectRows f U (T • E)).det =
      T ^ (univ.filter fun i => ¬ f i = true).card * (selectRows f U E).det := by
    rw [he, det_mul_column]
    simp only [d, ← Finset.prod_filter, prod_const]
  calc
    _ ≤ (selectRows f U (T • E)).det ^ 2 := by
      rw [hd, mul_comm _ (selectRows f U E).det, mul_pow]
      have ht' : 0 ≤ T := by linarith
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ ht hle) 2) (by positivity)
    _ ≤ _ := (det_sq_energy _).trans (pow_le_pow_left₀
      (div_nonneg (energy_nonneg _) (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right (select_energy U E f T) (Nat.cast_nonneg _)) _)

theorem low_sum_lt [Nonempty n] [DecidableEq n]
    (U E : Matrix n n ℝ) (T : ℝ) (ht : 1 ≤ T) {J : ℕ}
    (hs : (2^(Fintype.card n) : ℝ)^2 *
      ((energy U + T^2 * energy E) / Fintype.card n)^Fintype.card n <
      (T ^ (Fintype.card n - J))^2) :
    |∑ f : n → Bool, if chosen f ≤ J then (selectRows f U E).det else 0| < 1 := by
  let c : ℝ := 2^(Fintype.card n)
  let d := fun f : n → Bool => if chosen f ≤ J then (selectRows f U E).det else 0
  have hc : 0 < c := by unfold c; positivity
  have hm : ∀ f, |d f| * c < 1 := by
    intro f
    by_cases h : chosen f ≤ J
    · have hv := selected_volume U E f T ht h
      have hz : (|d f| * c)^2 * (T ^ (Fintype.card n - J))^2 <
          1^2 * (T ^ (Fintype.card n - J))^2 := by
        simp only [d, h, ↓reduceIte, mul_pow, sq_abs, one_pow, one_mul]
        rw [mul_comm _ (c^2), mul_assoc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv (sq_nonneg c)) hs
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (lt_of_mul_lt_mul_right hz (sq_nonneg _))
    · simp [d,h]
  change |∑ f, d f| < 1
  suffices |∑ f, d f| * c < 1 * c from lt_of_mul_lt_mul_right this hc.le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs d univ) hc.le)
  rw [Finset.sum_mul]
  refine lt_of_lt_of_eq (sum_lt_sum_of_nonempty univ_nonempty fun f _ => hm f) ?_
  simp [c]

theorem restriction_energy (E : Matrix m n ℝ) (a : n → m) (ha : Function.Injective a) :
    energy (E.submatrix a id) ≤ energy E := by
  classical
  let w := fun i => ∑ j, (E i j)^2
  change ∑ i, w (a i) ≤ ∑ i, w i
  rw [← Finset.sum_image (f := w) (g := a) ha.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
    intro i _ _
    exact sum_nonneg fun j _ => sq_nonneg _)

theorem binary_energy (U E : Matrix n n ℝ) (T : ℝ)
    (hb : ∀ i j, U i j + E i j = 0 ∨ U i j + E i j = 1) :
    energy U + T^2 * energy E ≤
      2 * (Fintype.card n : ℝ)^2 + (T^2 + 2) * energy E := by
  have ha : energy U ≤ 2 * (Fintype.card n : ℝ)^2 + 2 * energy E := by
    calc
      _ ≤ ∑ i, ∑ j, (2 + 2 * (E i j)^2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        rcases hb i j with h|h
        · rw [show U i j = -E i j by linarith]
          nlinarith [sq_nonneg (E i j)]
        · rw [show U i j = 1 - E i j by linarith]
          nlinarith [sq_nonneg (E i j + 1)]
      _ = _ := by
        simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, energy]
        ring
  nlinarith

end CollatzConjecture.ATG.Volume
end

/-!
# The high terms of the determinant expansion

Here D may be any nonzero even integer. A selected row contributes a factor
D from G unless it uses the rank budget on Z, which costs at most one factor D.
-/
noncomputable section
namespace CollatzConjecture.ATG.Volume
open Matrix Finset
variable {m n : Type} [Fintype m] [Fintype n]

def realM (A : Matrix m n ℤ) : Matrix m n ℝ := A.map (Int.castRingHom ℝ)

omit [Fintype m] [Fintype n] in
@[simp] theorem realM_apply (A : Matrix m n ℤ) (i j) :
    realM A i j = (A i j : ℝ) := rfl

def EvenInt (t : ℝ) : Prop := ∃ a : ℤ, t = ((2*a : ℤ) : ℝ)

theorem EvenInt.zero : EvenInt 0 := ⟨0, by simp⟩

theorem EvenInt.sum {α : Type} (s : Finset α) (f : α → ℝ)
    (h : ∀ i ∈ s, EvenInt (f i)) : EvenInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using EvenInt.zero
  | @insert a s ha ih =>
    obtain ⟨v,hv⟩ := h a (mem_insert_self _ _)
    obtain ⟨w,hw⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    refine ⟨v+w, ?_⟩
    rw [sum_insert ha, hv, hw, mul_add, Int.cast_add]

theorem chosen_rows_rank [DecidableEq n] (A Z : Matrix n n ℝ)
    (g : n → Bool) (hs : ∀ i, g i = true → ∃ c : ℝ, A.row i = c • Z.row i)
    (hd : A.det ≠ 0) : chosen g ≤ Z.rank := by
  classical
  let s := univ.filter fun i => g i = true
  let W := Submodule.span ℝ (Set.range Z.row)
  have he : ∀ i : ↥s, A.row i ∈ W := by
    intro i
    obtain ⟨c,hc⟩ := hs i (mem_filter.mp i.property).2
    rw [hc]
    exact W.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
  let v : ↥s → W := fun i => ⟨A.row i,he i⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp W.subtype
      ((Matrix.linearIndependent_rows_of_det_ne_zero hd).comp _ Subtype.val_injective)
  have hm := hv.fintype_card_le_finrank
  rw [Fintype.card_coe] at hm
  rw [Matrix.rank_eq_finrank_span_row]
  exact hm

def paid (f g : n → Bool) (i : n) : Bool := f i && !(g i)

theorem paid_count (f g : n → Bool) : chosen f ≤ chosen g + chosen (paid f g) := by
  classical
  unfold chosen
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  have hf := (mem_filter.mp hi).2
  by_cases hg : g i = true
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hg⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by simp [paid,hf,hg]⟩)

theorem scaled_even [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n n ℤ)
    (g p : n → Bool) {D : ℤ} (hd : D ≠ 0) (he : 2 ∣ D)
    (heq : ∀ i j, (if g i then (D : ℝ) else 1) * A i j =
      (if p i then (D : ℝ) else 1) * realM B i j)
    (hc : chosen g < chosen p) : EvenInt A.det := by
  have hm : (Matrix.of fun i j => (if g i then (D : ℝ) else 1) * A i j) =
      Matrix.of fun i j => (if p i then (D : ℝ) else 1) * realM B i j :=
    Matrix.ext heq
  have h := congrArg Matrix.det hm
  rw [det_mul_column, det_mul_column] at h
  simp only [← prod_filter, prod_const] at h
  change (D : ℝ)^chosen g * A.det = (D : ℝ)^chosen p * (realM B).det at h
  have hd' : (D : ℝ) ≠ 0 := by exact_mod_cast hd
  have hi : (realM B).det = (B.det : ℝ) := ((Int.castRingHom ℝ).map_det B).symm
  let k := chosen p - (chosen g + 1)
  have hk : chosen p = chosen g + (k+1) := by unfold k; omega
  rw [hk, pow_add, mul_assoc, hi] at h
  have ht := mul_left_cancel₀ (pow_ne_zero (chosen g) hd') h
  obtain ⟨d,hdv⟩ := he
  refine ⟨d * D^k * B.det, ?_⟩
  rw [ht, pow_succ, show (2 * (d * D^k * B.det)) = D^k * D * B.det by rw [hdv]; ring]
  push_cast
  rfl

/-- High terms are individually even, including when a row in E uses Z. -/
theorem high_even [DecidableEq n] (H G W : Matrix n n ℤ) (Z U E : Matrix n n ℝ)
    {D : ℤ} (hd : D ≠ 0) (he : 2 ∣ D)
    (hz : ∀ i j, (D : ℝ) * Z i j = W i j)
    (hu : U = Z + (D : ℝ) • realM G) (hh : U + E = realM H)
    (f : n → Bool) (hf : 2 * Z.rank < chosen f) :
    EvenInt (selectRows f U E).det := by
  let A := selectRows f Z (-Z)
  let B := selectRows f ((D : ℝ) • realM G) (realM H - (D : ℝ) • realM G)
  have hAB : selectRows f U E = A + B := by
    have e : E = realM H - U := by rw [← hh]; abel
    ext i j
    cases hi : f i <;> simp [A,B,selectRows,hi,e,hu]
    ring
  rw [hAB,det_add]
  apply EvenInt.sum
  intro g _
  by_cases h : (selectRows g A B).det = 0
  · rw [h]
    exact EvenInt.zero
  have hb : chosen g ≤ Z.rank := by
    apply chosen_rows_rank _ Z g _ h
    intro i hi
    refine ⟨if f i then 1 else -1, ?_⟩
    funext j
    cases e : f i <;> simp [A,selectRows,hi,e]
  let C : Matrix n n ℤ := Matrix.of fun i j =>
    if g i then (if f i then W i j else -W i j)
    else (if f i then G i j else H i j - D * G i j)
  apply scaled_even _ C g (paid f g) hd he
  · intro i j
    cases hi : f i <;> cases hj : g i <;>
      simp [A,B,C,selectRows,paid,hi,hj,hz]
  · have := paid_count f g
    omega

/-- The low sum in the two-error expansion has nonzero integral volume
when the chosen binary minor has odd determinant. -/
theorem low_integral [DecidableEq n] (H G W : Matrix n n ℤ) (Z U E : Matrix n n ℝ)
    {D : ℤ} (hd : D ≠ 0) (he : 2 ∣ D)
    (hz : ∀ i j, (D : ℝ) * Z i j = W i j)
    (hu : U = Z + (D : ℝ) • realM G) (hh : U + E = realM H)
    (hodd : ¬ 2 ∣ H.det) {J : ℕ} (hj : 2 * Z.rank ≤ J) :
    1 ≤ |∑ f : n → Bool, if chosen f ≤ J then (selectRows f U E).det else 0| := by
  let F := fun f : n → Bool => (selectRows f U E).det
  let L := fun f => if chosen f ≤ J then F f else 0
  let B := fun f => if chosen f ≤ J then 0 else F f
  have hB : EvenInt (∑ f, B f) := by
    apply EvenInt.sum
    intro f _
    by_cases h : chosen f ≤ J
    · simpa [B,h] using EvenInt.zero
    · simp only [B, ite_eq_right h, F]
      exact high_even H G W Z U E hd he hz hu hh f (by omega)
  obtain ⟨a,ha⟩ := hB
  have ht : (∑ f, L f) + (∑ f, B f) = (H.det : ℝ) := by
    have hs : ∀ f, L f + B f = F f := by intro f; unfold L B; split <;> simp
    rw [← sum_add_distrib]
    simp only [hs,F,← det_add,hh]
    exact ((Int.castRingHom ℝ).map_det H).symm
  rw [ha] at ht
  have ht' : (∑ f, L f) = ((H.det - 2*a : ℤ) : ℝ) := by
    rw [Int.cast_sub]
    linarith
  have hn : H.det - 2*a ≠ 0 := fun e => hodd ⟨a,sub_eq_zero.mp e⟩
  change 1 ≤ |∑ f, L f|
  rw [ht']
  exact_mod_cast Int.one_le_abs hn

end CollatzConjecture.ATG.Volume
end

/-!
# A sufficient threshold for genuinely simultaneous arithmetic and real errors

The main hypothesis after the rank budget is (16 * energy E)^7 ≤ N^6.
This is the norm budget N^(3/7)/4. The general criterion permits any
nonzero even D clearing the entries of Z and dividing all the entries of G.
-/
noncomputable section
namespace CollatzConjecture.ATG.Volume
open Matrix Finset
variable {m n : Type} [Fintype m] [Fintype n]

theorem exists_minor {K : Type} [Field K] [DecidableEq n] (A : Matrix m n K)
    (h : LinearIndependent K A.col) :
    ∃ a : n → m, Function.Injective a ∧ (A.submatrix a id).det ≠ 0 := by
  classical
  have hs : ∀ j : n, ∃ v, Matrix.vecMul v A = (1 : Matrix n n K) j :=
    fun j => h.vecMul_surjective _
  choose v hv using hs
  let g := fun i t => v i t • A.row t
  have he : (fun i => ∑ t, g i t) = (1 : Matrix n n K) := by
    funext i
    simpa only [g, Matrix.vecMul_eq_sum, Matrix.row_def] using hv i
  have hp := (Matrix.detRowAlternating : (n → K) [⋀^n]→ₗ[K] K).toMultilinearMap.map_sum g
  rw [he] at hp
  have hne : (∑ a : n → m, (Matrix.of fun i j => g i (a i) j).det) ≠ 0 := by
    change (1 : Matrix n n K).det = (∑ a : n → m, (Matrix.of fun i j => g i (a i) j).det) at hp
    rw [← hp, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  change (Matrix.of fun i j => v i (a i) * (A.submatrix a id) i j).det ≠ 0 at ha
  rw [Matrix.det_mul_column] at ha
  have hd := right_ne_zero_of_mul ha
  refine ⟨a, ?_, hd⟩
  intro i j hij
  by_contra hne'
  apply hd
  exact Matrix.det_zero_of_row_eq hne' (by funext k; simp [hij])

theorem exists_odd_minor [DecidableEq n] (H : Matrix m n ℤ)
    (h : LinearIndependent (ZMod 2) (H.map (Int.castRingHom (ZMod 2))).col) :
    ∃ a : n → m, Function.Injective a ∧ ¬ 2 ∣ (H.submatrix a id).det := by
  obtain ⟨a,ha,hd⟩ := exists_minor _ h
  refine ⟨a,ha,?_⟩
  have hm : ((H.submatrix a id).det : ZMod 2) ≠ 0 := by
    change (Int.castRingHom (ZMod 2)) ((H.submatrix a id).det) ≠ 0
    rw [RingHom.map_det]
    exact hd
  intro hh
  apply hm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by norm_num; exact hh)

theorem mixed_defect [Nonempty n] [DecidableEq n]
    (H G W : Matrix m n ℤ) (Z E : Matrix m n ℝ)
    {D : ℤ} (hd : D ≠ 0) (he : 2 ∣ D)
    (hz : ∀ i j, (D : ℝ) * Z i j = W i j)
    (hh : Z + (D : ℝ) • realM G + E = realM H)
    (hb : ∀ i j, H i j = 0 ∨ H i j = 1)
    {J : ℕ} (hj : 2 * Z.rank ≤ J) (T : ℝ) (ht : 1 ≤ T)
    (hsmall : (2^(Fintype.card n) : ℝ)^2 *
      ((2 * (Fintype.card n : ℝ)^2 + (T^2 + 2) * energy E) /
        Fintype.card n)^Fintype.card n < (T ^ (Fintype.card n - J))^2) :
    ¬ LinearIndependent (ZMod 2) (H.map (Int.castRingHom (ZMod 2))).col := by
  intro hi
  obtain ⟨a,ha,ho⟩ := exists_odd_minor H hi
  let A := Z.submatrix a id
  let F := E.submatrix a id
  let U := A + (D : ℝ) • realM (G.submatrix a id)
  have hU : U + F = realM (H.submatrix a id) := by
    ext i j
    exact congrArg (fun M : Matrix m n ℝ => M (a i) j) hh
  have hr : 2 * A.rank ≤ J :=
    le_trans (Nat.mul_le_mul_left 2 (Z.rank_submatrix_le a id)) hj
  have h1 := low_integral _ _ (W.submatrix a id) A U F hd he
    (fun i j => hz (a i) j) rfl hU ho hr
  apply h1.not_gt
  apply low_sum_lt _ _ T ht
  apply lt_of_le_of_lt _ hsmall
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by
    have := energy_nonneg U
    have := energy_nonneg F
    positivity)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hb' : ∀ i j, U i j + F i j = 0 ∨ U i j + F i j = 1 := by
    intro i j
    rw [← Matrix.add_apply, hU,realM_apply]
    exact_mod_cast hb (a i) j
  exact (binary_energy U F T hb').trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (restriction_energy E a ha) (by positivity)) _)

theorem power_budget {N J : ℕ} (hp : 0 < N) (hj : 8*J ≤ N) (e : ℝ) (he : 0 ≤ e)
    (hs : (16 * e)^7 ≤ (N : ℝ)^6) :
    ∃ T : ℝ, 1 ≤ T ∧ (2^N : ℝ)^2 * ((2*(N : ℝ)^2 + (T^2+2)*e)/N)^N <
      (T^(N-J))^2 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hp
  let t := (N : ℝ) ^ ((7 : ℝ)⁻¹)
  have ht : t^7 = (N : ℝ) := by
    simpa [t] using Real.rpow_inv_natCast_pow hn.le (by decide : 7 ≠ (0 : ℕ))
  have ht1 : 1 ≤ t := by
    apply Real.one_le_rpow (by exact_mod_cast hp) (by norm_num)
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  let T := 8*t^4
  have ht' : 1 ≤ T := by
    have hpow := one_le_pow₀ (n := 4) ht1
    unfold T
    linarith
  have hη : 16 * e ≤ t^6 := by
    apply le_of_pow_le_pow_left₀ (by decide : 7 ≠ (0 : ℕ)) (by positivity)
    rw [← pow_mul, Nat.mul_comm 6 7, pow_mul, ht]
    exact hs
  have hB : (2*(N : ℝ)^2 + (T^2+2)*e)/N ≤ 7 * N := by
    rw [div_le_iff₀ hn, ← ht]
    have h4 : 1 ≤ t^8 := one_le_pow₀ ht1
    have h6 : 0 ≤ t^6 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hη (show 0 ≤ t^8 by positivity)
    have h2 := mul_le_mul_of_nonneg_right h4 he
    unfold T
    nlinarith
  have h4 : (28 * (N : ℝ))^4 < T^7 := by
    rw [← ht]
    unfold T
    nlinarith [show 0 < t^28 by positivity]
  have hx : (28 * (N : ℝ))^N < (T^(N-J))^2 := by
    apply lt_of_pow_lt_pow_left₀ 4 (sq_nonneg _)
    conv_lhs => rw [← pow_mul, Nat.mul_comm N 4, pow_mul]
    conv_rhs => rw [← pow_mul, ← pow_mul]
    apply lt_of_lt_of_le (pow_lt_pow_left₀ h4 (by positivity) hp.ne')
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht' (by omega)
  refine ⟨T,ht',lt_of_le_of_lt ?_ hx⟩
  rw [← pow_mul, Nat.mul_comm N 2, pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith

theorem power_defect [Nonempty n] [DecidableEq n]
    (H G W : Matrix m n ℤ) (Z E : Matrix m n ℝ)
    {D : ℤ} (hd : D ≠ 0) (he : 2 ∣ D)
    (hz : ∀ i j, (D : ℝ) * Z i j = W i j)
    (hh : Z + (D : ℝ) • realM G + E = realM H)
    (hb : ∀ i j, H i j = 0 ∨ H i j = 1)
    (hr : 16 * Z.rank ≤ Fintype.card n)
    (hs : (16 * energy E)^7 ≤ (Fintype.card n : ℝ)^6) :
    ¬ LinearIndependent (ZMod 2) (H.map (Int.castRingHom (ZMod 2))).col := by
  obtain ⟨T,ht,hsT⟩ := power_budget (N := Fintype.card n) (J := 2 * Z.rank)
    Fintype.card_pos (by omega) _ (energy_nonneg E) hs
  exact mixed_defect H G W Z E hd he hz hh hb le_rfl T ht hsT

end CollatzConjecture.ATG.Volume

namespace CollatzConjecture.ATG.Hankel
open CollatzConjecture.ATG.Volume

def intWindow (label : ℕ → Bool) (X : ℕ) : Matrix (Fin X) (Fin (X/32)) ℤ :=
  Matrix.of fun i j => if label (X + i.val + j.val) then 1 else 0

/-- D = 2^q works for every b ≤ q, q ≥ 1. Both W and G are integral. -/
def MixedApproximation (label : ℕ → Bool) (X : ℕ) : Prop :=
  ∃ (D : ℤ) (G W : Matrix (Fin X) (Fin (X/32)) ℤ)
    (Z E : Matrix (Fin X) (Fin (X/32)) ℝ), D ≠ 0 ∧ 2 ∣ D ∧
    (∀ i j, (D : ℝ) * Z i j = W i j) ∧
    Z + (D : ℝ) • realM G + E = realM (intWindow label X) ∧
    16 * Z.rank ≤ X/32 ∧ (16 * energy E)^7 ≤ ((X/32 : ℕ) : ℝ)^6

theorem mixed_window_defect {label : ℕ → Bool} {X : ℕ}
    (hx : 32 ≤ X) (h : MixedApproximation label X) : Defect label X := by
  have : NeZero (X/32) := ⟨by omega⟩
  obtain ⟨D,G,W,Z,E,hd,he,hz,hh,hr,hs⟩ := h
  have hb : ∀ i j, intWindow label X i j = 0 ∨ intWindow label X i j = 1 := by
    intro i j
    simp only [intWindow, Matrix.of_apply]
    split <;> simp
  have hi := power_defect _ G W Z E hd he hz hh hb
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  refine ⟨ZMod 2,inferInstance,?_⟩
  have hv : ((intWindow label X).map (Int.castRingHom (ZMod 2))).col =
      column (entries (ZMod 2) label) X (X/32) := by
    funext j i
    simp [intWindow, column, entries, apply_ite]
  rwa [hv] at hi

theorem stay_of_mixed
    (h : ∀ M, ∃ X L, M ≤ X ∧ 3*X ≤ L ∧ MixedApproximation (stayBit L) X) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_stay
  intro M
  obtain ⟨X,L,hx,hl,ha⟩ := h (M+32)
  exact ⟨X,L,by omega,hl,mixed_window_defect (by omega) ha⟩

theorem cycle_of_mixed
    (h : ∀ M, ∃ X, M ≤ X ∧ MixedApproximation (cycleBit (3*X)) X) :
    NoNontrivialCycle := by
  apply noNontrivialCycle_of_cycle
  intro M
  obtain ⟨X,hx,ha⟩ := h (M+32)
  exact ⟨X,by omega,mixed_window_defect (by omega) ha⟩

/-- The original N^(1/3)/2 request implies the new criterion from N = 2048. -/
theorem original_budget {e : ℝ} {N : ℕ} (hn : 2048 ≤ N) (he : 0 ≤ e)
    (hs : (4*e)^3 ≤ (N : ℝ)^2) : (16*e)^7 ≤ (N : ℝ)^6 := by
  have hh : (4 : ℝ)^21 ≤ (N : ℝ)^4 := by
    calc
      _ ≤ (2048 : ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) _
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0 : ℕ)) (by positivity)
  calc
    _ = (4:ℝ)^21 * ((4*e)^3)^7 := by ring
    _ ≤ (N:ℝ)^4 * ((N:ℝ)^2)^7 :=
      mul_le_mul hh (pow_le_pow_left₀ (by positivity) hs 7) (by positivity) (by positivity)
    _ = _ := by ring

open Function in
theorem cycle_of_high_mixed
    (ht : ∀ M, ∃ X L, M ≤ X ∧ 3*X ≤ L ∧ MixedApproximation (cycleBit L) X) : NoNontrivialCycle := by
  intro n p hn hp he
  let B := ∑ j ∈ Finset.range p, collatzStep^[j] n
  have hB : ∀ j, collatzStep^[j] n ≤ B := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases h : j < p
      · exact Finset.single_le_sum (f := fun j => collatzStep^[j] n)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
      have eh : collatzStep^[j-p+p] n = collatzStep^[j-p] n := by
        rw [iterate_add_apply,he]
      rw [Nat.sub_add_cancel (by omega : p ≤ j)] at eh
      rw [eh]
      exact ih _ (by omega)
  obtain ⟨X,L,hx,hl,ha⟩ := ht (512+64*n+B)
  have hd := mixed_window_defect (by omega) ha
  have h1 : cycleBit L 1 = true := by
    by_contra! bad
    have ht' := (cycle_spec _ (by decide : 0 < 1)).mp (by simpa using bad)
    exact (ht' 0).2 rfl
  have hs := hd.propagate (by omega) hl (cycle_internal L) h1 n hn (by omega)
  have hh : ∃ i, shortcutStep^[i] n = 1 := by
    by_contra! bad
    have he' : cycleBit L n = false := by
      apply (cycle_spec _ hn).mpr
      intro i
      obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate i n
      exact ⟨by rw [← hj]; have := hB j; omega,bad i⟩
    simp [hs] at he'
  obtain ⟨i,hi⟩ := hh
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate i n
  have hpt : IsPeriodicPt collatzStep p n := he
  have hjp : collatzStep^[p*j] n = n := (hpt.mul_const j).eq
  have hle : j ≤ p*j := Nat.le_mul_of_pos_left j hp
  have htail : collatzStep^[p*j-j] 1 = n := by
    rw [← hi, ← hj, ← iterate_add_apply, Nat.sub_add_cancel hle, hjp]
  rw [← htail]
  exact iterate_one_mem _

end CollatzConjecture.ATG.Hankel
end
