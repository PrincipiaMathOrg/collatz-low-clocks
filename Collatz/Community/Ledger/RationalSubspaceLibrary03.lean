/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Original author: Ralf Stephan. Port/adaptation for the user-requested Principia rational Subspace Theorem.
Vendored from https://github.com/rwst/Subspace-Theorems, commit 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
No mathematical novelty or authorship of this library is claimed.
Apache 2.0 license: full copy in RationalSubspaceLibrary01.lean; see also upstream LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
-/
module
public import Mathlib.NumberTheory.Height.Basic
public import Collatz.Community.Ledger.RationalSubspaceLibrary02

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: ArithmeticHeights.Matrix; private names suffixed STV12. -/
section SubspaceVendoredSource12
 

public section

open Finset Function Height AdmissibleAbsValues Real

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α ι κ : Type*}

private lemma mulHeight_boolSign_STV12 :
    mulHeight (fun b : Bool ↦ if b then (-1 : K) else 1) = 1 := by
  have he : (fun b : Bool ↦ if b then (-1 : K) else 1) ∘ finTwoEquiv = ![(1 : K), -1] := by
    ext i
    fin_cases i <;> rfl
  rw [← mulHeight_comp_equiv finTwoEquiv, he, mulHeight_swap, ← mulHeight₁_eq_mulHeight,
    show (-1 : K) = -(1 : K) from rfl, mulHeight₁_neg, mulHeight₁_one]

theorem mulHeight_sum_sign_comp_le' [Finite ι] [Finite κ] {n : ℕ} (hn : 0 < n)
    {s : ι → Finset α} (hs : ∀ i, #(s i) ≤ n) {ε : α → ι → K}
    (hε : ∀ a i, ε a i = 1 ∨ ε a i = -1) (f : α → ι → κ) (w : κ → K) :
    mulHeight (fun i ↦ ∑ a ∈ s i, ε a i * w (f a i)) ≤ (n : ℝ) ^ totalWeight K * mulHeight w := by
  classical
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ totalWeight K := one_le_pow₀ (by exact_mod_cast hn)
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : (fun i ↦ ∑ a ∈ s i, ε a i * (0 : κ → K) (f a i)) = (0 : ι → K) := by
      ext i
      simp
    rw [h0, mulHeight_zero, mulHeight_zero, mul_one]
    exact hn1
  have hy : (fun b : Bool ↦ if b then (-1 : K) else 1) ≠ 0 := fun h ↦ by
    simpa using congrFun h false
  have key := mulHeight_sum_comp_le' hn hs (fun a i ↦ (f a i, decide (ε a i = -1)))
    (fun q : κ × Bool ↦ w q.1 * (if q.2 then (-1 : K) else 1))
  rw [mulHeight_fun_mul_eq hw hy, mulHeight_boolSign_STV12, mul_one] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  funext i
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hd : ε a i = -1
  · rw [show decide (ε a i = -1) = true from decide_eq_true hd]
    simp [hd]
  · rw [show decide (ε a i = -1) = false from decide_eq_false hd]
    rcases hε a i with h | h
    · simp [h]
    · exact absurd h hd

end Height

namespace Matrix

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {m n p m' n' : Type*}

@[expose] noncomputable def mulHeight (A : Matrix m n K) : ℝ :=
  Height.mulHeight fun q : m × n ↦ A q.1 q.2

@[expose] noncomputable def logHeight (A : Matrix m n K) : ℝ := log (mulHeight A)

theorem logHeight_eq_log_mulHeight (A : Matrix m n K) : logHeight A = log (mulHeight A) := rfl

theorem logHeight_eq (A : Matrix m n K) :
    logHeight A = Height.logHeight fun q : m × n ↦ A q.1 q.2 := rfl

@[expose] noncomputable def mulHeightAff (A : Matrix m n K) : ℝ :=
  Height.mulHeightAff fun q : m × n ↦ A q.1 q.2

@[expose] noncomputable def logHeightAff (A : Matrix m n K) : ℝ := log (mulHeightAff A)

theorem logHeightAff_eq_log_mulHeightAff (A : Matrix m n K) :
    logHeightAff A = log (mulHeightAff A) :=
  rfl

@[simp]
theorem mulHeight_zero : mulHeight (0 : Matrix m n K) = 1 := Height.mulHeight_zero

@[simp]
theorem logHeight_zero : logHeight (0 : Matrix m n K) = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_zero, log_one]

theorem mulHeight_neg (A : Matrix m n K) : mulHeight (-A) = mulHeight A :=
  Height.mulHeight_neg _

theorem logHeight_neg (A : Matrix m n K) : logHeight (-A) = logHeight A := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_neg]

theorem mulHeight_transpose (A : Matrix m n K) : mulHeight Aᵀ = mulHeight A :=
  Height.mulHeight_comp_equiv (Equiv.prodComm n m) fun q : m × n ↦ A q.1 q.2

theorem logHeight_transpose (A : Matrix m n K) : logHeight Aᵀ = logHeight A := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_transpose]

theorem mulHeight_submatrix_equiv (A : Matrix m n K) (e : m' ≃ m) (e' : n' ≃ n) :
    mulHeight (A.submatrix e e') = mulHeight A :=
  Height.mulHeight_comp_equiv (e.prodCongr e') fun q : m × n ↦ A q.1 q.2

theorem logHeight_submatrix_equiv (A : Matrix m n K) (e : m' ≃ m) (e' : n' ≃ n) :
    logHeight (A.submatrix e e') = logHeight A := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_submatrix_equiv]

section Basic

variable [Finite m] [Finite n]

theorem one_le_mulHeight (A : Matrix m n K) : 1 ≤ mulHeight A := Height.one_le_mulHeight _

theorem mulHeight_pos (A : Matrix m n K) : 0 < mulHeight A := Height.mulHeight_pos _

theorem mulHeight_ne_zero (A : Matrix m n K) : mulHeight A ≠ 0 := Height.mulHeight_ne_zero _

theorem logHeight_nonneg (A : Matrix m n K) : 0 ≤ logHeight A := Height.logHeight_nonneg _

theorem one_le_mulHeightAff (A : Matrix m n K) : 1 ≤ mulHeightAff A :=
  Height.one_le_mulHeightAff _

theorem mulHeightAff_pos (A : Matrix m n K) : 0 < mulHeightAff A := Height.mulHeightAff_pos _

theorem mulHeightAff_ne_zero (A : Matrix m n K) : mulHeightAff A ≠ 0 :=
  Height.mulHeightAff_ne_zero _

theorem logHeightAff_nonneg (A : Matrix m n K) : 0 ≤ logHeightAff A :=
  Height.logHeightAff_nonneg _

theorem mulHeight_le_mulHeightAff (A : Matrix m n K) : mulHeight A ≤ mulHeightAff A :=
  Height.mulHeight_le_mulHeightAff _

theorem logHeight_le_logHeightAff (A : Matrix m n K) : logHeight A ≤ logHeightAff A :=
  Height.logHeight_le_logHeightAff _

theorem mulHeightAff_col_le (A : Matrix m n K) (j : n) :
    Height.mulHeightAff (fun i ↦ A i j) ≤ mulHeightAff A :=
  Height.mulHeightAff_comp_le (fun i ↦ (i, j)) fun q : m × n ↦ A q.1 q.2

theorem mulHeight_submatrix_le [Finite m'] [Finite n'] (A : Matrix m n K) (f : m' → m)
    (g : n' → n) : mulHeight (A.submatrix f g) ≤ mulHeight A :=
  Height.mulHeight_comp_le (Prod.map f g) fun q : m × n ↦ A q.1 q.2

theorem logHeight_submatrix_le [Finite m'] [Finite n'] (A : Matrix m n K) (f : m' → m)
    (g : n' → n) : logHeight (A.submatrix f g) ≤ logHeight A :=
  Height.logHeight_comp_le (Prod.map f g) fun q : m × n ↦ A q.1 q.2

theorem mulHeight_smul (A : Matrix m n K) {c : K} (hc : c ≠ 0) : mulHeight (c • A) = mulHeight A :=
  Height.mulHeight_smul_eq_mulHeight _ hc

theorem logHeight_smul (A : Matrix m n K) {c : K} (hc : c ≠ 0) : logHeight (c • A) = logHeight A :=
  by rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul _ hc]

end Basic

section Mul

variable [Finite m] [Fintype n] [Finite p]

theorem mulHeight_mul_le [Nonempty n] (A : Matrix m n K) (B : Matrix n p K) :
    mulHeight (A * B) ≤ (Fintype.card n : ℝ) ^ totalWeight K * (mulHeight A * mulHeight B) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ totalWeight K :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have key := Height.mulHeight_sum_comp_le' (K := K) (ι := m × p) (α := n)
    (n := Fintype.card n) Fintype.card_pos (s := fun _ ↦ (univ : Finset n))
    (fun _ ↦ le_of_eq card_univ) (fun k q ↦ ((q.1, k), (k, q.2)))
    (fun r : (m × n) × (n × p) ↦ A r.1.1 r.1.2 * B r.2.1 r.2.2)
  have hL : (fun q : m × p ↦ ∑ k ∈ (univ : Finset n), A q.1 k * B k q.2)
      = fun q : m × p ↦ (A * B) q.1 q.2 := by
    ext q
    rw [Matrix.mul_apply]
  rw [hL] at key
  have hone : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ totalWeight K * (mulHeight A * mulHeight B) :=
    hcard.trans <| le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mulHeight _) (one_le_mulHeight _))
  rcases eq_or_ne (fun q : m × n ↦ A q.1 q.2) 0 with hA | hA
  · have hAB : A * B = 0 := by
      have : A = 0 := by ext i k; exact congrFun hA (i, k)
      simp [this]
    rwa [hAB, mulHeight_zero]
  rcases eq_or_ne (fun q : n × p ↦ B q.1 q.2) 0 with hB | hB
  · have hAB : A * B = 0 := by
      have : B = 0 := by ext k j; exact congrFun hB (k, j)
      simp [this]
    rwa [hAB, mulHeight_zero]
  rwa [Height.mulHeight_fun_mul_eq hA hB] at key

theorem logHeight_mul_le [Nonempty n] (A : Matrix m n K) (B : Matrix n p K) :
    logHeight (A * B) ≤ totalWeight K * log (Fintype.card n) + (logHeight A + logHeight B) := by
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  simp only [logHeight_eq_log_mulHeight]
  refine (log_le_log (mulHeight_pos _) (mulHeight_mul_le A B)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hcard.ne') (mul_ne_zero (mulHeight_ne_zero A) (mulHeight_ne_zero B)),
    log_mul (mulHeight_ne_zero A) (mulHeight_ne_zero B), log_pow]

theorem mulHeight_mulVec_le [Nonempty n] (A : Matrix m n K) (x : n → K) :
    Height.mulHeight (A.mulVec x)
      ≤ (Fintype.card n : ℝ) ^ totalWeight K * mulHeight A * Height.mulHeight x := by
  have := Height.mulHeight_linearMap_apply_le (fun q : m × n ↦ A q.1 q.2) x
  rwa [Nat.card_eq_fintype_card] at this

theorem logHeight_mulVec_le [Nonempty n] (A : Matrix m n K) (x : n → K) :
    Height.logHeight (A.mulVec x)
      ≤ totalWeight K * log (Fintype.card n) + (logHeight A + Height.logHeight x) := by
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  simp only [logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight]
  refine (log_le_log (Height.mulHeight_pos _) (mulHeight_mulVec_le A x)).trans_eq ?_
  rw [mul_assoc, log_mul (pow_ne_zero _ hcard.ne')
      (mul_ne_zero (mulHeight_ne_zero A) (Height.mulHeight_ne_zero x)),
    log_mul (mulHeight_ne_zero A) (Height.mulHeight_ne_zero x), log_pow]

end Mul

section Det

variable [Fintype n] [DecidableEq n]

theorem mulHeight₁_det_le (A : Matrix n n K) :
    Height.mulHeight₁ A.det ≤ (Nat.factorial (Fintype.card n) : ℝ) ^ totalWeight K
      * ∏ j, Height.mulHeightAff fun i ↦ A i j := by
  classical
  set x : n → Option n → K := fun j o ↦ o.elim 1 fun i ↦ A i j with hxdef
  have hxne : ∀ j, x j ≠ 0 := fun j ↦ Height.optionElim_one_ne_zero _
  set w : (n → Option n) → K := fun I ↦ ∏ j, x j (I j) with hwdef
  have hwh : Height.mulHeight w = ∏ j, Height.mulHeightAff fun i ↦ A i j :=
    Height.mulHeight_fun_prod_eq hxne
  set ee : Equiv.Perm n → Fin 2 → K := fun σ ↦ ![((Equiv.Perm.sign σ : ℤ) : K), 1] with heedef
  have hee : ∀ σ i, ee σ i = 1 ∨ ee σ i = -1 := by
    intro σ i
    fin_cases i
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [heedef, h]
    · simp [heedef]
  set s : Fin 2 → Finset (Equiv.Perm n) := ![Finset.univ, {1}] with hsdef
  have hcard : ∀ i, #(s i) ≤ Nat.factorial (Fintype.card n) := by
    intro i
    fin_cases i
    · simp [hsdef, Finset.card_univ, Fintype.card_perm]
    · simpa [hsdef] using (Nat.factorial_pos (Fintype.card n)).nat_succ_le
  set f : Equiv.Perm n → Fin 2 → (n → Option n) :=
    fun σ ↦ ![fun j ↦ some (σ j), fun _ ↦ none] with hfdef
  have key := Height.mulHeight_sum_sign_comp_le' (K := K) (Nat.factorial_pos (Fintype.card n))
    hcard hee f w
  have hval : (fun i ↦ ∑ a ∈ s i, ee a i * w (f a i)) = ![A.det, 1] := by
    ext i
    fin_cases i
    · simp [hsdef, hwdef, hxdef, heedef, hfdef, Matrix.det_apply']
    · simp [hsdef, hwdef, hxdef, heedef, hfdef]
  rw [hval, hwh] at key
  rwa [Height.mulHeight₁_eq_mulHeight]

theorem logHeight₁_det_le (A : Matrix n n K) :
    Height.logHeight₁ A.det ≤ totalWeight K * log (Nat.factorial (Fintype.card n))
      + ∑ j, Height.logHeightAff fun i ↦ A i j := by
  have hf : (0 : ℝ) < Nat.factorial (Fintype.card n) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card n)
  simp only [Height.logHeight₁_eq_log_mulHeight₁, Height.logHeightAff_eq_log_mulHeightAff]
  rw [← log_prod fun j _ ↦ Height.mulHeightAff_ne_zero (fun i ↦ A i j)]
  refine (log_le_log (Height.mulHeight₁_pos _) (mulHeight₁_det_le A)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hf.ne')
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Height.mulHeightAff_ne_zero _), log_pow]

theorem mulHeight₁_det_le_mulHeightAff_pow (A : Matrix n n K) :
    Height.mulHeight₁ A.det ≤ (Nat.factorial (Fintype.card n) : ℝ) ^ totalWeight K
      * mulHeightAff A ^ Fintype.card n := by
  refine (mulHeight₁_det_le A).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∏ j, Height.mulHeightAff (fun i ↦ A i j) ≤ ∏ _j : n, mulHeightAff A :=
        Finset.prod_le_prod₀ (fun j _ ↦ (Height.mulHeightAff_pos _).le)
          fun j _ ↦ mulHeightAff_col_le A j
    _ = mulHeightAff A ^ Fintype.card n := by rw [Finset.prod_const, Finset.card_univ]

theorem logHeight₁_det_le_mulHeightAff_pow (A : Matrix n n K) :
    Height.logHeight₁ A.det ≤ totalWeight K * log (Nat.factorial (Fintype.card n))
      + Fintype.card n * logHeightAff A := by
  have hf : (0 : ℝ) < Nat.factorial (Fintype.card n) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card n)
  simp only [Height.logHeight₁_eq_log_mulHeight₁, logHeightAff_eq_log_mulHeightAff]
  refine (log_le_log (Height.mulHeight₁_pos _) (mulHeight₁_det_le_mulHeightAff_pow A)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hf.ne') (pow_ne_zero _ (mulHeightAff_ne_zero A)), log_pow, log_pow]

end Det

theorem exists_not_mulHeight₁_det_le (c : ℝ) :
    ∃ A : Matrix (Fin 1) (Fin 1) ℚ, ¬ Height.mulHeight₁ A.det ≤ c * mulHeight A := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max c 1)
  have hN1 : (1 : ℝ) < N := (le_max_right c 1).trans_lt hN
  have hN0 : N ≠ 0 := by
    rintro rfl
    norm_num at hN1
  have : NeZero N := ⟨hN0⟩
  refine ⟨Matrix.of ![![(N : ℚ)]], ?_⟩
  rw [mulHeight, Height.mulHeight_eq_one_of_subsingleton, mul_one, Matrix.det_fin_one,
    show (Matrix.of ![![(N : ℚ)]] : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = ((N : ℕ) : ℚ) from rfl,
    Rat.mulHeight₁_natCast]
  exact not_le.2 ((le_max_left c 1).trans_lt hN)

end Matrix

namespace Matrix

variable {K : Type*} [Field K] [NumberField K] {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

@[expose] noncomputable def arakelovMulHeight (A : Matrix m n K) : ℝ :=
  NumberField.arakelovMulHeight fun q : m × n ↦ A q.1 q.2

@[expose] noncomputable def arakelovLogHeight (A : Matrix m n K) : ℝ := log (arakelovMulHeight A)

theorem arakelovLogHeight_eq_log_arakelovMulHeight (A : Matrix m n K) :
    arakelovLogHeight A = log (arakelovMulHeight A) :=
  rfl

@[simp]
theorem arakelovMulHeight_zero : arakelovMulHeight (0 : Matrix m n K) = 1 :=
  NumberField.arakelovMulHeight_zero

theorem one_le_arakelovMulHeight (A : Matrix m n K) : 1 ≤ arakelovMulHeight A :=
  NumberField.one_le_arakelovMulHeight _

theorem arakelovMulHeight_pos (A : Matrix m n K) : 0 < arakelovMulHeight A :=
  NumberField.arakelovMulHeight_pos _

theorem arakelovMulHeight_ne_zero (A : Matrix m n K) : arakelovMulHeight A ≠ 0 :=
  NumberField.arakelovMulHeight_ne_zero _

theorem arakelovLogHeight_nonneg (A : Matrix m n K) : 0 ≤ arakelovLogHeight A :=
  NumberField.arakelovLogHeight_nonneg _

theorem mulHeight_le_arakelovMulHeight (A : Matrix m n K) :
    mulHeight A ≤ arakelovMulHeight A :=
  NumberField.mulHeight_le_arakelovMulHeight _

omit [NumberField K] in

private lemma sum_sq_mul_le_STV12 (v : NumberField.InfinitePlace K) (A : Matrix m n K)
    (B : Matrix n p K) :
    ∑ q : m × p, v ((A * B) q.1 q.2) ^ 2
      ≤ (∑ r : m × n, v (A r.1 r.2) ^ 2) * ∑ t : n × p, v (B t.1 t.2) ^ 2 := by
  calc ∑ q : m × p, v ((A * B) q.1 q.2) ^ 2 = ∑ i, ∑ j, v ((A * B) i j) ^ 2 :=
        Fintype.sum_prod_type ..
    _ ≤ ∑ i, ∑ j, (∑ k, v (A i k) ^ 2) * ∑ k, v (B k j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        calc v ((A * B) i j) ^ 2 = v (∑ k, A i k * B k j) ^ 2 := by rw [Matrix.mul_apply]
          _ ≤ (∑ k, v (A i k) * v (B k j)) ^ 2 := by
              gcongr ?_ ^ 2
              refine (v.1.sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
              exact map_mul ..
          _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ k, v (A i k) ^ 2) * ∑ j, ∑ k, v (B k j) ^ 2 := (Finset.sum_mul_sum ..).symm
    _ = (∑ r : m × n, v (A r.1 r.2) ^ 2) * ∑ t : n × p, v (B t.1 t.2) ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        congr 1
        exact Finset.sum_comm

omit [NumberField K] [Fintype m] [Fintype p] in

private lemma iSup_mul_le_STV12 [Finite m] [Finite p] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (A : Matrix m n K) (B : Matrix n p K) :
    ⨆ q : m × p, v ((A * B) q.1 q.2)
      ≤ (⨆ r : m × n, v (A r.1 r.2)) * ⨆ t : n × p, v (B t.1 t.2) := by
  have hA : (0 : ℝ) ≤ ⨆ r : m × n, v (A r.1 r.2) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hB : (0 : ℝ) ≤ ⨆ t : n × p, v (B t.1 t.2) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  rcases isEmpty_or_nonempty (m × p) with h | h
  · simpa using mul_nonneg hA hB
  refine ciSup_le fun q ↦ ?_
  rw [Matrix.mul_apply]
  refine hv.apply_sum_univ_le.trans ?_
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  refine ciSup_le fun k ↦ ?_
  rw [map_mul]
  gcongr
  · exact Finite.le_ciSup_of_le (q.1, k) le_rfl
  · exact Finite.le_ciSup_of_le (k, q.2) le_rfl

theorem arakelovMulHeight_mul_le (A : Matrix m n K) (B : Matrix n p K) :
    arakelovMulHeight (A * B) ≤ arakelovMulHeight A * arakelovMulHeight B := by
  rcases eq_or_ne (fun q : m × p ↦ (A * B) q.1 q.2) 0 with h0 | h0
  · rw [arakelovMulHeight, h0, NumberField.arakelovMulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_arakelovMulHeight A) (one_le_arakelovMulHeight B)
  have hA : (fun r : m × n ↦ A r.1 r.2) ≠ 0 := by
    intro h
    have hA0 : A = 0 := by ext i k; exact congrFun h (i, k)
    exact h0 (_root_.funext fun q ↦ by simp [hA0])
  have hB : (fun t : n × p ↦ B t.1 t.2) ≠ 0 := by
    intro h
    have hB0 : B = 0 := by ext k j; exact congrFun h (k, j)
    exact h0 (_root_.funext fun q ↦ by simp [hB0])
  have hfinA :
      (fun v : NumberField.FinitePlace K ↦ ⨆ r : m × n, v (A r.1 r.2)).HasFiniteMulSupport :=
    Height.hasFiniteMulSupport_iSup_nonarchAbsVal_STPort hA
  have hfinB :
      (fun v : NumberField.FinitePlace K ↦ ⨆ t : n × p, v (B t.1 t.2)).HasFiniteMulSupport :=
    Height.hasFiniteMulSupport_iSup_nonarchAbsVal_STPort hB
  have hfin0 :
      (fun v : NumberField.FinitePlace K ↦ ⨆ q : m × p, v ((A * B) q.1 q.2)).HasFiniteMulSupport :=
    Height.hasFiniteMulSupport_iSup_nonarchAbsVal_STPort h0
  rw [arakelovMulHeight, arakelovMulHeight, arakelovMulHeight,
    NumberField.arakelovMulHeight_eq h0, NumberField.arakelovMulHeight_eq hA,
    NumberField.arakelovMulHeight_eq hB, mul_mul_mul_comm]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (sum_sq_mul_le_STV12 v A B) (by positivity)
  · rw [← _root_.finprod_mul_distrib hfinA hfinB]
    exact finprod_le_finprod₀ hfin0 (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (hfinA.mul hfinB) fun v ↦ iSup_mul_le_STV12 (NumberField.FinitePlace.add_le v) A B
  · exact _root_.finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  · positivity

theorem arakelovLogHeight_mul_le (A : Matrix m n K) (B : Matrix n p K) :
    arakelovLogHeight (A * B) ≤ arakelovLogHeight A + arakelovLogHeight B := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight]
  refine (log_le_log (arakelovMulHeight_pos _) (arakelovMulHeight_mul_le A B)).trans_eq ?_
  rw [log_mul (arakelovMulHeight_ne_zero A) (arakelovMulHeight_ne_zero B)]

theorem arakelovMulHeight_mulVec_le (A : Matrix m n K) (x : n → K) :
    NumberField.arakelovMulHeight (A.mulVec x)
      ≤ arakelovMulHeight A * NumberField.arakelovMulHeight x :=
  NumberField.arakelovMulHeight_linearMap_apply_le (fun q : m × n ↦ A q.1 q.2) x

theorem arakelovLogHeight_mulVec_le (A : Matrix m n K) (x : n → K) :
    NumberField.arakelovLogHeight (A.mulVec x)
      ≤ arakelovLogHeight A + NumberField.arakelovLogHeight x :=
  NumberField.arakelovLogHeight_linearMap_apply_le (fun q : m × n ↦ A q.1 q.2) x

end Matrix

section Examples

open Height NumberField

private def exA_STV12 : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of ![![1, 1]]

private def exB_STV12 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![1, 1]]

private lemma mulHeight_exA_STV12 : Matrix.mulHeight exA_STV12 = 1 := by
  have h : (fun q : Fin 1 × Fin 2 ↦ exA_STV12 q.1 q.2) = 1 := by
    ext q
    obtain ⟨i, j⟩ := q
    fin_cases i
    fin_cases j <;> rfl
  rw [Matrix.mulHeight, h, mulHeight_one]

private lemma mulHeight_exB_STV12 : Matrix.mulHeight exB_STV12 = 1 := by
  have h : (fun q : Fin 2 × Fin 2 ↦ exB_STV12 q.1 q.2)
      = ((↑) : ℤ → ℚ) ∘ fun q : Fin 2 × Fin 2 ↦ ![![1, 0], ![1, 1]] q.1 q.2 := by
    ext q
    obtain ⟨i, j⟩ := q
    fin_cases i <;> fin_cases j <;> rfl
  have hsup : (⨆ q : Fin 2 × Fin 2, |(![![1, 0], ![1, 1]] : Fin 2 → Fin 2 → ℤ) q.1 q.2|) = 1 :=
    le_antisymm
      (ciSup_le fun q ↦ by obtain ⟨i, j⟩ := q; fin_cases i <;> fin_cases j <;> decide)
      (Finite.le_ciSup_of_le (0, 0) (by decide))
  rw [Matrix.mulHeight, h, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hsup]
  norm_num

private lemma mulHeight_exA_mul_exB_STV12 : Matrix.mulHeight (exA_STV12 * exB_STV12) = 2 := by
  have h : (fun q : Fin 1 × Fin 2 ↦ (exA_STV12 * exB_STV12) q.1 q.2)
      = ((↑) : ℤ → ℚ) ∘ fun q : Fin 1 × Fin 2 ↦ ![2, 1] q.2 := by
    ext q
    obtain ⟨i, j⟩ := q
    fin_cases i
    fin_cases j <;> norm_num [exA_STV12, exB_STV12, Matrix.mul_apply, Fin.sum_univ_two]
  have hsup : (⨆ q : Fin 1 × Fin 2, |(![2, 1] : Fin 2 → ℤ) q.2|) = 2 :=
    le_antisymm
      (ciSup_le fun q ↦ by
        obtain ⟨i, j⟩ := q
        fin_cases i
        fin_cases j <;> decide)
      (Finite.le_ciSup_of_le (0, 0) (by decide))
  rw [Matrix.mulHeight, h, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hsup]
  norm_num

example :
    Matrix.mulHeight (exA_STV12 * exB_STV12) = 2 ∧ Matrix.mulHeight exA_STV12 = 1 ∧ Matrix.mulHeight exB_STV12 = 1
      ∧ (Fintype.card (Fin 2) : ℝ) ^ totalWeight ℚ = 2 := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  exact ⟨mulHeight_exA_mul_exB_STV12, mulHeight_exA_STV12, mulHeight_exB_STV12, by rw [hw]; norm_num⟩

private lemma mulHeight_map_eq_STV12 {K : Type*} [Field K] [NumberField K] {m' n' : Type*} [Finite m']
    [Finite n'] (M : Matrix m' n' ℚ) :
    Matrix.mulHeight (M.map (algebraMap ℚ K)) = Matrix.mulHeight M ^ Module.finrank ℚ K := by
  have he : (fun q : m' × n' ↦ (M.map (algebraMap ℚ K)) q.1 q.2)
      = algebraMap ℚ K ∘ fun q : m' × n' ↦ M q.1 q.2 := rfl
  rw [Matrix.mulHeight, Matrix.mulHeight, he]
  exact (NumberField.mulHeight_pow_finrank _).symm

example (K : Type*) [Field K] [NumberField K] :
    Matrix.mulHeight (exA_STV12.map (algebraMap ℚ K) * exB_STV12.map (algebraMap ℚ K)) = 2 ^ totalWeight K
      ∧ Matrix.mulHeight (exA_STV12.map (algebraMap ℚ K)) = 1
      ∧ Matrix.mulHeight (exB_STV12.map (algebraMap ℚ K)) = 1 := by
  have hdeg : totalWeight K = Module.finrank ℚ K := NumberField.totalWeight_eq_finrank K
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, mulHeight_map_eq_STV12, mulHeight_exA_mul_exB_STV12, hdeg]
  · rw [mulHeight_map_eq_STV12, mulHeight_exA_STV12, one_pow]
  · rw [mulHeight_map_eq_STV12, mulHeight_exB_STV12, one_pow]

example :
    ¬ Matrix.mulHeight ((0 : Matrix (Fin 1) (Fin 0) ℚ) * (0 : Matrix (Fin 0) (Fin 1) ℚ))
      ≤ (Fintype.card (Fin 0) : ℝ) ^ totalWeight ℚ
          * (Matrix.mulHeight (0 : Matrix (Fin 1) (Fin 0) ℚ)
              * Matrix.mulHeight (0 : Matrix (Fin 0) (Fin 1) ℚ)) := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  rw [Matrix.zero_mul, Matrix.mulHeight_zero, Matrix.mulHeight_zero, Matrix.mulHeight_zero, hw]
  norm_num

example {K : Type*} [Field K] [NumberField K] {m : Type*} [Fintype m] (A : Matrix m (Fin 1) K) :
    Matrix.arakelovMulHeight (A * (1 : Matrix (Fin 1) (Fin 1) K))
      = Matrix.arakelovMulHeight A * Matrix.arakelovMulHeight (1 : Matrix (Fin 1) (Fin 1) K) := by
  have h1 : Matrix.arakelovMulHeight (1 : Matrix (Fin 1) (Fin 1) K) = 1 :=
    arakelovMulHeight_eq_one_of_subsingleton _
  rw [Matrix.mul_one, h1, mul_one]

end Examples

end

end SubspaceVendoredSource12

/- Upstream proof source: ArithmeticHeights.RowSpace; private names suffixed STV13. -/
section SubspaceVendoredSource13
 

public section

namespace Matrix

open Module Submodule exteriorPower

section Minors

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

theorem plucker_row_eq_det_submatrix (A : Matrix (Fin m) ι R) (s : Set.powersetCard ι m) :
    plucker m A.row s =
      (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rfl

theorem plucker_row_eq_det_submatrix_orderIso (A : Matrix (Fin m) ι R)
    (s : Set.powersetCard ι m) :
    plucker m A.row s =
      (A.submatrix id fun j ↦
        (((s : Finset ι).orderIsoOfFin (Set.powersetCard.card_eq s) j : ι))).det := by
  rw [plucker_row_eq_det_submatrix]
  simp only [Finset.coe_orderIsoOfFin_apply]

end Minors

section RowOps

variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}

theorem row_mul_eq_comp (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    (U * A).row = ⇑A.vecMulLinear ∘ U.row :=
  rfl

theorem row_one_eq_basisFun :
    (1 : Matrix (Fin m) (Fin m) R).row = ⇑(Pi.basisFun R (Fin m)) := by
  funext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem ιMulti_row_eq_det_smul (U : Matrix (Fin m) (Fin m) R) :
    ιMulti R m U.row = U.det • ιMulti R m (1 : Matrix (Fin m) (Fin m) R).row := by
  refine (plucker_eq_smul_iff ..).1 ?_
  funext s
  rw [plucker_fin_eq_det, Pi.smul_apply, plucker_fin_eq_det, smul_eq_mul,
    show of U.row = U from rfl, show of (1 : Matrix (Fin m) (Fin m) R).row = 1 from rfl,
    det_one, mul_one]

theorem ιMulti_row_mul (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    ιMulti R m (U * A).row = U.det • ιMulti R m A.row := by
  rw [row_mul_eq_comp U, ← map_apply_ιMulti, ιMulti_row_eq_det_smul U, map_smul,
    map_apply_ιMulti, ← row_mul_eq_comp 1, Matrix.one_mul]

end RowOps

section Plucker

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

theorem plucker_row_mul (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    plucker m (U * A).row = U.det • plucker m A.row :=
  (plucker_eq_smul_iff ..).2 (ιMulti_row_mul U A)

end Plucker

section Span

variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in

theorem span_range_row_mul_le (U : Matrix n n R) (A : Matrix n ι R) :
    span R (Set.range (U * A).row) ≤ span R (Set.range A.row) := by
  rw [← range_vecMulLinear A, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨U.row i, rfl⟩

theorem span_range_row_mul {U : Matrix n n R} (hU : IsUnit U.det)
    (A : Matrix n ι R) :
    span R (Set.range (U * A).row) = span R (Set.range A.row) := by
  refine le_antisymm (span_range_row_mul_le U A) ?_
  calc span R (Set.range A.row)
      = span R (Set.range (U⁻¹ * (U * A)).row) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul U hU, Matrix.one_mul]
    _ ≤ span R (Set.range (U * A).row) := span_range_row_mul_le _ _

@[simp]
theorem span_range_row_one : span R (Set.range (1 : Matrix (Fin m) (Fin m) R).row) = ⊤ := by
  rw [row_one_eq_basisFun]
  exact (Pi.basisFun R (Fin m)).span_eq

theorem span_range_row_eq_top_of_isUnit {U : Matrix (Fin m) (Fin m) R} (hU : IsUnit U.det) :
    span R (Set.range U.row) = ⊤ := by
  have h := span_range_row_mul hU (1 : Matrix (Fin m) (Fin m) R)
  rwa [Matrix.mul_one, span_range_row_one] at h

end Span

section Rank

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {m : ℕ}

theorem linearIndependent_row_iff_rank_eq (A : Matrix (Fin m) ι K) :
    LinearIndependent K A.row ↔ A.rank = m := by
  rw [rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
    Set.finrank]
  exact eq_comm

theorem exists_submatrix_row_linearIndependent (A : Matrix (Fin m) ι K) :
    ∃ (R : ℕ) (f : Fin R → Fin m), A.rank = R ∧
      LinearIndependent K (A.submatrix f id).row ∧
      span K (Set.range (A.submatrix f id).row) = span K (Set.range A.row) := by
  classical
  obtain ⟨b, -, -, hsp, hind⟩ :=
    exists_linearIndepOn_extension (K := K) (v := A.row) (linearIndepOn_empty K A.row)
      (Set.empty_subset (Set.univ : Set (Fin m)))
  set s : Finset (Fin m) := b.toFinset with hs
  set R : ℕ := s.card with hR
  set E : Fin R ≃ ↥b :=
    (s.orderIsoOfFin hR.symm).toEquiv.trans (Equiv.subtypeEquivRight fun x ↦ Set.mem_toFinset)
    with hE
  have hindB : LinearIndependent K (A.submatrix (fun i ↦ (E i : Fin m)) id).row :=
    hind.comp E E.injective
  have hrange : Set.range (fun i : Fin R ↦ ((E i : Fin m))) = b := by
    rw [show (fun i : Fin R ↦ ((E i : Fin m))) = Subtype.val ∘ E from rfl,
      Set.range_comp, E.range_eq_univ, Set.image_univ, Subtype.range_coe]
  have himg : Set.range (A.submatrix (fun i ↦ (E i : Fin m)) id).row = A.row '' b := by
    rw [show (A.submatrix (fun i ↦ (E i : Fin m)) id).row
        = A.row ∘ (fun i : Fin R ↦ ((E i : Fin m))) from rfl, Set.range_comp, hrange]
  have hspanB : span K (Set.range (A.submatrix (fun i ↦ (E i : Fin m)) id).row)
      = span K (Set.range A.row) := by
    rw [himg]
    refine le_antisymm (span_mono ?_) (span_le.2 ?_)
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
    · rw [← Set.image_univ]
      exact hsp
  refine ⟨R, fun i ↦ (E i : Fin m), ?_, hindB, hspanB⟩
  rw [rank_eq_finrank_span_row, ← hspanB, finrank_span_eq_card hindB, Fintype.card_fin]

theorem linearIndependent_row_iff_plucker_row_ne_zero [LinearOrder ι] (A : Matrix (Fin m) ι K) :
    LinearIndependent K A.row ↔ plucker m A.row ≠ 0 := by
  rw [ne_eq, plucker_eq_zero_iff, not_not]

end Rank

section Height

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
  [LinearOrder ι] {m : ℕ} {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}

theorem mulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).mulHeight =
      Height.mulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.mulHeight_span_range hA]
  exact congrArg _ (_root_.funext (plucker_row_eq_det_submatrix A))

theorem logHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).logHeight =
      Height.logHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.logHeight_span_range hA]
  exact congrArg _ (_root_.funext (plucker_row_eq_det_submatrix A))

theorem mulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).mulHeight = (span K (Set.range A.row)).mulHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem logHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).logHeight = (span K (Set.range A.row)).logHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem mulHeight_plucker_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    Height.mulHeight (plucker m (U * A).row) = Height.mulHeight (plucker m A.row) := by
  rw [plucker_row_mul, Height.mulHeight_smul_eq_mulHeight _ hU.ne_zero]

theorem logHeight_plucker_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    Height.logHeight (plucker m (U * A).row) = Height.logHeight (plucker m A.row) :=
  congrArg Real.log (mulHeight_plucker_row_mul hU A)

end Height

section ArakelovHeight

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
  {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}

theorem arakelovMulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).arakelovMulHeight =
      NumberField.arakelovMulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.arakelovMulHeight_span_range hA]
  exact congrArg _ (_root_.funext (plucker_row_eq_det_submatrix A))

theorem arakelovLogHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).arakelovLogHeight =
      NumberField.arakelovLogHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.arakelovLogHeight_span_range hA]
  exact congrArg _ (_root_.funext (plucker_row_eq_det_submatrix A))

theorem arakelovMulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).arakelovMulHeight =
      (span K (Set.range A.row)).arakelovMulHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem arakelovLogHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).arakelovLogHeight =
      (span K (Set.range A.row)).arakelovLogHeight :=
  congrArg _ (span_range_row_mul hU A)

end ArakelovHeight

section AbsoluteHeight

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Fintype ι]
  [LinearOrder ι] {m : ℕ} {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}

theorem absMulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).absMulHeight =
      NumberField.absMulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.absMulHeight_span_range hA]
  exact congrArg _ (_root_.funext (plucker_row_eq_det_submatrix A))

theorem absLogHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).absLogHeight =
      NumberField.absLogHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.absLogHeight_span_range hA]
  exact congrArg _ (_root_.funext (plucker_row_eq_det_submatrix A))

theorem absMulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).absMulHeight = (span K (Set.range A.row)).absMulHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem absLogHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).absLogHeight = (span K (Set.range A.row)).absLogHeight :=
  congrArg _ (span_range_row_mul hU A)

end AbsoluteHeight

end Matrix

section Examples

open Matrix Submodule exteriorPower

example :
    plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{0, 1}, Set.powersetCard.mem_iff.2 (by decide)⟩ = 1 ∧
      plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{0, 2}, Set.powersetCard.mem_iff.2 (by decide)⟩ = 3 ∧
      plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{1, 2}, Set.powersetCard.mem_iff.2 (by decide)⟩ = -2 := by
  have h01 : ⇑(({0, 1} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![0, 1] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  have h02 : ⇑(({0, 2} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![0, 2] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  have h12 : ⇑(({1, 2} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![1, 2] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.plucker_row_eq_det_submatrix, h01, Matrix.det_fin_two]
    norm_num
  · rw [Matrix.plucker_row_eq_det_submatrix, h02, Matrix.det_fin_two]
    norm_num
  · rw [Matrix.plucker_row_eq_det_submatrix, h12, Matrix.det_fin_two]
    norm_num

example : ∃ U A : Matrix (Fin 2) (Fin 2) ℚ, IsUnit U.det ∧
    (span ℚ (Set.range (U * A).row)).mulHeight = (span ℚ (Set.range A.row)).mulHeight ∧
    Matrix.mulHeight (U * A) ≠ Matrix.mulHeight A := by
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℚ, ∀ i j, U i j = ![![1, 0], ![3, 1]] i j :=
    ⟨Matrix.of ![![1, 0], ![3, 1]], fun _ _ ↦ rfl⟩
  have hU : IsUnit U.det := by
    rw [Matrix.det_fin_two]
    simp only [hUdef]
    norm_num
  have h1 : Matrix.mulHeight (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
    have hx : Matrix.mulHeight (1 : Matrix (Fin 2) (Fin 2) ℚ)
        = Height.mulHeight (((↑) : ℤ → ℚ) ∘
          fun q : Fin 2 × Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2) := by
      refine congrArg Height.mulHeight (_root_.funext fun q ↦ ?_)
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> simp
    have hs : (⨆ q : Fin 2 × Fin 2, |(1 : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2|) = 1 := by
      refine le_antisymm (ciSup_le fun q ↦ ?_)
        (le_ciSup_of_le (Finite.bddAbove_range _) (0, 0) (by simp))
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> simp
    rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
    norm_num
  have h3 : Matrix.mulHeight U = 3 := by
    have hx : Matrix.mulHeight U = Height.mulHeight (((↑) : ℤ → ℚ) ∘
        fun q : Fin 2 × Fin 2 ↦ (![![1, 0], ![3, 1]] : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2) := by
      refine congrArg Height.mulHeight (_root_.funext fun q ↦ ?_)
      obtain ⟨i, j⟩ := q
      rw [hUdef]
      fin_cases i <;> fin_cases j <;> simp
    have hs : (⨆ q : Fin 2 × Fin 2, |(![![1, 0], ![3, 1]] : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2|)
        = 3 := by
      refine le_antisymm (ciSup_le fun q ↦ ?_)
        (le_ciSup_of_le (Finite.bddAbove_range _) (1, 0) (by norm_num))
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
    norm_num
  refine ⟨U, 1, hU, Matrix.mulHeight_span_range_row_mul hU 1, ?_⟩
  rw [Matrix.mul_one, h1, h3]
  norm_num

example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {m : ℕ} (A : Matrix (Fin m) ι K) (hA : LinearIndependent K A.row)
    {U : Matrix (Fin m) (Fin m) K} (hU : IsUnit U.det) :
    (span K (Set.range A.row)).mulHeight = Height.mulHeight (plucker m A.row) ∧
      (span K (Set.range (U * A).row)).mulHeight = (span K (Set.range A.row)).mulHeight ∧
      LinearMap.range A.vecMulLinear = span K (Set.range A.row) :=
  ⟨Submodule.mulHeight_span_range hA, Matrix.mulHeight_span_range_row_mul hU A,
    range_vecMulLinear A⟩

end Examples

end

end SubspaceVendoredSource13

/- Upstream proof source: ArithmeticHeights.Duality; private names suffixed STV14. -/
section SubspaceVendoredSource14
 

public section

open Finset Module Set.powersetCard exteriorPower

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}

theorem mulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    mulHeight y = mulHeight x := by
  have hv (v : AbsoluteValue K ℝ) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi, v.map_neg]
  have hzero : y = 0 ↔ x = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine ⟨fun h0 i ↦ ?_, fun h0 i ↦ ?_⟩ <;> rcases h i with hi | hi
    · rw [← hi]; exact h0 i
    · have := h0 i; rw [hi, neg_eq_zero] at this; exact this
    · rw [hi, h0 i]
    · rw [hi, h0 i, neg_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero.2 rfl]
  · have hy : y ≠ 0 := fun h0 ↦ hx (hzero.1 h0)
    rw [mulHeight_eq hx, mulHeight_eq hy]
    congr 1
    · exact congrArg Multiset.prod (Multiset.map_congr rfl fun v _ ↦ iSup_congr (hv v))
    · exact finprod_congr fun v ↦ iSup_congr (hv v.val)

theorem logHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    logHeight y = logHeight x := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_eq_of_forall_eq_or_eq_neg h]

end Height

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*}

section Arakelov

variable [NumberField K] [Fintype ι]

theorem arakelovMulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K}
    (h : ∀ i, y i = x i ∨ y i = -x i) : arakelovMulHeight y = arakelovMulHeight x := by
  have hinf (v : InfinitePlace K) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi]; exact v.1.map_neg _
  have hfin (v : FinitePlace K) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi]; simp
  have hzero : y = 0 ↔ x = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine ⟨fun h0 i ↦ ?_, fun h0 i ↦ ?_⟩ <;> rcases h i with hi | hi
    · rw [← hi]; exact h0 i
    · have := h0 i; rw [hi, neg_eq_zero] at this; exact this
    · rw [hi, h0 i]
    · rw [hi, h0 i, neg_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero.2 rfl]
  · have hy : y ≠ 0 := fun h0 ↦ hx (hzero.1 h0)
    rw [arakelovMulHeight_eq hx, arakelovMulHeight_eq hy]
    congr 1
    · exact Finset.prod_congr rfl fun v _ ↦ by
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [hinf v i]]
    · exact finprod_congr fun v ↦ iSup_congr (hfin v)

theorem arakelovLogHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K}
    (h : ∀ i, y i = x i ∨ y i = -x i) : arakelovLogHeight y = arakelovLogHeight x := by
  rw [arakelovLogHeight, arakelovLogHeight, arakelovMulHeight_eq_of_forall_eq_or_eq_neg h]

end Arakelov

section Absolute

variable [CharZero K] [Finite ι]

theorem absMulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    absMulHeight y = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have hmem (i : ι) : y i ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rcases h i with hi | hi
      · exact hi ▸ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
      · exact hi ▸ neg_mem (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
    have hmemx (i : ι) : x i ∈ IntermediateField.adjoin ℚ (Set.range x) :=
      IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range x)) :=
      IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
        obtain ⟨i, rfl⟩ := hz; exact hx i
    have : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := {}
    rw [absMulHeight_eq_of_mem hmem, absMulHeight_eq_of_mem hmemx]
    refine congrArg (· ^ _) (Height.mulHeight_eq_of_forall_eq_or_eq_neg fun i ↦ ?_)
    rcases h i with hi | hi
    · exact Or.inl (Subtype.ext hi)
    · exact Or.inr (Subtype.ext hi)
  · have hy : ¬ ∀ i, IsIntegral ℚ (y i) := fun hy ↦ hx fun i ↦ by
      rcases h i with hi | hi
      · exact hi ▸ hy i
      · have := (hy i).neg
        rwa [hi, neg_neg] at this
    rw [absMulHeight_eq_one_of_not_isIntegral hx, absMulHeight_eq_one_of_not_isIntegral hy]

theorem absLogHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    absLogHeight y = absLogHeight x := by
  rw [absLogHeight_eq_log_absMulHeight, absLogHeight_eq_log_absMulHeight,
    absMulHeight_eq_of_forall_eq_or_eq_neg h]

end Absolute

end NumberField

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {k l : ℕ}

private lemma mul_eq_submatrix_mul_submatrix_STV14 {m p r : Type*} [Fintype r]
    (X : Matrix m ι R) (Y : Matrix ι p R) (e : r ≃ ι) :
    X * Y = X.submatrix id e * Y.submatrix e id := by
  rw [Matrix.submatrix_mul_equiv X Y id e id, Matrix.submatrix_id_id]

variable [LinearOrder ι]

private noncomputable def enumEquiv_STV14 {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    Fin k ⊕ Fin l ≃ ι :=
  (Equiv.sumCongr (s.orderIsoOfFin hs).toEquiv
    ((sᶜ.orderIsoOfFin hsc).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ s))

private lemma enumEquiv_inl_STV14 {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (a : Fin k) :
    enumEquiv_STV14 hs hsc (Sum.inl a) = s.orderEmbOfFin hs a :=
  Finset.coe_orderIsoOfFin_apply s hs a

private lemma enumEquiv_inr_STV14 {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (b : Fin l) :
    enumEquiv_STV14 hs hsc (Sum.inr b) = sᶜ.orderEmbOfFin hsc b :=
  Finset.coe_orderIsoOfFin_apply sᶜ hsc b

private theorem det_submatrix_inl_eq_mul_STV14 (C D : Matrix (Fin k ⊕ Fin l) ι R) (hCD : C * Dᵀ = 1)
    {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det
      = (C.submatrix id (enumEquiv_STV14 hs hsc)).det *
          ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc)).det := by
  classical
  have hdual (r c : Fin k ⊕ Fin l) :
      ∑ i, C r i * D c i = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) R) r c := by
    rw [← hCD, Matrix.mul_apply]
    rfl
  set E : Matrix ι (Fin k ⊕ Fin l) R :=
    Matrix.of fun i r ↦ Sum.elim (fun a ↦ if i = s.orderEmbOfFin hs a then 1 else 0)
      (fun b ↦ D (Sum.inr b) i) r with hE
  have hCE : C * E = Matrix.fromBlocks
      ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)) 0
      ((C.submatrix Sum.inr id).submatrix id (s.orderEmbOfFin hs)) 1 := by
    ext r c
    rcases c with a | b
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, mul_ite, Finset.sum_ite_eq' Finset.univ]
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, hdual _ (Sum.inr b), Matrix.one_apply]
  have hEσ : E.submatrix (enumEquiv_STV14 hs hsc) id = Matrix.fromBlocks 1
      (Matrix.of fun a' b ↦ D (Sum.inr b) (s.orderEmbOfFin hs a')) 0
      ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc))ᵀ := by
    ext r c
    rcases r with a' | b' <;> rcases c with a | b
    · simp only [Matrix.submatrix_apply, id_eq, enumEquiv_inl_STV14, hE, Matrix.of_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      exact if_congr ⟨fun h ↦ (s.orderEmbOfFin hs).injective h, fun h ↦ by rw [h]⟩ rfl rfl
    · simp [hE, enumEquiv_inl_STV14]
    · have hne : sᶜ.orderEmbOfFin hsc b' ≠ s.orderEmbOfFin hs a := by
        intro hcon
        have h1 : sᶜ.orderEmbOfFin hsc b' ∈ sᶜ := sᶜ.orderEmbOfFin_mem hsc b'
        rw [hcon, Finset.mem_compl] at h1
        exact h1 (s.orderEmbOfFin_mem hs a)
      simp [hE, enumEquiv_inr_STV14, hne]
    · simp [hE, enumEquiv_inr_STV14, Matrix.transpose_apply]
  have hdet : (C * E).det = ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det := by
    rw [hCE, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [← hdet, mul_eq_submatrix_mul_submatrix_STV14 C E (enumEquiv_STV14 hs hsc), Matrix.det_mul, hEσ,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_transpose]

end Matrix

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {r : Type*} [Fintype r] [DecidableEq r]

omit [Fintype ι] in

theorem det_submatrix_equiv_eq_or_eq_neg (X : Matrix r ι K) (e₁ e₂ : r ≃ ι) :
    (X.submatrix id e₁).det = (X.submatrix id e₂).det ∨
      (X.submatrix id e₁).det = -(X.submatrix id e₂).det := by
  have h : X.submatrix id e₁ = (X.submatrix id e₂).submatrix id (e₁.trans e₂.symm) := by
    ext i j
    simp
  rw [h, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e₁.trans e₂.symm)) with hs | hs <;> rw [hs] <;> simp

theorem isUnit_det_submatrix_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) (e : r ≃ ι) : IsUnit (C.submatrix id e).det :=
  IsUnit.of_mul_eq_one ((Dᵀ).submatrix e id).det <| by
    rw [← Matrix.det_mul, ← mul_eq_submatrix_mul_submatrix_STV14, hCD, Matrix.det_one]

omit [Fintype r] in

theorem linearIndependent_row_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) : LinearIndependent K C.row := by
  refine linearIndependent_iff'.2 fun t g hg i hi ↦ ?_
  have h := congrArg (· ⬝ᵥ D.row i) hg
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h
  rw [Finset.sum_congr rfl fun j _ ↦ by
    rw [show C.row j ⬝ᵥ D.row i = (C * Dᵀ) j i from rfl, hCD]] at h
  simpa [Matrix.one_apply, Finset.sum_ite_eq' t, hi] using h

private lemma eq_sum_dotProduct_smul_row_STV14 {C D : Matrix r ι K} (hCD : C * Dᵀ = 1)
    (hcard : Fintype.card r = Fintype.card ι) (x : ι → K) :
    x = ∑ j, (C.row j ⬝ᵥ x) • D.row j := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  have hsq : (Dᵀ.submatrix e id) * (C.submatrix id e) = 1 := by
    refine mul_eq_one_comm.1 ?_
    rw [← mul_eq_submatrix_mul_submatrix_STV14, hCD]
  have hDC : Dᵀ * C = 1 := by
    have hsub : (Dᵀ * C).submatrix e e = (Dᵀ.submatrix e id) * (C.submatrix id e) := by
      ext a b
      simp [Matrix.mul_apply]
    have h : (Dᵀ * C).submatrix e e = (1 : Matrix ι ι K).submatrix e e := by
      rw [hsub, hsq, Matrix.submatrix_one_equiv]
    have h2 := congrArg (fun M ↦ M.submatrix e.symm e.symm) h
    simpa [Matrix.submatrix_submatrix] using h2
  funext i
  have hx : x i = ∑ a, (Dᵀ * C) i a * x a := by
    rw [hDC]
    simp [Matrix.one_apply, Finset.sum_ite_eq]
  rw [hx, Finset.sum_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.row, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

theorem plucker_inl_eq_or_eq_neg [LinearOrder ι] {k l : ℕ} (C D : Matrix (Fin k ⊕ Fin l) ι K)
    (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι) (e : Fin k ⊕ Fin l ≃ ι)
    (s : Set.powersetCard ι k) :
    exteriorPower.plucker k (C.submatrix Sum.inl id).row s =
        (C.submatrix id e).det *
          exteriorPower.plucker l (D.submatrix Sum.inr id).row (Set.powersetCard.compl hlk s) ∨
      exteriorPower.plucker k (C.submatrix Sum.inl id).row s =
        -((C.submatrix id e).det *
          exteriorPower.plucker l (D.submatrix Sum.inr id).row (Set.powersetCard.compl hlk s)) := by
  have hs : (s : Finset ι).card = k := Set.powersetCard.card_eq s
  have hsc : ((s : Finset ι))ᶜ.card = l := by
    rw [Finset.card_compl, hs]
    omega
  rw [Matrix.plucker_row_eq_det_submatrix, Matrix.plucker_row_eq_det_submatrix,
    Matrix.det_submatrix_inl_eq_mul_STV14 C D hCD hs hsc]
  rcases det_submatrix_equiv_eq_or_eq_neg C (Matrix.enumEquiv_STV14 hs hsc) e with hsign | hsign
  · refine Or.inl ?_
    rw [hsign]
    rfl
  · refine Or.inr ?_
    rw [hsign, neg_mul]
    rfl

end Matrix

namespace Submodule

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {k l : ℕ}

theorem mem_comap_piEquiv_dualAnnihilator {V : Submodule K (ι → K)} {x : ι → K} :
    x ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ↔ ∀ v ∈ V, v ⬝ᵥ x = 0 := by
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  refine forall₂_congr fun v _ ↦ ?_
  rw [show ((Module.piEquiv ι K K).toLinearMap x) v = Module.piEquiv ι K K x v from rfl,
    Module.piEquiv_apply_apply]
  simp [dotProduct]

omit [Fintype ι] in

theorem comap_piEquiv_dualAnnihilator_eq_map [Finite ι] (V : Submodule K (ι → K)) :
    V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap
      = V.dualAnnihilator.map (Module.piEquiv ι K K).symm.toLinearMap := by
  ext x
  rw [Submodule.mem_comap, Submodule.mem_map]
  refine ⟨fun h ↦ ⟨Module.piEquiv ι K K x, h, (Module.piEquiv ι K K).symm_apply_apply x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rwa [show (Module.piEquiv ι K K).toLinearMap ((Module.piEquiv ι K K).symm.toLinearMap y) = y from
    (Module.piEquiv ι K K).apply_symm_apply y]

private lemma span_le_ker_piEquiv_STV14 {s : Set (ι → K)} {x : ι → K} (h : ∀ v ∈ s, v ⬝ᵥ x = 0) :
    span K s ≤ LinearMap.ker (Module.piEquiv ι K K x) := by
  rw [Submodule.span_le]
  intro v hv
  simpa only [SetLike.mem_coe, LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul,
    dotProduct] using h v hv

theorem exists_dual_matrices (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ C D : Matrix (Fin k ⊕ Fin l) ι K, C * Dᵀ = 1 ∧
      span K (Set.range (C.submatrix Sum.inl id).row) = V := by
  classical
  obtain ⟨W, hW⟩ := V.exists_isCompl
  have hWrank : finrank K W = l := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, hk, Module.finrank_pi] at h
    omega
  let bV := Module.finBasisOfFinrankEq K V hk
  let bW := Module.finBasisOfFinrankEq K W hWrank
  let c : Module.Basis (Fin k ⊕ Fin l) K (ι → K) :=
    (bV.prod bW).map (V.prodEquivOfIsCompl W hW)
  have hcl (a : Fin k) : c (Sum.inl a) = (bV a : ι → K) := by
    simp only [c, Module.Basis.map_apply]
    rw [show (bV.prod bW) (Sum.inl a) = ((bV a : V), (0 : W)) from
      Prod.ext (bV.prod_apply_inl_fst bW a) (bV.prod_apply_inl_snd bW a)]
    simp [V.coe_prodEquivOfIsCompl' W hW ((bV a : V), (0 : W))]
  refine ⟨Matrix.of fun r ↦ (c r), Matrix.of fun s i ↦ c.coord s (Pi.basisFun K ι i), ?_, ?_⟩
  · ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : ∑ i, c r i * c.coord s (Pi.basisFun K ι i) = c.coord s (c r) := by
      conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (c r)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, smul_eq_mul, Pi.basisFun_repr]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [this, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  · have hrange : Set.range ((Matrix.of fun r ↦ (c r) : Matrix (Fin k ⊕ Fin l) ι K).submatrix
        Sum.inl id).row = V.subtype '' (Set.range bV) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (_root_.funext fun a ↦ hcl a)
    rw [hrange, Submodule.span_image, bV.span_eq, Submodule.map_top,
      Submodule.range_subtype]

variable [LinearOrder ι]

omit [LinearOrder ι] in

theorem span_range_inr_row_eq {V : Submodule K (ι → K)} {C D : Matrix (Fin k ⊕ Fin l) ι K}
    (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι)
    (hV : span K (Set.range (C.submatrix Sum.inl id).row) = V) :
    span K (Set.range (D.submatrix Sum.inr id).row)
      = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
  have hdual (r t : Fin k ⊕ Fin l) :
      C.row r ⬝ᵥ D.row t = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K) r t := by
    rw [← hCD]
    rfl
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_
  · rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, mem_comap_piEquiv_dualAnnihilator]
    intro v hv
    rw [← hV] at hv
    have hker := span_le_ker_piEquiv_STV14 (s := Set.range (C.submatrix Sum.inl id).row)
      (x := (D.submatrix Sum.inr id).row b) (fun y hy ↦ ?_) hv
    · simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct]
        using hker
    · obtain ⟨a, rfl⟩ := hy
      rw [show (C.submatrix Sum.inl id).row a ⬝ᵥ (D.submatrix Sum.inr id).row b
        = C.row (Sum.inl a) ⬝ᵥ D.row (Sum.inr b) from rfl, hdual]
      simp
  · rw [mem_comap_piEquiv_dualAnnihilator] at hx
    have hzero (a : Fin k) : C.row (Sum.inl a) ⬝ᵥ x = 0 :=
      hx _ (hV ▸ Submodule.subset_span ⟨a, rfl⟩)
    have hmem : (∑ j, (C.row j ⬝ᵥ x) • D.row j)
        ∈ span K (Set.range (D.submatrix Sum.inr id).row) := by
      rw [Fintype.sum_sum_type]
      simp only [hzero, zero_smul, Finset.sum_const_zero, zero_add]
      exact Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    rwa [← Matrix.eq_sum_dotProduct_smul_row_STV14 hCD hcard x] at hmem

theorem exists_plucker_eq_plucker_compl (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ (v : Fin k → (ι → K)) (w : Fin l → (ι → K)) (c : K), c ≠ 0 ∧
      LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        exteriorPower.plucker k v s
            = c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s) ∨
          exteriorPower.plucker k v s
            = -(c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s)) := by
  classical
  obtain ⟨C, D, hCD, hV⟩ := exists_dual_matrices V hk hlk
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨e₀⟩ := Fintype.truncEquivOfCardEq hcard
  have hDC : D * Cᵀ = 1 := by
    have h := congrArg Matrix.transpose hCD
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  refine ⟨(C.submatrix Sum.inl id).row, (D.submatrix Sum.inr id).row, (C.submatrix id e₀).det,
    (Matrix.isUnit_det_submatrix_of_mul_transpose_eq_one hCD e₀).ne_zero,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hCD).comp _ Sum.inl_injective,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hDC).comp _ Sum.inr_injective,
    hV, span_range_inr_row_eq hCD hlk hV, fun s ↦ ?_⟩
  have hs : (s : Finset ι).card = k := Set.powersetCard.card_eq s
  have hsc : ((s : Finset ι))ᶜ.card = l := by
    rw [Finset.card_compl, hs]
    omega
  rw [Matrix.plucker_row_eq_det_submatrix, Matrix.plucker_row_eq_det_submatrix,
    Matrix.det_submatrix_inl_eq_mul_STV14 C D hCD hs hsc]
  rcases Matrix.det_submatrix_equiv_eq_or_eq_neg C (Matrix.enumEquiv_STV14 hs hsc) e₀ with hsign | hsign
  · refine Or.inl ?_
    rw [hsign]
    rfl
  · refine Or.inr ?_
    rw [hsign, neg_mul]
    rfl

end Submodule

namespace Submodule

open Matrix exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

private lemma exists_plucker_pair_STV14 (V : Submodule K (ι → K)) :
    ∃ (k l : ℕ) (hlk : l + k = Fintype.card ι) (v : Fin k → (ι → K)) (w : Fin l → (ι → K))
      (c : K), c ≠ 0 ∧ LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        plucker k v s = c * plucker l w (Set.powersetCard.compl hlk s) ∨
          plucker k v s = -(c * plucker l w (Set.powersetCard.compl hlk s)) := by
  have hle : Module.finrank K V ≤ Fintype.card ι := by
    have h := V.finrank_le (R := K)
    rwa [Module.finrank_pi] at h
  obtain ⟨v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V (l := Fintype.card ι - Module.finrank K V) rfl (by omega)
  exact ⟨_, _, _, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩

section Relative

variable [Height.AdmissibleAbsValues K]

theorem mulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).mulHeight = V.mulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair_STV14 V
  rw [← hWw, ← hVv, mulHeight_span_range hv, mulHeight_span_range hw,
    Height.mulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    Height.mulHeight_smul_eq_mulHeight _ hc, Height.mulHeight_comp_equiv]

theorem logHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).logHeight = V.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_comap_piEquiv_dualAnnihilator]

end Relative

section Arakelov

variable [NumberField K]

theorem arakelovMulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).arakelovMulHeight =
      V.arakelovMulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair_STV14 V
  rw [← hWw, ← hVv, arakelovMulHeight_span_range hv, arakelovMulHeight_span_range hw,
    NumberField.arakelovMulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    NumberField.arakelovMulHeight_smul_eq _ hc, NumberField.arakelovMulHeight_comp_equiv]

theorem arakelovLogHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).arakelovLogHeight =
      V.arakelovLogHeight := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovLogHeight_eq_log_arakelovMulHeight,
    arakelovMulHeight_comap_piEquiv_dualAnnihilator]

end Arakelov

section Absolute

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem absMulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).absMulHeight =
      V.absMulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair_STV14 V
  rw [← hWw, ← hVv, absMulHeight_span_range hv, absMulHeight_span_range hw,
    NumberField.absMulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    NumberField.absMulHeight_smul_eq _ hc (Algebra.IsAlgebraic.isAlgebraic c),
    NumberField.absMulHeight_comp_equiv]

theorem absLogHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).absLogHeight =
      V.absLogHeight := by
  rw [absLogHeight_eq_log_absMulHeight, absLogHeight_eq_log_absMulHeight,
    absMulHeight_comap_piEquiv_dualAnnihilator]

end Absolute

end Submodule

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

theorem eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero
    {V W : Submodule K (ι → K)} (h : ∀ x, x ∈ W ↔ ∀ v ∈ V, v ⬝ᵥ x = 0) :
    W = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap :=
  SetLike.ext fun x ↦ (h x).trans mem_comap_piEquiv_dualAnnihilator.symm

end Submodule

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : Type*}

omit [LinearOrder ι] in

theorem ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator (A : Matrix m ι K) :
    LinearMap.ker A.mulVecLin =
      (Submodule.span K (Set.range A.row)).dualAnnihilator.comap
        (Module.piEquiv ι K K).toLinearMap := by
  refine Submodule.eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero fun x ↦ ?_
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ _root_.funext fun i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hker := Submodule.span_le_ker_piEquiv_STV14 (s := Set.range A.row) (x := x)
    (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact congrFun h i) hv
  simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct] using hker

section Relative

variable [Height.AdmissibleAbsValues K]

theorem mulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).mulHeight = (Submodule.span K (Set.range A.row)).mulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.mulHeight_comap_piEquiv_dualAnnihilator]

theorem logHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).logHeight = (Submodule.span K (Set.range A.row)).logHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.logHeight_comap_piEquiv_dualAnnihilator]

end Relative

section Arakelov

variable [NumberField K]

theorem arakelovMulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).arakelovMulHeight =
      (Submodule.span K (Set.range A.row)).arakelovMulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.arakelovMulHeight_comap_piEquiv_dualAnnihilator]

theorem arakelovLogHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).arakelovLogHeight =
      (Submodule.span K (Set.range A.row)).arakelovLogHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.arakelovLogHeight_comap_piEquiv_dualAnnihilator]

end Arakelov

section Absolute

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem absMulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).absMulHeight =
      (Submodule.span K (Set.range A.row)).absMulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.absMulHeight_comap_piEquiv_dualAnnihilator]

theorem absLogHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).absLogHeight =
      (Submodule.span K (Set.range A.row)).absLogHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.absLogHeight_comap_piEquiv_dualAnnihilator]

end Absolute

end Matrix

section Examples

open Matrix Submodule

private lemma mulHeight_one_three_STV14 : Height.mulHeight ![(1 : ℚ), 3] = 3 := by
  have hx : (![(1 : ℚ), 3]) = ((↑) : ℤ → ℚ) ∘ ![(1 : ℤ), 3] := by
    funext i
    fin_cases i <;> simp
  have hs : (⨆ i, |(![(1 : ℤ), 3]) i|) = 3 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_)
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by norm_num))
    fin_cases i <;> norm_num
  rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
  norm_num

private lemma mulHeight_zero_one_STV14 : Height.mulHeight ![(0 : ℚ), 1] = 1 := by
  have hx : (![(0 : ℚ), 1]) = ((↑) : ℤ → ℚ) ∘ ![(0 : ℤ), 1] := by
    funext i
    fin_cases i <;> simp
  have hs : (⨆ i, |(![(0 : ℤ), 1]) i|) = 1 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_)
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by norm_num))
    fin_cases i <;> norm_num
  rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
  norm_num

example :
    (LinearMap.ker (Matrix.of ![![(1 : ℚ), 3]] : Matrix (Fin 1) (Fin 2) ℚ).mulVecLin).mulHeight
      = 3 := by
  rw [Matrix.mulHeight_ker_mulVecLin]
  have hrange : Set.range (Matrix.of ![![(1 : ℚ), 3]] : Matrix (Fin 1) (Fin 2) ℚ).row
      = {![(1 : ℚ), 3]} := Set.range_unique
  have hne : ![(1 : ℚ), 3] ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rw [hrange, Submodule.mulHeight_span_singleton hne, mulHeight_one_three_STV14]

example : (span ℚ {![(1 : ℚ), 3]}) ⊔ (span ℚ {![(0 : ℚ), 1]}) = ⊤ ∧
    (span ℚ {![(0 : ℚ), 1]}).mulHeight ≠ (span ℚ {![(1 : ℚ), 3]}).mulHeight := by
  constructor
  · refine Submodule.eq_top_iff'.2 fun x ↦ ?_
    have hx : x = x 0 • ![(1 : ℚ), 3] + (x 1 - 3 * x 0) • ![(0 : ℚ), 1] := by
      funext i
      fin_cases i
      · simp
      · simp
        ring
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  · have h0 : ![(0 : ℚ), 1] ≠ 0 := fun h ↦ by simpa using congrFun h 1
    have h1 : ![(1 : ℚ), 3] ≠ 0 := fun h ↦ by simpa using congrFun h 0
    rw [Submodule.mulHeight_span_singleton h0, Submodule.mulHeight_span_singleton h1,
      mulHeight_zero_one_STV14, mulHeight_one_three_STV14]
    norm_num

example :
    (LinearMap.ker
        (Matrix.of ![![(1 : ℚ), 1, 1]] : Matrix (Fin 1) (Fin 3) ℚ).mulVecLin).arakelovMulHeight
      = Real.sqrt 3 := by
  have hrange : Set.range (Matrix.of ![![(1 : ℚ), 1, 1]] : Matrix (Fin 1) (Fin 3) ℚ).row
      = {![(1 : ℚ), 1, 1]} := Set.range_unique
  have hne : ![(1 : ℚ), 1, 1] ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rw [Matrix.arakelovMulHeight_ker_mulVecLin, hrange,
    Submodule.arakelovMulHeight_span_singleton hne,
    show ![(1 : ℚ), 1, 1] = 1 from by funext i; fin_cases i <;> rfl,
    NumberField.arakelovMulHeight_one, Fintype.card_fin, NumberField.totalWeight_eq_finrank,
    Module.finrank_self, Nat.cast_one, Real.sqrt_eq_rpow]
  norm_num

example : ![(1 : ℂ), Complex.I] ∈
    (Submodule.span ℂ {![(1 : ℂ), Complex.I]}).dualAnnihilator.comap
      (Module.piEquiv (Fin 2) ℂ ℂ).toLinearMap := by
  rw [Submodule.mem_comap_piEquiv_dualAnnihilator]
  intro v hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one]
  rw [mul_assoc, Complex.I_mul_I]
  ring

example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] (V : Submodule K (ι → K)) {m : Type*} (A : Matrix m ι K) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).mulHeight = V.mulHeight ∧
      (LinearMap.ker A.mulVecLin).mulHeight = (span K (Set.range A.row)).mulHeight :=
  ⟨Submodule.mulHeight_comap_piEquiv_dualAnnihilator V, Matrix.mulHeight_ker_mulVecLin A⟩

end Examples

end

end SubspaceVendoredSource14

/- Upstream proof source: ArithmeticHeights.Extraction; private names suffixed STV15. -/
section SubspaceVendoredSource15
 

public section

open Module Submodule

section Selection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_linearIndependent_comp_of_lt_finrank_span
    {n : ℕ} (u : Fin n → V) {k : ℕ} (m : Fin k → ℕ)
    (hm : ∀ j : Fin k, j.val < finrank K (span K (u '' {i : Fin n | i.val ≤ m j}))) :
    ∃ s : Fin k → Fin n, LinearIndependent K (u ∘ s) ∧ ∀ j : Fin k, (s j).val ≤ m j := by
  induction k with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨s', hs'ind, hs'le⟩ := ih (m ∘ Fin.castSucc) fun j ↦ hm j.castSucc

    have hex : ∃ i : Fin n, i.val ≤ m (Fin.last k) ∧ u i ∉ span K (Set.range (u ∘ s')) := by
      by_contra hcon
      push Not at hcon
      have hsub : span K (u '' {i : Fin n | i.val ≤ m (Fin.last k)}) ≤
          span K (Set.range (u ∘ s')) := by
        rw [span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hcon i hi
      have hfin : Module.Finite K (span K (Set.range (u ∘ s'))) :=
        FiniteDimensional.span_of_finite K (Set.finite_range _)
      have h1 : finrank K (span K (u '' {i : Fin n | i.val ≤ m (Fin.last k)})) ≤
          finrank K (span K (Set.range (u ∘ s'))) :=
        Submodule.finrank_mono hsub
      have h2 : finrank K (span K (Set.range (u ∘ s'))) ≤ k := by
        classical
        calc finrank K (span K (Set.range (u ∘ s')))
            ≤ (Set.range (u ∘ s')).toFinset.card := finrank_span_le_card _
          _ ≤ Fintype.card (Fin k) := by
              rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
          _ = k := by simp
      have h3 := hm (Fin.last k)
      rw [Fin.val_last] at h3
      omega
    obtain ⟨i, hile, hinot⟩ := hex
    refine ⟨Fin.snoc s' i, ?_, ?_⟩
    · have hcomp : u ∘ Fin.snoc s' i = Fin.snoc (u ∘ s') (u i) := Fin.comp_snoc u s' i
      rw [hcomp]
      exact linearIndependent_finSnoc.mpr ⟨hs'ind, hinot⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hile
      | cast j' => simpa using hs'le j'

end Selection

section RestrictScalars

variable {F K E V W : Type*}
variable [Field F] [Field K] [Field E]
variable [Algebra F K] [Algebra F E] [FiniteDimensional F K]
variable [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
variable [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

theorem LinearIndependent.fintype_card_le_finrank_mul_finrank_span
    (f : V →ₗ[F] W) {ι : Type*} [Fintype ι] {u : ι → V}
    (h : LinearIndependent E (f ∘ u)) :
    Fintype.card ι ≤ finrank F K * finrank K (span K (Set.range u)) := by
  classical
  set S : Submodule K V := span K (Set.range u) with hS
  have : Module.Finite K S := FiniteDimensional.span_of_finite K (Set.finite_range u)
  have : Module.Finite F S := Module.Finite.trans K S

  let g : S →ₗ[F] W := f.comp ((S.subtype).restrictScalars F)
  let b := Module.finBasis F S

  have hg : ∀ s : S, g s ∈ span E (Set.range (g ∘ b)) := by
    intro s
    have hsum : g s = ∑ j, b.repr s j • g (b j) := by
      conv_lhs => rw [← b.sum_repr s, map_sum]
      simp only [map_smul]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← algebraMap_smul E (b.repr s j) (g (b j))]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmem : ∀ i, (f ∘ u) i ∈ span E (Set.range (g ∘ b)) := by
    intro i
    have hui : u i ∈ S := subset_span (Set.mem_range_self i)
    simpa [g] using hg ⟨u i, hui⟩
  have h1 : Fintype.card ι = finrank E (span E (Set.range (f ∘ u))) :=
    (finrank_span_eq_card h).symm
  have h2 : span E (Set.range (f ∘ u)) ≤ span E (Set.range (g ∘ b)) := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have : Module.Finite E (span E (Set.range (g ∘ b))) :=
    FiniteDimensional.span_of_finite E (Set.finite_range _)
  have h3 : finrank E (span E (Set.range (f ∘ u))) ≤ finrank E (span E (Set.range (g ∘ b))) :=
    Submodule.finrank_mono h2
  have h4 : finrank E (span E (Set.range (g ∘ b))) ≤ finrank F S := by
    calc finrank E (span E (Set.range (g ∘ b)))
        ≤ (Set.range (g ∘ b)).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin (finrank F S)) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
      _ = finrank F S := by simp
  have h5 : finrank F K * finrank K S = finrank F S := Module.finrank_mul_finrank F K S
  omega

theorem LinearIndependent.exists_linearIndependent_comp_finrank_mul
    (f : V →ₗ[F] W) {k : ℕ} {u : Fin (finrank F K * k) → V}
    (h : LinearIndependent E (f ∘ u)) :
    ∃ s : Fin k → Fin (finrank F K * k), LinearIndependent K (u ∘ s) ∧
      ∀ j : Fin k, (s j).val ≤ finrank F K * j.val := by
  have hd1 : 1 ≤ finrank F K := Module.finrank_pos
  refine exists_linearIndependent_comp_of_lt_finrank_span u (fun j ↦ finrank F K * j.val) ?_
  intro j
  have hjk : j.val + 1 ≤ k := j.isLt
  have hjn : finrank F K * j.val + 1 ≤ finrank F K * k := by
    calc finrank F K * j.val + 1 ≤ finrank F K * j.val + finrank F K := by omega
      _ = finrank F K * (j.val + 1) := by rw [Nat.mul_succ]
      _ ≤ finrank F K * k := Nat.mul_le_mul_left _ hjk

  let e : Fin (finrank F K * j.val + 1) → Fin (finrank F K * k) :=
    fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hjn⟩
  have he : Function.Injective e := fun a b hab ↦ by simpa [e, Fin.ext_iff] using hab
  have hcount := LinearIndependent.fintype_card_le_finrank_mul_finrank_span (K := K) f
    (h.comp e he)
  have hrange : (Set.range fun i ↦ u (e i)) =
      u '' {i : Fin (finrank F K * k) | i.val ≤ finrank F K * j.val} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, Nat.lt_succ_iff.mp i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, ?_⟩
      have hei : e ⟨i.val, Nat.lt_succ_of_le hi⟩ = i := Fin.ext rfl
      simpa using congrArg u hei
  rw [hrange, Fintype.card_fin] at hcount
  by_contra hcon
  push Not at hcon
  have hmul : finrank F K * finrank K (span K
      (u '' {i : Fin (finrank F K * k) | i.val ≤ finrank F K * j.val})) ≤
      finrank F K * j.val :=
    Nat.mul_le_mul_left _ hcon
  omega

end RestrictScalars

end

end SubspaceVendoredSource15

/- Upstream proof source: ArithmeticHeights.AdaptedBasis; private names suffixed STV16. -/
section SubspaceVendoredSource16
 

public section

open Module Set Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ZLattice

omit [NormedSpace ℝ E] in

theorem discreteTopology_of_le {L N : Submodule ℤ E} [DiscreteTopology L] (h : N ≤ L) :
    DiscreteTopology N := by
  refine DiscreteTopology.of_continuous_injective (f := fun x : N ↦ (⟨(x : E), h x.2⟩ : L))
    (continuous_subtype_val.subtype_mk _) fun x y hxy ↦ ?_
  have hxy' : (x : E) = (y : E) := congrArg (fun z : L ↦ (z : E)) hxy
  exact Subtype.ext hxy'

theorem finrank_int_eq_finrank_real [FiniteDimensional ℝ E] {L N : Submodule ℤ E}
    [DiscreteTopology L] (h : N ≤ L) : finrank ℤ N = finrank ℝ (span ℝ (N : Set E)) := by
  have hdisc : DiscreteTopology (span ℤ (N : Set E)) := by
    rw [Submodule.span_eq]
    exact discreteTopology_of_le h
  have h2 := Real.finrank_eq_int_finrank_of_discrete hdisc
  rw [Set.finrank, Set.finrank, Submodule.span_eq] at h2
  exact h2.symm

@[expose] def flagPart {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (j : ℕ) : Submodule ℤ E :=
  L ⊓ (span ℝ (v '' {i : Fin n | (i : ℕ) < j})).restrictScalars ℤ

theorem mem_flagPart {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (j : ℕ) {x : E} :
    x ∈ flagPart L v j ↔ x ∈ L ∧ x ∈ span ℝ (v '' {i : Fin n | (i : ℕ) < j}) :=
  Iff.rfl

theorem flagPart_le {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (j : ℕ) : flagPart L v j ≤ L :=
  inf_le_left

theorem flagPart_zero {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) : flagPart L v 0 = ⊥ := by
  have hempty : {i : Fin n | (i : ℕ) < 0} = (∅ : Set (Fin n)) := by ext i; simp
  rw [flagPart, hempty]
  simp

theorem flagPart_mono {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) {j k : ℕ} (hjk : j ≤ k) :
    flagPart L v j ≤ flagPart L v k := by
  rintro x ⟨hxL, hxW⟩
  exact ⟨hxL, span_mono (Set.image_mono fun i hi ↦ lt_of_lt_of_le hi hjk) hxW⟩

theorem mem_flagPart_of_lt {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (hvL : ∀ i, v i ∈ L)
    {i : Fin n} {j : ℕ} (hij : (i : ℕ) < j) : v i ∈ flagPart L v j :=
  ⟨hvL i, subset_span ⟨i, hij, rfl⟩⟩

theorem span_flagPart {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (hvL : ∀ i, v i ∈ L) (j : ℕ) :
    span ℝ ((flagPart L v j : Submodule ℤ E) : Set E) = span ℝ (v '' {i : Fin n | (i : ℕ) < j}) :=
  le_antisymm (span_le.2 fun _ hx ↦ hx.2) (span_le.2 (by
    rintro _ ⟨i, hi, rfl⟩
    exact subset_span (mem_flagPart_of_lt L v hvL hi)))

theorem flagPart_saturated {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) {c : ℤ} (hc : c ≠ 0)
    {j : ℕ} {z : E} (hz : z ∈ L) (hcz : c • z ∈ flagPart L v j) : z ∈ flagPart L v j := by
  rw [mem_flagPart]
  refine ⟨hz, ?_⟩
  have h1 : (c : ℝ) • z ∈ span ℝ (v '' {i : Fin n | (i : ℕ) < j}) := by
    rw [Int.cast_smul_eq_zsmul]
    exact ((mem_flagPart L v j).1 hcz).2
  have hz' : z = ((c : ℝ))⁻¹ • ((c : ℝ) • z) := by
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc), one_smul]
  rw [hz']
  exact Submodule.smul_mem _ _ h1

theorem finrank_flagPart [FiniteDimensional ℝ E] {n : ℕ} (L : Submodule ℤ E) [DiscreteTopology L]
    (v : Fin n → E) (hv : LinearIndependent ℝ v) (hvL : ∀ i, v i ∈ L) {j : ℕ} (hj : j ≤ n) :
    finrank ℤ (flagPart L v j) = j := by
  have hset : v '' {i : Fin n | (i : ℕ) < j} = Set.range (v ∘ Fin.castLE hj) := by
    rw [Set.range_comp, Fin.range_castLE]
  rw [finrank_int_eq_finrank_real (flagPart_le L v j), span_flagPart L v hvL j, hset,
    finrank_span_eq_card (hv.comp _ (Fin.castLE_injective hj)), Fintype.card_fin]

theorem flagPart_eq_self [FiniteDimensional ℝ E] {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E)
    (hn : n = finrank ℝ E) (hv : LinearIndependent ℝ v) : flagPart L v n = L := by
  have huniv : {i : Fin n | (i : ℕ) < n} = (Set.univ : Set (Fin n)) := by ext i; simp
  have hWn : span ℝ (v '' {i : Fin n | (i : ℕ) < n}) = ⊤ := by
    rw [huniv, Set.image_univ]
    exact hv.span_eq_top_of_card_eq_finrank' (by simp [hn])
  rw [flagPart, hWn, Submodule.restrictScalars_top, inf_top_eq]

omit [NormedSpace ℝ E] in

theorem exists_extending {N N' : Submodule ℤ E} (hle : N ≤ N') [Module.Finite ℤ N']
    (hsat : ∀ c : ℤ, c ≠ 0 → ∀ z ∈ N', c • z ∈ N → z ∈ N)
    (hrank : finrank ℤ N' = finrank ℤ N + 1) :
    ∃ y ∈ N', (∀ c : ℤ, ∀ x ∈ N, c • y + x = 0 → c = 0) ∧
      ∀ z ∈ N', ∃ c : ℤ, z + c • y ∈ N := by
  classical
  set P : Submodule ℤ N' := Submodule.comap N'.subtype N with hP
  have hPrank : finrank ℤ P = finrank ℤ N := by
    rw [hP, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
  have hQrank : finrank ℤ (N' ⧸ P) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank (R := ℤ) P
    omega
  have htf : Module.IsTorsionFree ℤ (N' ⧸ P) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun c q hq ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl rfl
    refine Or.inr ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective P q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hP,
      Submodule.mem_comap] at hq
    rw [Submodule.Quotient.mk_eq_zero, hP, Submodule.mem_comap]
    exact hsat c hc z z.2 (by simpa using hq)
  have hfree : Module.Free ℤ (N' ⧸ P) := Module.free_iff_isTorsionFree.2 htf
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (N' ⧸ P)) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hQrank]
  set e : Basis (Fin 1) ℤ (N' ⧸ P) :=
    (Module.Free.chooseBasis ℤ (N' ⧸ P)).reindex (Fintype.equivFinOfCardEq hcard) with he
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective P (e 0)
  have hyN : (y : E) ∉ N := by
    intro hmem
    have : Submodule.Quotient.mk y = (0 : N' ⧸ P) :=
      (Submodule.Quotient.mk_eq_zero P).2 (by rw [hP, Submodule.mem_comap]; exact hmem)
    rw [hy] at this
    exact e.ne_zero 0 this
  have hli : ∀ c : ℤ, ∀ x ∈ N, c • (y : E) + x = 0 → c = 0 := by
    intro c x hx hcx
    by_contra hc
    refine hyN (hsat c hc _ y.2 ?_)
    rw [eq_neg_of_add_eq_zero_left hcx]
    exact neg_mem hx
  have hsp : ∀ z ∈ N', ∃ c : ℤ, z + c • (y : E) ∈ N := by
    intro z hz
    refine ⟨-(e.repr (Submodule.Quotient.mk (⟨z, hz⟩ : N')) 0), ?_⟩
    have hz' : Submodule.Quotient.mk (⟨z, hz⟩ : N')
        = e.repr (Submodule.Quotient.mk (⟨z, hz⟩ : N')) 0 • e 0 := by
      conv_lhs => rw [← e.sum_repr (Submodule.Quotient.mk (⟨z, hz⟩ : N'))]
      simp
    have hzero : Submodule.Quotient.mk
        ((⟨z, hz⟩ : N') + (-(e.repr (Submodule.Quotient.mk (⟨z, hz⟩ : N')) 0)) • y)
          = (0 : N' ⧸ P) := by
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, hy, neg_smul, ← hz']
      simp
    simpa [hP] using (Submodule.Quotient.mk_eq_zero P).1 hzero
  exact ⟨(y : E), y.2, hli, hsp⟩

omit [NormedSpace ℝ E] in

theorem extending_congr {N N' : Submodule ℤ E} {y y' : E} (hyy' : y' - y ∈ N)
    (hli : ∀ c : ℤ, ∀ x ∈ N, c • y + x = 0 → c = 0)
    (hsp : ∀ z ∈ N', ∃ c : ℤ, z + c • y ∈ N) :
    (∀ c : ℤ, ∀ x ∈ N, c • y' + x = 0 → c = 0) ∧ ∀ z ∈ N', ∃ c : ℤ, z + c • y' ∈ N := by
  constructor
  · intro c x hx hcx
    refine hli c (c • (y' - y) + x) (N.add_mem (N.smul_mem c hyy') hx) ?_
    rw [← hcx, smul_sub]
    abel
  · intro z hz
    obtain ⟨c, hc⟩ := hsp z hz
    refine ⟨c, ?_⟩
    have heq : z + c • y' = z + c • y + c • (y' - y) := by
      rw [smul_sub]
      abel
    rw [heq]
    exact N.add_mem hc (N.smul_mem c hyy')

theorem exists_basis_adapted [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {n : ℕ} (hn : n = finrank ℝ E) {v : Fin n → E} (hvL : ∀ i, v i ∈ L)
    (hv : LinearIndependent ℝ v) :
    ∃ b : Basis (Fin n) ℤ L,
      (∀ j : ℕ, span ℤ ((fun i ↦ ((b i : L) : E)) '' {i : Fin n | (i : ℕ) < j}) =
          L ⊓ (span ℝ (v '' {i : Fin n | (i : ℕ) < j})).restrictScalars ℤ) ∧
      ∀ j : ℕ, span ℝ ((fun i ↦ ((b i : L) : E)) '' {i : Fin n | (i : ℕ) < j}) =
          span ℝ (v '' {i : Fin n | (i : ℕ) < j}) := by
  classical
  have key : ∀ j, j ≤ n → ∃ b : Basis (Fin j) ℤ (flagPart L v j), ∀ k, k ≤ j →
      span ℤ ((fun i ↦ ((b i : flagPart L v j) : E)) '' {i : Fin j | (i : ℕ) < k})
        = flagPart L v k := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : flagPart L v 0 = ⊥ := flagPart_zero L v
      have : Subsingleton (flagPart L v 0) := by rw [h0]; infer_instance
      refine ⟨Basis.empty _, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      rw [show {i : Fin 0 | (i : ℕ) < 0} = (∅ : Set (Fin 0)) from Set.eq_empty_of_isEmpty _,
        Set.image_empty, Submodule.span_empty, h0]
    | succ j ih =>
      intro hj
      obtain ⟨b, hb⟩ := ih (Nat.le_of_succ_le hj)
      have hdisc : DiscreteTopology (flagPart L v (j + 1)) :=
        discreteTopology_of_le (flagPart_le L v (j + 1))
      have hmono : flagPart L v j ≤ flagPart L v (j + 1) := flagPart_mono L v (Nat.le_succ j)
      obtain ⟨y, hyN, hli, hsp⟩ := exists_extending hmono
        (fun c hc z hz hcz ↦ flagPart_saturated L v hc (flagPart_le L v (j + 1) hz) hcz)
        (by rw [finrank_flagPart L v hv hvL hj,
              finrank_flagPart L v hv hvL (Nat.le_of_succ_le hj)])
      refine ⟨Basis.mkFinSnocOfLE b hmono y hyN hli hsp, fun k hk ↦ ?_⟩
      have hcs : ∀ i : Fin j,
          ((Basis.mkFinSnocOfLE b hmono y hyN hli hsp (Fin.castSucc i) :
              flagPart L v (j + 1)) : E) = ((b i : flagPart L v j) : E) := by
        intro i
        simp
      rcases eq_or_lt_of_le hk with rfl | hk'
      · have huniv : {i : Fin (j + 1) | (i : ℕ) < j + 1} = (Set.univ : Set (Fin (j + 1))) := by
          ext i; simpa using i.isLt
        rw [huniv, Set.image_univ,
          show (fun i ↦ ((Basis.mkFinSnocOfLE b hmono y hyN hli hsp i :
              flagPart L v (j + 1)) : E))
            = (flagPart L v (j + 1)).subtype ∘ Basis.mkFinSnocOfLE b hmono y hyN hli hsp from rfl,
          Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_subtype_top]
      · have hkj : k ≤ j := Nat.lt_succ_iff.1 hk'
        have hset : {i : Fin (j + 1) | (i : ℕ) < k}
            = Fin.castSucc '' {i : Fin j | (i : ℕ) < k} := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_image]
          constructor
          · intro hi
            exact ⟨⟨i, lt_of_lt_of_le hi hkj⟩, hi, by ext; rfl⟩
          · rintro ⟨i', hi', rfl⟩
            simpa using hi'
        rw [hset, ← Set.image_comp,
          show ((fun i ↦ ((Basis.mkFinSnocOfLE b hmono y hyN hli hsp i :
              flagPart L v (j + 1)) : E)) ∘ Fin.castSucc)
            = fun i ↦ ((b i : flagPart L v j) : E) from _root_.funext hcs]
        exact hb k hkj
  obtain ⟨b, hb⟩ := key n le_rfl
  have hmin : ∀ j : ℕ, {i : Fin n | (i : ℕ) < j} = {i : Fin n | (i : ℕ) < min j n} := by
    intro j
    ext i
    simp only [Set.mem_ofPred_eq, lt_min_iff, and_iff_left i.isLt]
  have hLn : flagPart L v n = L := flagPart_eq_self L v hn hv
  have hcoe : (fun i ↦ (((b.map (LinearEquiv.ofEq _ _ hLn)) i : L) : E))
      = fun i ↦ ((b i : flagPart L v n) : E) := by
    funext i
    simp
  refine ⟨b.map (LinearEquiv.ofEq _ _ hLn), fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hcoe, hmin j]
    exact hb _ (min_le_right j n)
  · rw [hcoe, hmin j, ← Submodule.span_span_of_tower (R := ℤ) (S := ℝ),
      hb _ (min_le_right j n)]
    exact span_flagPart L v hvL _

theorem exists_basis_mem_span_int_of_mem_span_real [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] {n : ℕ} (hn : n = finrank ℝ E) {v : Fin n → E} (hvL : ∀ i, v i ∈ L)
    (hv : LinearIndependent ℝ v) :
    ∃ b : Basis (Fin n) ℤ L, ∀ (j : ℕ) (x : E), x ∈ L →
      x ∈ span ℝ (v '' {i : Fin n | (i : ℕ) < j}) →
        x ∈ span ℤ ((fun i ↦ ((b i : L) : E)) '' {i : Fin n | (i : ℕ) < j}) := by
  obtain ⟨b, hb, -⟩ := exists_basis_adapted L hn hvL hv
  exact ⟨b, fun j x hxL hxs ↦ (hb j).ge (Submodule.mem_inf.2
    ⟨hxL, (Submodule.restrictScalars_mem ℤ _ x).2 hxs⟩)⟩

end ZLattice

end

end SubspaceVendoredSource16
