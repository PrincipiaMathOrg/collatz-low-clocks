import Mathlib

/-! # The backward Syracuse operator on `ℤ_3` and supermultiplicativity of its unit floor

notes/swarm/effective-mazur.md L6.2. On functions `f : ℤ_[3] → ℝ`,
  `L f y = 3 · Σ_{b ≥ 1, 3 ∣ 2^b y - 1} 2^{-b} · f ((2^b y - 1)/3)`.
Let `𝟙ᵤ` be the indicator of the units (`3 ∤ y`) and `n_m = inf_{units} L^m 𝟙ᵤ`.

* `L_mono`, `L_smul`, `L_bound`: `L` is monotone, positively homogeneous, and maps `[0, C]`-valued
  functions to `[0, 3C]`-valued ones;
* `floor_supermul`: **`n_{a+b} ≥ n_a · n_b`**;
* `floor_pow`: hence `n_{qm} ≥ n_m^q`, the step behind Theorem F (`g_K ≥ n_m^{⌊K/m⌋}·…`);
* `g_ge`: `L^K 1 ≥ L^K 𝟙ᵤ`.
The numerical certificate `n_8 ≥ 816954448553/2^44` is not included. -/

namespace CollatzConjecture.SyracOperator

open scoped Classical

/-- The `b`-th branch (branch exponent `b+1`). -/
noncomputable def term (f : ℤ_[3] → ℝ) (y : ℤ_[3]) (b : ℕ) : ℝ :=
  if h : (3 : ℤ_[3]) ∣ 2 ^ (b + 1) * y - 1 then (1 / 2 : ℝ) ^ (b + 1) * f h.choose else 0

/-- The backward operator. -/
noncomputable def L (f : ℤ_[3] → ℝ) (y : ℤ_[3]) : ℝ := 3 * ∑' b, term f y b

/-- Units of `ℤ_3`. -/
def IsU (y : ℤ_[3]) : Prop := ¬ (3 : ℤ_[3]) ∣ y

/-- The indicator of the units. -/
noncomputable def oneU (y : ℤ_[3]) : ℝ := if IsU y then 1 else 0

/-- `n_m`: the infimum over units of `L^m 𝟙ᵤ`. -/
noncomputable def floorN (m : ℕ) : ℝ := ⨅ y : {y : ℤ_[3] // IsU y}, (L^[m] oneU) y.1

/-- Functions with values in `[0, C]`. -/
def Box (C : ℝ) (f : ℤ_[3] → ℝ) : Prop := ∀ y, 0 ≤ f y ∧ f y ≤ C

theorem term_nonneg {f : ℤ_[3] → ℝ} {C : ℝ} (hf : Box C f) (y : ℤ_[3]) (b : ℕ) :
    0 ≤ term f y b := by
  unfold term; split_ifs
  · exact mul_nonneg (by positivity) (hf _).1
  · exact le_rfl

theorem term_le {f : ℤ_[3] → ℝ} {C : ℝ} (hf : Box C f) (y : ℤ_[3]) (b : ℕ) :
    term f y b ≤ C * (1 / 2 : ℝ) ^ (b + 1) := by
  have hC : 0 ≤ C := (hf y).1.trans (hf y).2
  unfold term; split_ifs
  · rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hf _).2 (by positivity)
  · positivity

theorem summable_term {f : ℤ_[3] → ℝ} {C : ℝ} (hf : Box C f) (y : ℤ_[3]) :
    Summable (term f y) := by
  refine Summable.of_nonneg_of_le (term_nonneg hf y) (term_le hf y) ?_
  exact (summable_geometric_two.comp_injective (add_left_injective 1)).mul_left C

theorem L_bound {f : ℤ_[3] → ℝ} {C : ℝ} (hf : Box C f) : Box (3 * C) (L f) := by
  intro y
  have hC : 0 ≤ C := (hf y).1.trans (hf y).2
  have hs := summable_term hf y
  have hg : Summable fun b : ℕ => C * (1 / 2 : ℝ) ^ (b + 1) :=
    (summable_geometric_two.comp_injective (add_left_injective 1)).mul_left C
  refine ⟨mul_nonneg (by norm_num) (tsum_nonneg (term_nonneg hf y)), ?_⟩
  unfold L
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∑' b, term f y b ≤ ∑' b : ℕ, C * (1 / 2 : ℝ) ^ (b + 1) :=
        hs.tsum_le_tsum (term_le hf y) hg
    _ = C * ((1 / 2) * ∑' b : ℕ, (1 / 2 : ℝ) ^ b) := by
        rw [tsum_mul_left]; congr 1
        simp_rw [pow_succ']; rw [tsum_mul_left]
    _ = C := by rw [tsum_geometric_two]; ring

theorem L_mono {f g : ℤ_[3] → ℝ} {C : ℝ} (hf : Box C f) (hg : Box C g) (hfg : ∀ y, f y ≤ g y) :
    ∀ y, L f y ≤ L g y := by
  intro y
  unfold L
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (summable_term hf y).tsum_le_tsum (fun b => ?_) (summable_term hg y)
  unfold term; split_ifs
  · exact mul_le_mul_of_nonneg_left (hfg _) (by positivity)
  · exact le_rfl

theorem L_smul (c : ℝ) (f : ℤ_[3] → ℝ) : L (fun y => c * f y) = fun y => c * L f y := by
  funext y
  unfold L term
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; funext b
  split_ifs <;> ring

theorem iter_bound {f : ℤ_[3] → ℝ} {C : ℝ} (hf : Box C f) (m : ℕ) :
    Box (3 ^ m * C) (L^[m] f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := L_bound ih
    rwa [← mul_assoc, ← pow_succ'] at this

theorem iter_mono {f g : ℤ_[3] → ℝ} {C : ℝ} (hf : Box C f) (hg : Box C g)
    (hfg : ∀ y, f y ≤ g y) (m : ℕ) : ∀ y, (L^[m] f) y ≤ (L^[m] g) y := by
  induction m with
  | zero => exact hfg
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact L_mono (iter_bound hf m) (iter_bound hg m) ih

theorem iter_smul (c : ℝ) (f : ℤ_[3] → ℝ) (m : ℕ) :
    L^[m] (fun y => c * f y) = fun y => c * (L^[m] f) y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, L_smul, Function.iterate_succ_apply']

theorem oneU_box : Box 1 oneU := fun y => by unfold oneU; split_ifs <;> norm_num

theorem isU_one : IsU 1 := by
  intro h
  exact (PadicInt.irreducible_p (p := 3)).not_isUnit (isUnit_of_dvd_one (by exact_mod_cast h))

instance : Nonempty {y : ℤ_[3] // IsU y} := ⟨⟨1, isU_one⟩⟩

theorem bdd (m : ℕ) : BddBelow (Set.range fun y : {y : ℤ_[3] // IsU y} => (L^[m] oneU) y.1) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact (iter_bound oneU_box m y.1).1⟩

theorem floorN_nonneg (m : ℕ) : 0 ≤ floorN m :=
  le_ciInf fun y => (iter_bound oneU_box m y.1).1

theorem floorN_le (m : ℕ) {y : ℤ_[3]} (hy : IsU y) : floorN m ≤ (L^[m] oneU) y :=
  ciInf_le (bdd m) ⟨y, hy⟩

/-- `L^b 𝟙ᵤ ≥ n_b · 𝟙ᵤ` everywhere. -/
theorem iter_ge_floor (m : ℕ) (y : ℤ_[3]) : floorN m * oneU y ≤ (L^[m] oneU) y := by
  unfold oneU; split_ifs with hy
  · rw [mul_one]; exact floorN_le m hy
  · rw [mul_zero]; exact (iter_bound oneU_box m y).1

/-- **Supermultiplicativity.** `n_{a+b} ≥ n_a · n_b`. -/
theorem floor_supermul (a b : ℕ) : floorN a * floorN b ≤ floorN (a + b) := by
  apply le_ciInf
  intro y
  rw [Function.iterate_add_apply]
  have hb0 := floorN_nonneg b
  have h1 : Box (floorN b) (fun y => floorN b * oneU y) := fun z => by
    show 0 ≤ floorN b * oneU z ∧ floorN b * oneU z ≤ floorN b
    unfold oneU; split_ifs <;> simp [hb0]
  have hbox : Box (max (floorN b) (3 ^ b)) (L^[b] oneU) := fun z =>
    ⟨(iter_bound oneU_box b z).1, by
      have := (iter_bound oneU_box b z).2; rw [mul_one] at this
      exact this.trans (le_max_right _ _)⟩
  have h1' : Box (max (floorN b) (3 ^ b)) (fun y => floorN b * oneU y) := fun z =>
    ⟨(h1 z).1, (h1 z).2.trans (le_max_left _ _)⟩
  have hm := iter_mono h1' hbox (iter_ge_floor b) a y.1
  rw [iter_smul] at hm
  calc floorN a * floorN b = floorN b * floorN a := mul_comm _ _
    _ ≤ floorN b * (L^[a] oneU) y.1 := mul_le_mul_of_nonneg_left (floorN_le a y.2) hb0
    _ ≤ _ := hm

/-- `n_{q m} ≥ n_m ^ q`. -/
theorem floor_pow (m q : ℕ) : floorN m ^ q ≤ floorN (m * q) := by
  induction q with
  | zero =>
    simp only [pow_zero, mul_zero]
    apply le_ciInf; intro y; simp [oneU, y.2]
  | succ q ih =>
    calc floorN m ^ (q + 1) = floorN m ^ q * floorN m := pow_succ _ _
      _ ≤ floorN (m * q) * floorN m :=
          mul_le_mul_of_nonneg_right ih (floorN_nonneg m)
      _ ≤ floorN (m * q + m) := floor_supermul _ _
      _ = floorN (m * (q + 1)) := by ring_nf

/-- `g_K = L^K 1 ≥ L^K 𝟙ᵤ`. -/
theorem g_ge (K : ℕ) (y : ℤ_[3]) : (L^[K] oneU) y ≤ (L^[K] fun _ => (1 : ℝ)) y :=
  iter_mono oneU_box (fun _ => ⟨by norm_num, le_rfl⟩)
    (fun z => by unfold oneU; split_ifs <;> norm_num) K y

#print axioms floor_supermul
#print axioms floor_pow
#print axioms g_ge

end CollatzConjecture.SyracOperator
