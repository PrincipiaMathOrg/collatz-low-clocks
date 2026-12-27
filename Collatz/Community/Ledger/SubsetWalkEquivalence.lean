import Mathlib

namespace SubsetWalkEquivalence

open Finset

/-- `c_x = #{s ∈ S : s ≤ x}`. -/
def cnt (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter (· ≤ x)).card

lemma cnt_succ_of_min {S : Finset ℕ} {x y : ℕ} (hy : y ∈ S) (hxy : x < y)
    (hmin : ∀ z ∈ S, x < z → y ≤ z) : cnt S y = cnt S x + 1 := by
  unfold cnt
  have h : S.filter (· ≤ y) = insert y (S.filter (· ≤ x)) := by
    ext z
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hz, hzy⟩
      by_cases hzx : z ≤ x
      · exact Or.inr ⟨hz, hzx⟩
      · left
        have := hmin z hz (by omega)
        omega
    · rintro (rfl | ⟨hz, hzx⟩)
      · exact ⟨hy, le_rfl⟩
      · exact ⟨hz, by omega⟩
  rw [h, card_insert_of_notMem]
  simp only [mem_filter, not_and]
  intro _
  omega

lemma cnt_pred_of_mem {S : Finset ℕ} {y : ℕ} (hy : y ∈ S) (h1 : 1 ≤ y) :
    cnt S y = cnt S (y - 1) + 1 :=
  cnt_succ_of_min hy (by omega) (fun z _ hz => by omega)

lemma cnt_of_forall_le {S : Finset ℕ} {x : ℕ} (h : ∀ z ∈ S, z ≤ x) : cnt S x = S.card := by
  unfold cnt
  rw [filter_true_of_mem h]

/-- The walk form, written as `α (x+1) < c_x + 1`, is equivalent to the rank form
`α y < c_y` at every chosen `y` together with the endpoint condition `α (n+1) < R + 1`. -/
theorem walk_iff_core (α : ℝ) (hα : 0 ≤ α) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 n) :
    (∀ x ≤ n, α * ((x : ℝ) + 1) < (cnt S x : ℝ) + 1) ↔
      ((∀ y ∈ S, α * (y : ℝ) < (cnt S y : ℝ)) ∧ α * ((n : ℝ) + 1) < (S.card : ℝ) + 1) := by
  constructor
  · intro h
    refine ⟨fun y hy => ?_, ?_⟩
    · have hy' := mem_Icc.mp (hS hy)
      have h' := h (y - 1) (by omega)
      have hcast : ((y - 1 : ℕ) : ℝ) + 1 = y := by
        rw [Nat.cast_sub hy'.1]
        push_cast
        ring
      rw [hcast] at h'
      have e : (cnt S y : ℝ) = (cnt S (y - 1) : ℝ) + 1 := by
        exact_mod_cast cnt_pred_of_mem hy hy'.1
      linarith
    · have h' := h n le_rfl
      rwa [cnt_of_forall_le (fun z hz => (mem_Icc.mp (hS hz)).2)] at h'
  · rintro ⟨h1, h2⟩ x hx
    by_cases hT : (S.filter (fun z => x < z)).Nonempty
    · have hyT : (S.filter (fun z => x < z)).min' hT ∈ S.filter (fun z => x < z) :=
        min'_mem _ _
      rw [mem_filter] at hyT
      have hmin : ∀ z ∈ S, x < z → (S.filter (fun z => x < z)).min' hT ≤ z :=
        fun z hz hxz => min'_le _ _ (mem_filter.mpr ⟨hz, hxz⟩)
      have e := cnt_succ_of_min hyT.1 hyT.2 hmin
      have hy := h1 _ hyT.1
      rw [e] at hy
      push_cast at hy
      have hxy : (x : ℝ) + 1 ≤ ((S.filter (fun z => x < z)).min' hT : ℝ) := by
        exact_mod_cast hyT.2
      have := mul_le_mul_of_nonneg_left hxy hα
      linarith
    · have hall : ∀ z ∈ S, z ≤ x := by
        intro z hz
        by_contra hc
        exact hT ⟨z, mem_filter.mpr ⟨hz, by omega⟩⟩
      rw [cnt_of_forall_le hall]
      have hxn : (x : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have : (x : ℝ) ≤ n := by exact_mod_cast hx
        linarith
      have := mul_le_mul_of_nonneg_left hxn hα
      linarith

/-- For the `i`-th element `e_{i+1}` of `S` (0-indexed `i`), `c_{e_{i+1}} = i + 1`. -/
lemma cnt_orderEmbOfFin (S : Finset ℕ) {k : ℕ} (h : S.card = k) (i : Fin k) :
    cnt S (S.orderEmbOfFin h i) = (i : ℕ) + 1 := by
  unfold cnt
  have hset : S.filter (· ≤ S.orderEmbOfFin h i)
      = (Finset.Iic i).map (S.orderEmbOfFin h).toEmbedding := by
    ext z
    simp only [mem_filter, mem_map, mem_Iic, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hz, hzi⟩
      have hr : z ∈ Set.range (S.orderEmbOfFin h) := by
        rw [range_orderEmbOfFin]
        exact mem_coe.mpr hz
      obtain ⟨j, rfl⟩ := hr
      exact ⟨j, (S.orderEmbOfFin h).le_iff_le.mp hzi, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem S h j, (S.orderEmbOfFin h).le_iff_le.mpr hj⟩
  rw [hset, card_map, Fin.card_Iic]

/-- The rank condition at chosen points is the condition `α e_r < r` for every `r`. -/
lemma rank_iff (α : ℝ) (S : Finset ℕ) :
    (∀ i : Fin S.card, α * (S.orderEmbOfFin rfl i : ℝ) < ((i : ℕ) : ℝ) + 1) ↔
      ∀ y ∈ S, α * (y : ℝ) < (cnt S y : ℝ) := by
  constructor
  · intro h y hy
    have hr : y ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      exact mem_coe.mpr hy
    obtain ⟨i, rfl⟩ := hr
    rw [cnt_orderEmbOfFin]
    push_cast
    exact h i
  · intro h i
    have h' := h _ (orderEmbOfFin_mem S rfl i)
    rw [cnt_orderEmbOfFin] at h'
    push_cast at h'
    exact h'

/-- Walk equivalence of n-b43a813fe4 §1, in its correct form. For `0 < α`, `λ = 1/α`,
`u = 1 - α`, `R = |S|`, `S ⊆ [n]` with elements `e_1 < … < e_R`
(`e_{i+1} = S.orderEmbOfFin rfl i`), and `c_x = #{r : e_r ≤ x}`:
`Y_x = c_x - α x > -u` for all `x = 0..n` iff `e_r < λ r` for all `r` AND `R > α n - u`.
The endpoint condition cannot be dropped (e.g. `S = ∅`, `n = 1`, `α = log_3 2`). -/
theorem walk_iff (α : ℝ) (hα : 0 < α) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 n) :
    (∀ x ≤ n, (cnt S x : ℝ) - α * x > -(1 - α)) ↔
      ((∀ i : Fin S.card, (S.orderEmbOfFin rfl i : ℝ) < (((i : ℕ) : ℝ) + 1) / α) ∧
        (S.card : ℝ) > α * n - (1 - α)) := by
  have e1 : (∀ x ≤ n, (cnt S x : ℝ) - α * x > -(1 - α)) ↔
      (∀ x ≤ n, α * ((x : ℝ) + 1) < (cnt S x : ℝ) + 1) := by
    refine forall₂_congr (fun x _ => ?_)
    constructor <;> intro h <;> linarith
  have e2 : (∀ i : Fin S.card, (S.orderEmbOfFin rfl i : ℝ) < (((i : ℕ) : ℝ) + 1) / α) ↔
      (∀ i : Fin S.card, α * (S.orderEmbOfFin rfl i : ℝ) < ((i : ℕ) : ℝ) + 1) := by
    refine forall_congr' (fun i => ?_)
    rw [lt_div_iff₀ hα, mul_comm]
  have e3 : (S.card : ℝ) > α * n - (1 - α) ↔ α * ((n : ℝ) + 1) < (S.card : ℝ) + 1 := by
    constructor <;> intro h <;> linarith
  rw [e1, e2, e3, rank_iff, walk_iff_core α hα.le n S hS]

/-- The note's case `α = log_3 2`, `λ = log_2 3`. -/
theorem walk_iff_log (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 n) :
    (∀ x ≤ n, (cnt S x : ℝ) - Real.logb 3 2 * x > -(1 - Real.logb 3 2)) ↔
      ((∀ i : Fin S.card,
          (S.orderEmbOfFin rfl i : ℝ) < Real.logb 2 3 * (((i : ℕ) : ℝ) + 1)) ∧
        (S.card : ℝ) > Real.logb 3 2 * n - (1 - Real.logb 3 2)) := by
  have hα : 0 < Real.logb 3 2 := Real.logb_pos (by norm_num) (by norm_num)
  have hinv : Real.logb 2 3 = (Real.logb 3 2)⁻¹ := by rw [Real.inv_logb]
  rw [walk_iff _ hα n S hS]
  simp only [hinv, div_eq_mul_inv, mul_comm]

lemma half_le_logb : (1 : ℝ) / 2 ≤ Real.logb 3 2 := by
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
  have h : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- The endpoint condition `R > α n - u` in `walk_iff_log` cannot be dropped: the subset
condition alone does not imply the walk condition (`S = ∅`, `n = 1`). -/
theorem endpoint_needed :
    ¬ ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Icc 1 n →
      (∀ i : Fin S.card, (S.orderEmbOfFin rfl i : ℝ) < Real.logb 2 3 * (((i : ℕ) : ℝ) + 1)) →
        ∀ x ≤ n, (cnt S x : ℝ) - Real.logb 3 2 * x > -(1 - Real.logb 3 2) := by
  intro h
  have h' := h 1 ∅ (empty_subset _)
    (fun i => absurd i.2 (by simp)) 1 le_rfl
  have hc : cnt (∅ : Finset ℕ) 1 = 0 := by simp [cnt]
  rw [hc] at h'
  push_cast at h'
  linarith [half_le_logb]

section Decomposition

open Classical

/-- The subset condition `e_r < r / α` for every `r` (with `λ = 1/α`). -/
def Econd (α : ℝ) (S : Finset ℕ) : Prop :=
  ∀ i : Fin S.card, (S.orderEmbOfFin rfl i : ℝ) < (((i : ℕ) : ℝ) + 1) / α

/-- Decomposition by `R`: the number of subsets of `[n]` with the subset condition and
`R > α n - u` is `∑_{α n - u < R ≤ n} B(n, R)`. -/
theorem decomposition (α : ℝ) (n : ℕ) :
    ((Icc 1 n).powerset.filter (fun S => Econd α S ∧ (S.card : ℝ) > α * n - (1 - α))).card =
      ∑ R ∈ (range (n + 1) : Finset ℕ).filter (fun R : ℕ => (R : ℝ) > α * n - (1 - α)),
        ((Icc 1 n).powersetCard R |>.filter (Econd α)).card := by
  have H : ∀ S ∈ (Icc 1 n).powerset.filter
      (fun S => Econd α S ∧ (S.card : ℝ) > α * n - (1 - α)),
      S.card ∈ (range (n + 1) : Finset ℕ).filter (fun R : ℕ => (R : ℝ) > α * n - (1 - α)) := by
    intro S hS
    rw [mem_filter, mem_powerset] at hS
    rw [mem_filter, mem_range]
    refine ⟨?_, hS.2.2⟩
    have hle := card_le_card hS.1
    rw [Nat.card_Icc] at hle
    omega
  rw [card_eq_sum_card_fiberwise H]
  apply sum_congr rfl
  intro R hR
  congr 1
  ext S
  simp only [mem_filter, mem_powerset, mem_powersetCard]
  constructor
  · rintro ⟨⟨hS, he, _⟩, hc⟩
    exact ⟨⟨hS, hc⟩, he⟩
  · rintro ⟨⟨hS, hc⟩, he⟩
    refine ⟨⟨hS, he, ?_⟩, hc⟩
    rw [hc]
    exact (mem_filter.mp hR).2

/-- Walk form of the count: the number of subsets of `[n]` whose walk stays above `-u`
is `∑_{α n - u < R ≤ n} B(n, R)` (n-b43a813fe4 §1 with the endpoint condition). -/
theorem walk_count (α : ℝ) (hα : 0 < α) (n : ℕ) :
    ((Icc 1 n).powerset.filter
        (fun S => ∀ x ≤ n, (cnt S x : ℝ) - α * x > -(1 - α))).card =
      ∑ R ∈ (range (n + 1) : Finset ℕ).filter (fun R : ℕ => (R : ℝ) > α * n - (1 - α)),
        ((Icc 1 n).powersetCard R |>.filter (Econd α)).card := by
  rw [← decomposition]
  congr 1
  apply filter_congr
  intro S hS
  exact walk_iff α hα n S (mem_powerset.mp hS)

end Decomposition

end SubsetWalkEquivalence
