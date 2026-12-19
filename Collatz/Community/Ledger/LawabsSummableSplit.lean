import Mathlib

/-!
# Lawabs p+q summable split bound

Abstract finite lemmas for the lawabs horizon-free shape: with
`LA[j,k] = law_j · |g_k|` (entrywise absolute value, `law_j ≥ 0`),
`L_m = ∑_{j<m} LA[j, m-1-j]` and `S_m = ∑_{j<m} |law_j · g_{m-1-j}|`,
we prove `S_m ≤ L_m`, the summable split bound
`L_m ≤ (∑' k, p k) + (∑' j, q j)` whenever `LA[j,k] ≤ p k + q j`
with `p, q ≥ 0` summable, and the `linf` instantiation shape
`LA[j,k] ≤ linf · |g_k| + ‖law_j - linf‖₁ * G` when `‖g_k‖∞ ≤ G`.

No census constants, no product-geometric hypothesis, no numeric claim.
Persistence and tail-rate instantiation are not established here.
-/

namespace LawabsSummableSplit

variable {n : ℕ}

/-- Entrywise-abs dot product `u · |v|`. -/
def dotAbs (u v : Fin n → ℝ) : ℝ := ∑ i, u i * |v i|

/-- Plain dot product `u · v`. -/
def dot (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

/-- `L_m = ∑_{j<m} LA[j, m-1-j]`. -/
def L (law g : ℕ → Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, dotAbs (law j) (g (m - 1 - j))

/-- `S_m = ∑_{j<m} |law_j · g_{m-1-j}|`. -/
def S (law g : ℕ → Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, |dot (law j) (g (m - 1 - j))|

/-- (1) `S_m ≤ L_m` when every `law_j` is entrywise nonnegative. -/
theorem S_le_L (law g : ℕ → Fin n → ℝ)
    (hlaw : ∀ j i, 0 ≤ law j i) (m : ℕ) :
    S law g m ≤ L law g m := by
  apply Finset.sum_le_sum
  intro j _
  unfold dot dotAbs
  calc |∑ i, law j i * g (m - 1 - j) i|
      ≤ ∑ i, |law j i * g (m - 1 - j) i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, law j i * |g (m - 1 - j) i| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (hlaw j i)]

/-- (2) Summable split bound: if `LA[j,k] ≤ p k + q j` for all `j, k`,
with `p, q ≥ 0` summable (exact hypotheses), then for every `m`,
`L_m ≤ (∑' k, p k) + (∑' j, q j)`. -/
theorem L_le_tsum_add_tsum (law g : ℕ → Fin n → ℝ)
    (p q : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hq : ∀ j, 0 ≤ q j)
    (hpsum : Summable p) (hqsum : Summable q)
    (hLA : ∀ j k, dotAbs (law j) (g k) ≤ p k + q j) (m : ℕ) :
    L law g m ≤ (∑' k, p k) + (∑' j, q j) := by
  unfold L
  calc ∑ j ∈ Finset.range m, dotAbs (law j) (g (m - 1 - j))
      ≤ ∑ j ∈ Finset.range m, (p (m - 1 - j) + q j) :=
        Finset.sum_le_sum fun j _ => hLA j (m - 1 - j)
    _ = (∑ j ∈ Finset.range m, p j) + (∑ j ∈ Finset.range m, q j) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_reflect]
    _ ≤ (∑' k, p k) + (∑' j, q j) := by
        apply add_le_add
        · exact hpsum.sum_le_tsum _ (fun k _ => hp k)
        · exact hqsum.sum_le_tsum _ (fun j _ => hq j)

/-- (3) Instantiation shape: for any vector `linf` and bound `G` with
`|g_k i| ≤ G` for all `i`, 
`LA[j,k] ≤ linf · |g_k| + (∑ i, |law_j i - linf i|) * G`. -/
theorem dotAbs_le_linf_add (law g : ℕ → Fin n → ℝ)
    (linf : Fin n → ℝ) (G : ℝ) (j k : ℕ)
    (hG : ∀ i, |g k i| ≤ G) :
    dotAbs (law j) (g k)
      ≤ dotAbs linf (g k) + (∑ i, |law j i - linf i|) * G := by
  unfold dotAbs
  rw [Finset.sum_mul]
  have hsplit : Finset.sum Finset.univ (fun i => law j i * |g k i|)
      = Finset.sum Finset.univ (fun i => linf i * |g k i|)
        + Finset.sum Finset.univ (fun i => (law j i - linf i) * |g k i|) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit]
  refine add_le_add le_rfl ?_
  have h1 : Finset.sum Finset.univ (fun i => (law j i - linf i) * |g k i|)
      ≤ Finset.sum Finset.univ (fun i => abs ((law j i - linf i) * |g k i|)) :=
    Finset.sum_le_sum fun i _ => le_abs_self _
  have h2 : Finset.sum Finset.univ (fun i => abs ((law j i - linf i) * |g k i|))
      = Finset.sum Finset.univ (fun i => |law j i - linf i| * |g k i|) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_mul, abs_abs]
  have h3 : Finset.sum Finset.univ (fun i => |law j i - linf i| * |g k i|)
      ≤ Finset.sum Finset.univ (fun i => |law j i - linf i| * G) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hG i) (abs_nonneg _)
  exact le_trans h1 (le_trans (le_of_eq h2) h3)

/-- Combined consumer form: `S_m ≤ (∑' k, p k) + (∑' j, q j)` under the
hypotheses of (1) and (2). -/
theorem S_le_tsum_add_tsum (law g : ℕ → Fin n → ℝ)
    (hlaw : ∀ j i, 0 ≤ law j i)
    (p q : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hq : ∀ j, 0 ≤ q j)
    (hpsum : Summable p) (hqsum : Summable q)
    (hLA : ∀ j k, dotAbs (law j) (g k) ≤ p k + q j) (m : ℕ) :
    S law g m ≤ (∑' k, p k) + (∑' j, q j) :=
  le_trans (S_le_L law g hlaw m)
    (L_le_tsum_add_tsum law g p q hp hq hpsum hqsum hLA m)

end LawabsSummableSplit

#print axioms LawabsSummableSplit.S_le_L
#print axioms LawabsSummableSplit.L_le_tsum_add_tsum
#print axioms LawabsSummableSplit.dotAbs_le_linf_add
#print axioms LawabsSummableSplit.S_le_tsum_add_tsum
