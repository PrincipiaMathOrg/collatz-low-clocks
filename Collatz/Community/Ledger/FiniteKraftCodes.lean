import Mathlib
import Collatz.Community.Ledger.GeneralMatchingCost

/-! Finite Kraft mass for complete positive exponent blocks. -/

namespace CollatzConjecture.KraftCodes

open scoped BigOperators
open CollatzConjecture.MatchingBlocks

theorem finite_geometric_mass (B : ℕ) :
    ∑ b : Fin B, (1 / 2 : ℝ) ^ (b.val + 1) = 1 - (1 / 2 : ℝ) ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ b : Fin B, (1 / 2 : ℝ) ^ (b.val + 1)) +
      (1 / 2 : ℝ) ^ (B + 1) = 1 - (1 / 2 : ℝ) ^ (B + 1)
    rw [ih, pow_succ]
    ring

theorem tuple_mass_le_one (L B : ℕ) :
    (∑ v : Fin L → Fin B, ∏ t : Fin L, (1 / 2 : ℝ) ^ ((v t).val + 1)) ≤ 1 := by
  classical
  let c : ℝ := ∑ b : Fin B, (1 / 2 : ℝ) ^ (b.val + 1)
  have hc0 : 0 ≤ c := Finset.sum_nonneg (by intros; positivity)
  have hc1 : c ≤ 1 := by
    dsimp [c]
    rw [finite_geometric_mass]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ B := by positivity
    linarith
  have hpow : ∀ n : ℕ, c ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        c ^ (n + 1) = c ^ n * c := pow_succ c n
        _ ≤ 1 * 1 := mul_le_mul ih hc1 hc0 (by norm_num)
        _ = 1 := by norm_num
  have heq := (Fintype.prod_sum
    (fun (_t : Fin L) (b : Fin B) => (1 / 2 : ℝ) ^ (b.val + 1))).symm
  have heq' :
      (∑ v : Fin L → Fin B, ∏ t : Fin L, (1 / 2 : ℝ) ^ ((v t).val + 1)) = c ^ L := by
    simpa [c] using heq
  rw [heq']
  exact hpow L

/-- Distinct complete positive blocks have total dyadic Kraft mass at most one. -/
theorem finite_kraft {ι : Type} [Fintype ι]
    (a : ι → ℕ) (L : ℕ) (offset : Fin L → Equiv.Perm ι)
    (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective (fun i => fun t : Fin L => a (offset t i))) :
    ∑ i, (1 / 2 : ℝ) ^ blockCost a L offset i ≤ 1 := by
  classical
  let B : ℕ := Finset.univ.sup a
  let code : ι → Fin L → Fin B := fun i t =>
    ⟨a (offset t i) - 1, by
      have hp := ha (offset t i)
      have hb : a (offset t i) ≤ B := Finset.le_sup (Finset.mem_univ _)
      omega⟩
  have hcode : Function.Injective code := by
    intro i j he
    apply hinj
    funext t
    change a (offset t i) = a (offset t j)
    have ht := congrArg Fin.val (congrFun he t)
    dsimp [code] at ht
    have hi := ha (offset t i)
    have hj := ha (offset t j)
    omega
  let weight : (Fin L → Fin B) → ℝ :=
    fun v => ∏ t : Fin L, (1 / 2 : ℝ) ^ ((v t).val + 1)
  have hw (i : ι) : (1 / 2 : ℝ) ^ blockCost a L offset i = weight (code i) := by
    dsimp [weight]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    dsimp [code]
    have hp := ha (offset t i)
    omega
  calc
    (∑ i, (1 / 2 : ℝ) ^ blockCost a L offset i) = ∑ i, weight (code i) :=
      Finset.sum_congr rfl (fun i _ => hw i)
    _ = ∑ v ∈ (Finset.univ : Finset ι).image code, weight v :=
      (Finset.sum_image (fun i _ j _ he => hcode he)).symm
    _ ≤ ∑ v, weight v := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intro v _ _; dsimp [weight]; positivity)
    _ ≤ 1 := tuple_mass_le_one L B

#print axioms finite_geometric_mass
#print axioms tuple_mass_le_one
#print axioms finite_kraft

end CollatzConjecture.KraftCodes
