import Collatz.Ledger.PowerHitMoment

/-!
# Summable reciprocal mass of the finite-time exceptions

For any fixed C, all but a set of finite reciprocal mass reach a
positive y with (C y)^5 ≤ n^4 in at most floor(log₂ n)+160 steps.
The exponential block bound uses exact integers.
-/
namespace CollatzConjecture.PowerHitSum
open Finset PowerHitMoment
open PowerBoundaryQuartet (mark)
open PowerHarmonic (term nn Thin)
noncomputable section
set_option maxHeartbeats 65000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 10000

def ratio : ℝ := (U:ℝ)/((A:ℝ)*V)
def slow (C i : ℕ) := ¬Quick C i

theorem parameters : 0<(A:ℝ) ∧ 0<(V:ℝ) ∧ 0≤ratio ∧ ratio<1 := by
  have a : 0<(A:ℝ) := by exact_mod_cast (show 0<A by decide)
  have v : 0<(V:ℝ) := by exact_mod_cast (show 0<V by decide)
  unfold ratio
  refine ⟨a,v,by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  exact_mod_cast prices.2

def block (C j : ℕ) : ℝ := ∑ i ∈ Ico (A^j) (A^(j+1)), term (slow C) i

theorem window (C j : ℕ) : block C j ≤ (A:ℝ)*(2049*C)*ratio^(j+1) := by
  obtain ⟨a,v,_,_⟩:=parameters
  let s:=Ico (A^j) (A^(j+1))
  let N:=∑ i ∈ s, mark (¬Quick C i)
  have countR : (V:ℝ)^(j+1)*N ≤ (2049*(C:ℝ))*U^(j+1) := by
    exact_mod_cast PowerHitMoment.count C j
  calc
    block C j ≤ (N:ℝ)/(A:ℝ)^j := by
      unfold N
      rw [Nat.cast_sum,Finset.sum_div]
      apply sum_le_sum
      intro i h
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have g : (A:ℝ)^j ≤ i := by exact_mod_cast (mem_Ico.mp h).1
      exact g.trans (le_add_of_nonneg_right zero_le_one)
    _ ≤ (((2049*(C:ℝ))*U^(j+1))/(V:ℝ)^(j+1)) / (A:ℝ)^j := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact countR
    _ = _ := by
      unfold ratio
      rw [div_pow,mul_pow (A:ℝ),pow_succ (A:ℝ)]
      field_simp

theorem blocks (C : ℕ) : Summable (block C) := by
  obtain ⟨a,v,r,l⟩:=parameters
  have z:=summable_geometric_of_lt_one r l
  have y:=(summable_nat_add_iff 1).mpr z
  apply Summable.of_nonneg_of_le _ (window C) (y.mul_left ((A:ℝ)*(2049*C)))
  intro j
  exact sum_nonneg (fun i _ => nn ..)

theorem upto (C j : ℕ) :
    ∑ i ∈ range (A^j), term (slow C) i =
    term (slow C) 0 + ∑ i ∈ range j, block C i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have g : A^j ≤ A^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [←sum_range_add_sum_Ico _ g,ih,sum_range_succ,add_assoc]
    rfl

theorem thin (C : ℕ) : Thin (slow C) := by
  apply summable_of_sum_range_le (nn _) (c:=term (slow C) 0+∑' j,block C j)
  intro n
  have g : n ≤ A^n := by
    have p : n < 2^n := Nat.lt_two_pow_self
    exact p.le.trans (Nat.pow_le_pow_left (by decide) n)
  apply (sum_le_sum_of_subset_of_nonneg (range_mono g) (fun i _ _ => nn ..)).trans
  rw [upto]
  exact add_le_add_right ((blocks C).sum_le_tsum (range n)
    (fun i _ => sum_nonneg (fun _ _ => nn ..))) _

theorem convergence (C : ℕ) :
    Summable (PowerBoundaryReciprocal.reciprocal (fun i => ¬Quick C i)) :=
  PowerHarmonic.thin_iff.mp (thin C)

#print axioms parameters
#print axioms window
#print axioms blocks
#print axioms upto
#print axioms thin
#print axioms convergence
end
end CollatzConjecture.PowerHitSum
