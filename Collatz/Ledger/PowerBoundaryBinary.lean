import Collatz.Ledger.PowerBoundaryMeans

/-!
# Summable changes force a binary limiting density

For fixed coarse columns compare their limiting values with the binary labels
from which they started. The total error is bounded by a tail of the series
of changes. The number of columns is increased only after taking their limits.
-/
namespace CollatzConjecture.PowerBoundaryBinary
open Filter Finset PowerBoundaryVariation PowerBoundaryMeans
open PowerBoundaryQuartet (total)
open PowerPairTransfer (Inv)
open scoped Topology
noncomputable section
set_option maxHeartbeats 24000000
variable {P : ℕ → Prop} {c : ℝ}

def col (P : ℕ → Prop) (i m : ℕ) : ℝ :=
  scaled (A P) (i+1) m - scaled (A P) i m

theorem first (P : ℕ → Prop) (i : ℕ) : col P i 0=g P i := by
  simp [col,scaled,A,total]

theorem limit_col
    (l : ∀ n : ℕ, Tendsto (scaled (A P) n) atTop (𝓝 ((n:ℝ)*c))) (i : ℕ) :
    Tendsto (col P i) atTop (𝓝 c) := by
  have z:=(l (i+1)).sub (l i)
  rw [show ((i+1:ℕ):ℝ)*c-(i:ℝ)*c=c by push_cast;ring] at z
  exact z

theorem one_step (inv : Inv P) (n j : ℕ) :
    ∑ i ∈ range n, dist (col P i j) (col P i (j+1)) ≤ scaled (D P) (4*n) j := by
  let f (i : ℕ) := scaled (D P) (4*i) j
  have h (i : ℕ) : dist (col P i j) (col P i (j+1)) ≤ f (i+1)-f i := by
    rw [dist_comm,Real.dist_eq]
    exact local_error inv (show i ≤ i+1 by omega) j
  have z : f 0=0 := by simp [f,scaled,D,total]
  apply (sum_le_sum (s:=range n) (fun i _ => h i)).trans
  rw [sum_range_sub,z,sub_zero]

theorem telescope (inv : Inv P) (n m : ℕ) :
    ∑ i ∈ range n, |(g P i:ℝ)-col P i m| ≤ ∑ j ∈ range m, scaled (D P) (4*n) j := by
  have h (i : ℕ) := dist_le_range_sum_dist (col P i) m
  apply le_trans _ (sum_le_sum (s:=range m) (fun j _ => one_step inv n j))
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro i _
  simpa only [first,Real.dist_eq] using h i

def tail (P : ℕ → Prop) (j : ℕ) := ∑' k, mass (D P) (k+(j+1))

theorem approx (inv : Inv P) (s : Small (D P)) (j m : ℕ) :
    ∑ i ∈ range (4^j), |(g P i:ℝ)-col P i m| ≤ 4^(j+1)*tail P j := by
  apply (telescope inv _ _).trans
  have v : ∀ k, scaled (D P) (4*4^j) k=4^(j+1)*mass (D P) (k+(j+1)) := by
    intro k
    rw [←pow_succ',shift]
  simp_rw [v]
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (((summable_nat_add_iff (j+1)).mpr s).sum_le_tsum
    (range m) (fun k _ => mass_nonneg _ _)) (by positivity)

theorem bound (inv : Inv P) (s : Small (D P))
    (l : ∀ n : ℕ, Tendsto (scaled (A P) n) atTop (𝓝 ((n:ℝ)*c))) (j : ℕ) :
    ∑ i ∈ range (4^j), |(g P i:ℝ)-c| ≤ 4^(j+1)*tail P j := by
  have v : Tendsto (fun m => ∑ i ∈ range (4^j), |(g P i:ℝ)-col P i m|)
      atTop (𝓝 (∑ i ∈ range (4^j), |(g P i:ℝ)-c|)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((limit_col l i).const_sub _).abs
  exact le_of_tendsto v (Eventually.of_forall (approx inv s j))

theorem binary (inv : Inv P) (s : Small (D P))
    (l : ∀ n : ℕ, Tendsto (scaled (A P) n) atTop (𝓝 ((n:ℝ)*c))) : c=0 ∨ c=1 := by
  let d:=min |(0:ℝ)-c| |1-c|
  have h (j : ℕ) : d ≤ 4 * tail P j := by
    have lower (i : ℕ) : d ≤ |(g P i:ℝ)-c| := by
      rcases bit P i with a|a
      · rw [a,Nat.cast_zero]
        exact min_le_left .. 
      rw [a,Nat.cast_one]
      exact min_le_right ..
    have v:= (sum_le_sum (s:=range (4^j)) (fun i _ => lower i)).trans (bound inv s l j)
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_assoc] at v
    exact le_of_mul_le_mul_left v (by positivity)
  have t : Tendsto (tail P) atTop (𝓝 0) :=
    (tendsto_sum_nat_add (mass (D P))).comp (tendsto_add_atTop_nat 1)
  have k:=ge_of_tendsto (t.const_mul 4) (Eventually.of_forall h)
  rw [mul_zero] at k
  by_contra! e
  have p : 0 < d := lt_min (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm e.1)))
    (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm e.2)))
  exact (not_lt.mpr k) p

theorem dichotomy (inv : Inv P) (s : Small (D P)) :
    Tendsto (mass (A P)) atTop (𝓝 0) ∨ Tendsto (mass (A P)) atTop (𝓝 1) := by
  obtain ⟨c,l⟩:=linear_limit inv s
  have v : Tendsto (mass (A P)) atTop (𝓝 c) := by
    have eq : mass (A P)=scaled (A P) 1 := by funext j;simp [scaled,mass]
    rw [eq]
    simpa using l 1
  rcases binary inv s l with rfl|rfl
  · exact Or.inl v
  exact Or.inr v

#print axioms first
#print axioms limit_col
#print axioms one_step
#print axioms telescope
#print axioms approx
#print axioms bound
#print axioms binary
#print axioms dichotomy
end
end CollatzConjecture.PowerBoundaryBinary
