import Collatz.Community.Ledger.TowerParityPrefixCount
import Mathlib.Data.Nat.Factorization.Basic

namespace CollatzConjecture.TowerParityAllGrades
open Finset TowerParityPrefixCount

def Good (n s v : ℕ) : Prop :=
  ¬arm n (3^(s+2)) v ∧ ¬arm n (3*3^(s+2)) v ∧ ¬arm n (9*3^(s+2)) v
def Certified (n u : ℕ) : Prop := ∃ s≤n, ∃ v, Odd v ∧ u=2^s*v ∧ Good n s v
noncomputable def exceptions (n U : ℕ) : Finset ℕ := by
  classical exact (Icc 1 U).filter fun u => ¬Certified n u

private def candidates (n U s : ℕ) :=
  let M:=U/2^s
  (badArm n (3^(s+2)) M ∪ badArm n (3*3^(s+2)) M) ∪ badArm n (9*3^(s+2)) M
private def grade (n U s : ℕ) := (candidates n U s).image fun v => 2^s*v

private theorem one {a : ℕ} (odd : Odd a) (n N : ℕ) :
    4^n*(badArm n a N).card ≤ N+2^(100*n) := by
  let M:=2^(100*n)
  calc
    _ ≤ 4^n*((N/M+1)*(rare n).card) := Nat.mul_le_mul_left _ (arm_count odd n N)
    _ = (N/M+1)*(4^n*(rare n).card) := by ring
    _ ≤ (N/M+1)*M := Nat.mul_le_mul_left _ (rare_bound n)
    _ ≤ _ := by dsimp [M];rw [Nat.add_mul,one_mul];exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

private theorem grade_bound (n U s : ℕ) : 4^n*(grade n U s).card ≤ 3*(U/2^s+2^(100*n)) := by
  let a:=3^(s+2)
  let N:=U/2^s
  have ao : Odd a := (by decide : Odd (3:ℕ)).pow
  have p:=one ao n N
  have q:=one ((by decide : Odd (3:ℕ)).mul ao) n N
  have r:=one ((by decide : Odd (9:ℕ)).mul ao) n N
  have h : (grade n U s).card ≤ ((badArm n a N).card+(badArm n (3*a) N).card)+(badArm n (9*a) N).card := by
    apply (card_image_le).trans
    exact (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have z:=Nat.mul_le_mul_left (4^n) h
  rw [Nat.mul_add,Nat.mul_add] at z
  change 4^n*(grade n U s).card ≤ 3*(N+2^(100*n))
  omega

private theorem dyadic_sum (n U : ℕ) : (∑ s ∈ range n, U/2^s) ≤ 2*U := by
  induction n generalizing U with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ',←Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]
    have h:=ih (U/2)
    omega

private theorem cover (n U : ℕ) :
    exceptions n U ⊆ (range (n+1)).biUnion (grade n U) ∪ (Icc 1 (U/2^n)).image (fun i => 2^n*i) := by
  classical
  intro u hu
  have item:=mem_filter.mp (show u∈(Icc 1 U).filter (fun u => ¬Certified n u) from hu)
  obtain ⟨upos,ulim⟩:=mem_Icc.mp item.1
  obtain ⟨s,v,odd,eq⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : u≠0)
  by_cases low : s≤n
  · apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨s,mem_range.mpr (by omega),mem_image.mpr ⟨v,?_,eq.symm⟩⟩
    have vpos : 1≤v := by obtain ⟨z,hz⟩:=odd;omega
    have vlim : v≤U/2^s := (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr (by simpa [Nat.mul_comm,eq] using ulim)
    have bad : ¬Good n s v := fun good => item.2 ⟨s,low,v,odd,eq,good⟩
    unfold Good at bad
    unfold candidates
    simp only [mem_union,badArm,mem_filter,mem_Icc,vpos,vlim,and_self,true_and]
    tauto
  · apply mem_union_right
    obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (by omega : n ≤ s)
    have he : u=2^n*(2^j*v) := by rw [eq,hj,pow_add];ring
    have lo : 1 ≤ 2^j*v := by by_contra! h;rw [show 2^j*v=0 by omega,mul_zero] at he;omega
    apply mem_image.mpr
    exact ⟨_,mem_Icc.mpr ⟨lo,(Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by simpa [Nat.mul_comm,he] using ulim)⟩,he.symm⟩

/-- At most this many positive binary prices up to 2B fail the three-arm test. -/
theorem count (n B : ℕ) : (exceptions n (2*B)).card ≤
    12*B/4^n+3*(n+1)*2^(100*n)+2*B/2^n := by
  classical
  let U:=2*B
  let K:=range (n+1)
  let M:=2^(100*n)
  have sub := (card_le_card (cover n U)).trans (card_union_le ..)
  have tail : ((Icc 1 (U/2^n)).image (fun i => 2^n*i)).card ≤ U/2^n := by
    exact card_image_le.trans (by simp)
  have total : 4^n * (∑ s ∈ K, (grade n U s).card) ≤ 3*((∑ s ∈ K, U/2^s)+(n+1)*M) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ s ∈ K, 3*(U/2^s+M) := sum_le_sum fun s _ => grade_bound n U s
      _ = _ := by rw [←mul_sum,sum_add_distrib];simp [K]
  have upper := dyadic_sum (n+1) U
  change (∑ s ∈ K, U/2^s) ≤ 2*U at upper
  have four : 0 < (4:ℕ)^n := by positivity
  have pad : 3*(n+1)*M ≤ (3*(n+1)*M)*4^n := Nat.le_mul_of_pos_right _ four
  have sumle : (∑ s ∈ K, (grade n U s).card)*4^n ≤ 12*B+(3*(n+1)*M)*4^n := by
    rw [Nat.mul_comm] at total
    dsimp [U] at upper total ⊢
    nlinarith only [total,upper,pad]
  have narrow := (Nat.le_div_iff_mul_le four).mpr sumle
  rw [Nat.add_mul_div_right _ _ four] at narrow
  have unionle := card_biUnion_le (s:=K) (t:=grade n U)
  change (exceptions n U).card ≤ 12*B/4^n+3*(n+1)*M+U/2^n
  change (exceptions n U).card ≤ (K.biUnion (grade n U)).card + _ at sub
  omega

end CollatzConjecture.TowerParityAllGrades
