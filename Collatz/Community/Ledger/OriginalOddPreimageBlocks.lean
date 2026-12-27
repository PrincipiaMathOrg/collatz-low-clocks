import Collatz.Community.Ledger.OriginalOddPreimageTree
import Mathlib.Data.List.OfFn
namespace CollatzConjecture.OriginalOddPreimageBlocks
open OriginalOddPreimageTree OriginalPhysicalComponents Finset

def ones : List Bool → ℕ
  | [] => 0
  | b::w => (if b then 1 else 0)+ones w
private theorem flip_count (w : List Bool) : ones w + ones (w.map (!·))=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ones] at * <;> omega

def encoded {k : ℕ} (f : Fin (2*k+1) → Bool) : List Bool :=
  let w:=false::List.ofFn f
  if ones w≤k+1 then w else w.map (!·)
theorem encoded_spec {k : ℕ} (f : Fin (2*k+1) → Bool) :
    (encoded f).length=2*(k+1) ∧ ones (encoded f)≤k+1 := by
  have eq:=flip_count (false::List.ofFn f)
  simp only [List.length_cons,List.length_ofFn] at eq
  by_cases h : ones (false::List.ofFn f) ≤ k+1
  · simp only [encoded,if_pos h,List.length_cons,List.length_ofFn]
    exact ⟨by omega,h⟩
  · simp only [encoded,if_neg h,List.length_map,List.length_cons,List.length_ofFn]
    exact ⟨by omega,by omega⟩
theorem encoded_inj {k : ℕ} : Function.Injective (@encoded k) := by
  intro f g eq
  simp only [encoded] at eq
  split at eq <;> split at eq
  · exact List.ofFn_inj.mp (List.cons.inj eq).2
  · simp at eq
  · simp at eq
  · have pair:=(List.cons.inj eq).2
    have undo:=congrArg (List.map (!·)) pair
    have idmap (l : List Bool) : l.map (fun b=>b)=l := by induction l <;> simp_all
    apply List.ofFn_inj.mp
    simpa only [List.map_map,Function.comp_def,Bool.not_not,idmap] using undo

theorem price (n : Node) (w : List Bool) :
    3^w.length*(walk n w).val≤(16^w.length*4^(ones w))*n.val := by
  induction w with
  | nil => simp [ones,walk]
  | cons i w ih =>
    have one:=slope (walk n w) i
    have le : 3*(child (walk n w) i).val ≤ (if i then 64 else 16)*(walk n w).val := by omega
    have a:=Nat.mul_le_mul_left (3^w.length) le
    have b:=Nat.mul_le_mul_left (if i then 64 else 16) ih
    cases i <;> simp only [ones,walk,List.length_cons,pow_succ,ite_true,ite_false,Bool.false_eq_true,Nat.zero_add,Nat.one_add] at a b ⊢ <;> nlinarith only [a,b]

theorem block_price {k : ℕ} (n : Node) (f : Fin (2*k+1) → Bool) :
    (walk n (encoded f)).val ≤ 114^(k+1)*n.val := by
  obtain ⟨len,count⟩:=encoded_spec f
  have base:=price n (encoded f)
  rw [len] at base
  have more:=Nat.mul_le_mul_right n.val (Nat.mul_le_mul_left (16^(2*(k+1))) (Nat.pow_le_pow_right (by decide : 0<4) count))
  have lim : (1024:ℕ)^(k+1) ≤ (9*114)^(k+1) := Nat.pow_le_pow_left (by decide) _
  have coeff : 16^(2*(k+1))*4^(k+1)=(1024:ℕ)^(k+1) := by rw [pow_mul,←mul_pow];rfl
  have scale : 3^(2*(k+1))=(9:ℕ)^(k+1) := by rw [pow_mul];rfl
  rw [coeff] at more
  rw [scale] at base
  rw [mul_pow] at lim
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<9) (n:=k+1))
  exact (base.trans more).trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right n.val lim)

theorem seed {x : ℕ} (pos : 0<x) : ∃ n : Node, rep n.val=rep x ∧ n.val≤2*x := by
  obtain ⟨i,p,op,hp⟩:=Nat.exists_eq_two_pow_mul_odd pos.ne'
  have pm : p%2=1 :=Nat.odd_iff.mp op
  have pp : 0<p :=by omega
  have small : p≤x := by rw [hp];exact Nat.le_mul_of_pos_left p (Nat.pow_pos (by decide))
  obtain ⟨j,m,om,hm⟩:=Nat.exists_eq_two_pow_mul_odd (n:=3*p+1) (by omega)
  have mm:=Nat.odd_iff.mp om
  have unit : m%3≠0 := by
    intro d
    have dh : 3 ∣ 3*p+1 := hm ▸ (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero d) _)
    omega
  have jp : 0<j := by
    by_contra! h
    have z : j=0 :=by omega
    rw [z,pow_zero,one_mul] at hm
    omega
  have bound : 2*m≤3*p+1 := by
    rw [hm];exact Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0<2) jp)
  have visits : shortcutStep p=shortcutStep (3*p+1) := by unfold shortcutStep;simp only [Nat.even_iff];split <;> split <;> omega
  refine ⟨⟨m,mm,unit⟩,?_,by change m≤2*x;omega⟩
  change rep m=rep x
  calc
    rep m=rep (3*p+1) :=by rw [hm,down]
    _=rep p :=(step _).trans ((congrArg rep visits.symm).trans (step _).symm)
    _=rep x :=by rw [hp,down]

#print axioms block_price
#print axioms seed
end CollatzConjecture.OriginalOddPreimageBlocks
