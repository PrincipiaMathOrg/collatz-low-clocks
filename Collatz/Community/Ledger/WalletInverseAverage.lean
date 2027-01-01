import Collatz.Community.Ledger.WalletInverseTransfer
namespace CollatzConjecture.WalletInverseMean
open WalletInverseBudget (pre)
open Finset
local notation "T" => shortcutStep
def count (d m:ℕ):= (pre d m).card
theorem next (d m:ℕ):count (d+1) m=count d (2*m)+(if m%3=2 then count d ((2*m-1)/3) else 0):=by
  by_cases phase:m%3=2
  · have distinct:2*m≠(2*m-1)/3:=by omega
    have dis:Disjoint (pre d (2*m)) (pre d ((2*m-1)/3)):=by
      apply disjoint_left.mpr
      intro x l r
      exact distinct (((WalletInverseBudget.mem ..).mp l).symm.trans ((WalletInverseBudget.mem ..).mp r))
    simp [count,pre,phase,card_union_of_disjoint dis]
  · simp [count,pre,phase]

theorem period (d m t:ℕ):count d (m+3^d*t)=count d m:=by
  induction d generalizing m t with
  | zero=>simp [count,pre]
  | succ d ih=>
    rw [next,next]
    have tag:(m+3^(d+1)*t)%3=m%3:=by
      rw [pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left]
    rw [tag,show 2*(m+3^(d+1)*t)=2*m+3^d*(6*t) by rw [pow_succ];ring,ih]
    by_cases eq:m%3=2
    · have pe:0 < m :=by omega
      have ex:2*m+3^d*(6*t)-1=(2*m-1)+3*(3^d*(2*t)):=by
        have sw:3^d*(6*t)=3*(3^d*(2*t)):=by ring
        rw [sw];omega
      simp only [eq,ite_true,ex,Nat.add_mul_div_left _ _ (by decide:0<3),ih]
    · simp [eq]

theorem residue (d m:ℕ):count d (m%3^d)=count d m:=by
  have eq:=period d (m%3^d) (m/3^d)
  rw [Nat.mod_add_div] at eq;exact eq.symm

theorem affine_sum (d b:ℕ) :
    ∑ i ∈ range (3^d),count d (2*i+b)=∑ i ∈ range (3^d),count d i :=by
  classical
  let M:=3^d
  let f (x:Fin M):Fin M:=⟨(2*x.val+b)%M,Nat.mod_lt _ (by dsimp [M];positivity)⟩
  have inject:Function.Injective f:=by
    intro i j h
    have eq:2*i.val+b≡2*j.val+b [MOD M]:=congrArg Fin.val h
    have cop:M.Coprime 2:=(by decide:Nat.Coprime 3 2).pow_left _
    have src: i.val≡j.val [MOD M]:=(Nat.ModEq.add_right_cancel' b eq).cancel_left_of_coprime cop
    apply Fin.ext;simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using src
  let perm:=Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inject)
  have sum:=Equiv.sum_comp perm (fun x:Fin M=>count d x.val)
  calc
    _=∑ i:Fin M,count d (2*i.val+b):=(Fin.sum_univ_eq_sum_range _ _).symm
    _=∑ i:Fin M,count d (perm i).val:=by apply sum_congr rfl;intro i _;exact (residue ..).symm
    _=∑ i:Fin M,count d i.val:=sum
    _=_:=Fin.sum_univ_eq_sum_range _ _

theorem odd_sum (f:ℕ→ℕ) (M:ℕ) :
    ∑ i ∈ range (3*M),(if i%3=2 then f ((2*i-1)/3) else 0) = ∑ i ∈ range M,f (2*i+1) :=by
  induction M with
  | zero=>simp
  | succ M ih=>
    rw [show 3*(M+1)=3*M+1+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    simp only [show (3*M)%3≠2 by omega,show (3*M+1)%3≠2 by omega,show (3*M+1+1)%3=2 by omega,ite_false,ite_true,Nat.add_zero]
    rw [show (2*(3*M+1+1)-1)/3=2*M+1 by omega]

theorem repeat_sum (d b:ℕ):
    ∑ m ∈ range (3^d*b),count d (2*m)=b*∑m∈range (3^d),count d m :=by
  induction b with
  | zero=>simp
  | succ b ih=>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.succ_mul]
    congr 1
    calc
      _=∑ m ∈ range (3^d),count d (2*m+0):=by
        apply sum_congr rfl;intro i _
        rw [Nat.add_zero,show 2*(3^d*b+i)=2*i+3^d*(2*b) by ring,period]
      _=_:=affine_sum d 0

theorem total (d:ℕ) : ∑ m ∈ range (3^d),count d m=4^d :=by
  induction d with
  | zero=>simp [count,pre]
  | succ d ih=>
    simp only [next,sum_add_distrib]
    rw [pow_succ',odd_sum,affine_sum,Nat.mul_comm 3 (3^d),repeat_sum,ih,pow_succ];ring
#print axioms total
end CollatzConjecture.WalletInverseMean
