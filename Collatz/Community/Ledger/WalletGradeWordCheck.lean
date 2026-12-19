import Collatz.Community.Ledger.WalletDebtZero
import Collatz.Community.Ledger.WalletZeroSuffixDebt
namespace CollatzConjecture.WalletGradeWordCheck
open WalletMatchedCycles (advance follow)
open WalletInverseDebt (ones debt)
structure Code where
  len : ℕ
  odds : ℕ
  debt : ℕ
  deriving Repr, DecidableEq
def join (a b : Code) : Code :=
  ⟨a.len+b.len,a.odds+b.odds,3^b.odds*a.debt+2^a.len*b.debt⟩
def block : ℕ → ℕ → Code
  | 0,i => if i%2=1 then ⟨1,1,1⟩ else ⟨1,0,0⟩
  | s+1,i => join (block s (i%2^(2^s))) (block s (i/2^(2^s)))
def Valid (c : Code) := ∃ w:List Bool, c.len=w.length ∧ c.odds=ones w ∧ c.debt=debt w

private theorem append (u v : List Bool) : ones (u++v)=ones u+ones v ∧
    debt (u++v)=3^ones v*debt u+2^u.length*debt v :=by
  induction u with
  | nil =>simp [ones,debt]
  | cons b u ih =>
    cases b <;> simp only [List.cons_append,ones,debt,Bool.false_eq_true,ite_false,
      ite_true,Nat.add_zero,List.length_cons,ih.1,ih.2,pow_add,pow_succ] <;> constructor
    all_goals first | trivial | omega | ring

theorem join_valid {a b : Code} (aa : Valid a) (bb : Valid b) : Valid (join a b) :=by
  obtain ⟨u,un,uo,ud⟩:=aa
  obtain ⟨v,vn,vo,vd⟩:=bb
  exact ⟨u++v,by simp [join,un,vn],by simp [join,uo,vo,(append u v).1],
    by simp [join,ud,vd,vo,un,(append u v).2]⟩

theorem block_valid (s i : ℕ) : Valid (block s i) :=by
  induction s generalizing i with
  | zero =>unfold block;split
           · exact ⟨[true],rfl,rfl,rfl⟩
           · exact ⟨[false],rfl,rfl,rfl⟩
  | succ s ih=>exact join_valid (ih _) (ih _)

private theorem signed (w : List Bool) (q x y : ℤ) (oq : q%2=1)
    (eq : 2^w.length*y=3^(ones w)*x+q*(debt w:ℤ)) :
    follow q w.length x=(y,ones w) :=by
  induction w generalizing x with
  | nil =>simp [debt,ones] at eq; simpa [follow,ones] using eq.symm
  | cons b w ih =>
    have oo : (3:ℤ)^(ones w)%2=1:=Int.odd_iff.mp (Odd.pow (by decide : Odd (3:ℤ)))
    cases b <;> simp only [List.length_cons,ones,debt,Bool.false_eq_true,ite_false,
      ite_true,Nat.add_zero,pow_succ,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat] at eq ⊢
    · have par : x%2=0 :=by
        have md:=congrArg (fun z:ℤ=>z%2) eq
        simp [Int.add_emod,Int.mul_emod,oo] at md
        omega
      have st:2*advance q x=x:=by simp [advance,par];omega
      have xt:=congrArg (fun z=>3^ones w*z) st
      have sub : (2:ℤ)^w.length*y=3^ones w*advance q x+q*debt w:=by nlinarith only [eq,xt]
      simp [follow,par,ih (advance q x) sub]
    · have par : x%2=1 :=by
        have md:=congrArg (fun z:ℤ=>z%2) eq
        simp [Int.add_emod,Int.mul_emod,oo,oq] at md
        omega
      have st:2*advance q x=3*x+q:=by simp [advance,par];omega
      have xt:=congrArg (fun z=>3^ones w*z) st
      have sub : (2:ℤ)^w.length*y=3^ones w*advance q x+q*debt w:=by nlinarith only [eq,xt]
      simp [follow,par,ih (advance q x) sub,Nat.add_comm]

theorem verify {c : Code} (vc : Valid c) {q x y : ℤ} (oq : q%2=1)
    (eq : 2^c.len*y=3^c.odds*x+q*(c.debt:ℤ)) : follow q c.len x=(y,c.odds) :=by
  obtain ⟨w,wn,wo,wd⟩:=vc
  rw [wn,wo,wd] at eq
  simpa only [wn,wo] using signed w q x y oq eq
#print axioms verify
end CollatzConjecture.WalletGradeWordCheck
