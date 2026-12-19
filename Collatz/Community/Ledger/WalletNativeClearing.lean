import Collatz.Community.Ledger.WalletDebtZero
import Collatz.Community.Ledger.WalletAfterClearing
namespace CollatzConjecture.WalletNativeClearing
open WalletMatchedCycles (follow advance)
open WalletInverseDebt (ones debt)

private theorem even_prefix (q A : ℤ) {m : ℤ} (B : ℕ)
    (nz : m≠0) (mn : -((2:ℤ)^B) < m) (mx : m < (2:ℤ)^B) :
    ∃ (i : ℕ) (w : ℤ), i<B ∧ w%2=1 ∧ m=2^i*w ∧ follow q i (A*m)=(A*w,0) := by
  induction B generalizing m with
  | zero =>norm_num at mn mx;omega
  | succ B ih =>
    by_cases ev : m%2=0
    · let v:=m/2
      have eq:m=2*v:=by dsimp [v];omega
      rw [pow_succ] at mn mx
      obtain ⟨i,w,hi,hw,he,hf⟩:=ih (m:=v) (by omega) (by omega) (by omega)
      refine ⟨i+1,w,by omega,hw,?_,?_⟩
      · calc m=2*v:=eq
             _=2^(i+1)*w:=by rw [he,pow_succ];ring
      · have shape:A*m=2*(A*v):=by rw [eq];ring
        simp only [follow,shape,Int.mul_emod_right,ite_true,Nat.zero_add,advance,
          Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0),hf]
    · exact ⟨0,m,by omega,by omega,by simp,by rfl⟩

private theorem signed_affine {q : ℤ} (qodd : q%2=1) (j : ℕ) (x : ℤ) :
    ∃ w, ones w=(follow q j x).2 ∧
       2^j*(follow q j x).1=3^ones w*x+q*(debt w:ℤ) := by
  induction j generalizing x with
  | zero => exact ⟨[],rfl,by simp [follow,ones,debt]⟩
  | succ j ih =>
    obtain ⟨w,wo,af⟩:=ih (advance q x)
    by_cases ev : x%2=0
    · refine ⟨false::w,by simp [ones,follow,ev,wo],?_⟩
      have step:2*advance q x=x:=by simp [advance,ev];omega
      simp only [follow,ones,debt,Bool.false_eq_true,ite_false,Nat.add_zero,
        Int.natCast_add,Int.natCast_mul,pow_succ]
      have hh:=congrArg (fun n=>3^(ones w)*n) step
      norm_num only [Nat.cast_ofNat] at *
      nlinarith only [af,hh]
    · refine ⟨true::w,by simp [ones,follow,ev,wo,Nat.add_comm],?_⟩
      have step:2*advance q x=3*x+q:=by simp [advance,ev];omega
      simp only [follow,ones,debt,ite_true,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,pow_succ]
      have hh:=congrArg (fun n=>3^(ones w)*n) step
      norm_num only [Nat.cast_ofNat] at *
      nlinarith only [af,hh]

theorem nonzero {l h : ℕ} (large : 2≤l) (hit : (follow (3^l) h (1-3^l)).2=l) :
    (follow (3^l) h (1-3^l)).1≠0 := by
  have odd: (3:ℤ)^l%2=1:= Int.odd_iff.mp (Odd.pow (by decide : Odd (3:ℤ)))
  obtain ⟨w,wo,af⟩:=signed_affine odd h (1-3^l)
  rw [hit] at wo
  intro zero
  rw [zero,wo,mul_zero] at af
  have nz : (3:ℤ)^l≠0:=by positivity
  have div : (3:ℤ)^l*(1-3^l+debt w)=0:=by linear_combination -af
  have x:1+(debt w:ℤ)=3^l:=by have:=((mul_eq_zero.mp div).resolve_left nz);omega
  have nn : 1+debt w=3^ones w:=by rw [wo];exact_mod_cast x
  have:=WalletZeroSuffixDebt.only_one w nn
  omega

#print axioms nonzero
private theorem stages (B : ℕ) (f : ℕ) (A m : ℤ) (Aodd : A%2=1)
    (large : (3:ℤ)^f < 2^B) (lo : -((3:ℤ)^f) < m) (hi : m < (2:ℤ)^B)
    (unit : f>0 → m%3≠0) :
    ∃ h n, h≤B*f ∧ 0≤n ∧ n<(2:ℤ)^B ∧
      follow (A*3^f) h (A*m)=(A*3^f*n,f) := by
  induction f generalizing A m with
  | zero => refine ⟨0,m,by simp,?_,hi,by simp [follow]⟩;norm_num at lo;omega
  | succ f ih =>
    have mp : m%3≠0:=unit (by omega)
    have nz : m≠0:=by intro e;rw [e] at mp;norm_num at mp
    have P : 0<(3:ℤ)^f:=by positivity
    have posB : 0<(2:ℤ)^B:=by positivity
    have low : -(2:ℤ)^B < m :=by omega
    obtain ⟨i,w,ilen,wo,me,first⟩:= even_prefix (A*3^(f+1)) A B nz low hi
    have scale : (1:ℤ)≤2^i := by
      have p : (0:ℤ)<2^i := by positivity
      omega
    have small : -((3:ℤ)^(f+1)) < w ∧ w<(2:ℤ)^B :=by
      by_cases wp:0≤w
      · have bb:=mul_le_mul_of_nonneg_right scale wp
        constructor <;> nlinarith only [bb,wp,hi,me,P,pow_succ (3:ℤ) f]
      · have bb:=mul_le_mul_of_nonpos_right scale (le_of_not_ge wp)
        constructor <;> nlinarith only [bb,wp,lo,me,posB]
    have wunit : w%3≠0 :=by
      intro no
      rw [me,Int.mul_emod,no,mul_zero,Int.zero_emod] at mp
      exact mp rfl
    let N:=(w+3^f)/2
    have po : (3:ℤ)^f%2=1:= Int.odd_iff.mp (Odd.pow (by decide : Odd (3:ℤ)))
    have two : 2*N=w+3^f:=by dsimp [N];omega
    rw [pow_succ] at large lo
    have nunit : f>0 → N%3≠0:=by
      rintro pf no
      obtain ⟨g,eg⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
      rw [eg,pow_succ] at two
      omega
    have nlo : -(3:ℤ)^f<N:=by rw [pow_succ] at small;omega
    have nhi : N<(2:ℤ)^B:=by omega
    have Ao : (A*3)%2=1:=by rw [Int.mul_emod,Aodd];decide
    obtain ⟨h,n,hh,nn,nh,last⟩:=ih (A*3) N Ao (by omega) nlo nhi nunit
    have denom : (A*3)*3^f=A*3^(f+1):=by ring
    rw [denom] at last
    have parity : (A*w)%2=1:=by rw [Int.mul_emod,Aodd,wo];decide
    have step : advance (A*3^(f+1)) (A*w)=(A*3)*N :=by
      unfold advance;rw [parity,if_neg (by decide)]
      have id:3*(A*w)+A*3^(f+1)=2*((A*3)*N):= by
        rw [pow_succ];linear_combination -3*A*two
      rw [id,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0)]
    refine ⟨i+(h+1),n,?_,nn,nh,?_⟩
    · rw [Nat.mul_succ];omega
    · rw [WalletMatchedReturn.add,first]
      simp [follow,parity,step,last,Nat.add_comm]

theorem clears {l : ℕ} (lp : 2≤l) :
    ∃ (h n : ℕ), h≤2*l*l ∧ 0<n ∧ n<2^(2*l) ∧
        follow (3^l) h (1-3^l)=((3:ℤ)^l*n,l) := by
  have order : (3:ℤ)^l<2^(2*l):=by
    rw [pow_mul];exact pow_lt_pow_left₀ (by decide : (3:ℤ)<2^2) (by decide) (by omega)
  have P : 0<(3:ℤ)^l:=by positivity
  have un : (1-(3:ℤ)^l)%3≠0:=by
    obtain ⟨k,e⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : l≠0)
    rw [e,pow_succ];omega
  obtain ⟨h,n,hh,nn,hn,f⟩:=stages (2*l) l 1 (1-3^l) (by decide) order (by omega) (by omega) (fun _=>un)
  simp only [one_mul] at f
  have neq := nonzero lp (by rw [f])
  rw [f] at neq
  have npos : 0<n:=by
    by_contra! nneg
    have z:n=0:=by omega
    simp [z] at neq
  refine ⟨h,n.toNat,hh,by omega,?_,?_⟩
  · exact_mod_cast (show (n.toNat:ℤ)<(2:ℤ)^(2*l) by omega)
  · simpa [max_eq_left nn] using f
#print axioms clears

theorem necessary_grade {l d e a b : ℕ} (lp : 2≤l) (steps : a≤e)
    (repair : l+a=(follow (3^l) d (1-3^l)).2+b) :
    d≤2*l*(l+1)+2*e := by
  obtain ⟨h,n,hh,np,nh,fc⟩:=clears lp
  by_cases long : h≤d
  · have split := WalletMatchedReturn.add (3^l) (1-3^l) h (d-h)
    rw [Nat.add_sub_of_le long,fc] at split
    have labels:=WalletInverseDebt.labels (q:=3^l) (Odd.pow (by decide : Odd 3)) n (d-h)
    push_cast at labels
    rw [split] at repair
    change l+a=(l+(follow (3^l) (d-h) (3^l*↑n)).2)+b at repair
    rw [labels] at repair
    have size : n<2^(2*l+1):=lt_of_lt_of_le nh (Nat.pow_le_pow_right (by decide) (by omega))
    have cut := WalletAfterClearing.menu (d:=d) (h:=h) np size repair steps
    rw [Nat.mul_succ];omega
  · rw [Nat.mul_succ];omega
#print axioms necessary_grade
end CollatzConjecture.WalletNativeClearing
