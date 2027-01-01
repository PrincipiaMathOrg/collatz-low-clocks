import Collatz.Community.Ledger.WalletWholeCalledExit
namespace CollatzConjecture.WalletSignedNativeKernel
local notation "T" => shortcutStep
def f (x : ℤ) : ℤ :=if x%2=0 then x/2 else (3*x+1)/2
def g (x : ℤ) : ℕ :=if x%2=0 then 1 else 3
def mu : ℕ→ℤ→ℕ
  | 0,_=>1
  | k+1,x=>mu k (f x)*g x

theorem odd (i : ℕ) (s : ℤ) : Odd (mu i s) :=by
  induction i generalizing s with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    apply (ih (f s)).mul
    unfold g;split <;> decide

private theorem once (x n : ℤ) : f (x+2*n)=f x+g x*n :=by
  have e:(x+2*n)%2=x%2 :=by omega
  simp only [f,g,e];split <;> push_cast <;> omega

theorem lift (i : ℕ) (s u : ℤ) :
    f^[i] (s+2^i*u)=f^[i] s+(mu i s:ℤ)*u :=by
  induction i generalizing s u with
  | zero => simp [mu]
  | succ k ih =>
    rw [show s+2^(k+1)*u=s+2*(2^k*u) by rw [pow_succ];ring,
      Function.iterate_succ_apply,once,Function.iterate_succ_apply]
    rw [show (g s:ℤ)*(2^k*u)=2^k*((g s:ℤ)*u) by ring,ih]
    simp [mu,mul_assoc]

private theorem cast_step (n : ℕ) : (T n:ℤ)=f n :=by
  unfold shortcutStep f
  by_cases e:n%2=0
  · have eq:(n:ℤ)%2=0 :=by exact_mod_cast e
    simp [e,eq,show Even n from Nat.even_iff.mpr e,Int.natCast_ediv]
  · have ne:(n:ℤ)%2≠0 :=by exact_mod_cast e
    simp [e,ne,show ¬Even n from fun ev=>e (Nat.even_iff.mp ev),Int.natCast_ediv]

theorem cast_iter (j n : ℕ) : (T^[j] n:ℤ)=f^[j] (n:ℤ) :=by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply,←cast_step,ih]

def Fits (s : ℤ) (P r d : ℕ) : Bool :=
  decide (r<2^d ∧ r%2=1 ∧
    f^[d] (s+(P:ℤ)*r)=f^[d] (s+r) ∧
    mu d (s+(P:ℤ)*r)*P=mu d (s+r))

theorem apply_fit {s : ℤ} {P r d x : ℕ} (hit : Fits s P r d=true) (rem : x%2^d=r) :
    f^[d] (s+(P:ℤ)*x)=f^[d] (s+x) :=by
  obtain ⟨_,_,val,k⟩:=of_decide_eq_true hit
  let z:=x/2^d
  have rep:x=r+2^d*z :=by dsimp [z];rw [←rem,Nat.mod_add_div]
  have eint:(x:ℤ)=r+2^d*(z:ℤ) :=by exact_mod_cast rep
  rw [eint,show s+(P:ℤ)*((r:ℤ)+2^d*z)=(s+(P:ℤ)*r)+2^d*((P:ℤ)*z) by ring,
    show s+((r:ℤ)+2^d*z)=(s+r)+2^d*z by ring,lift,lift,val]
  have mult:(mu d (s+(P:ℤ)*r):ℤ)*P=(mu d (s+r):ℤ) :=by exact_mod_cast k
  rw [←mul_assoc,mult]


theorem purchase {s : ℤ} {j u y n d r : ℕ}
    (raw : (y:ℤ)=s+2^(6+j)*(u:ℤ)) (recv : (n:ℤ)=f^[6] s+2^j*(u:ℤ))
    (hit : Fits (f^[j] (f^[6] s)) (mu 6 s) r d=true)
    (cell : (mu j (f^[6] s)*u)%(2^d)=r) :
    T^[d+j+6] y=T^[d+j] n :=by
  apply Int.ofNat_inj.mp
  rw [cast_iter,cast_iter,raw,recv,Function.iterate_add_apply f (d+j) 6]
  rw [show s+2^(6+j)*(u:ℤ)=s+2^6*(2^j*(u:ℤ)) by rw [pow_add];ring,lift]
  rw [show (mu 6 s:ℤ)*(2^j*(u:ℤ))=2^j*((mu 6 s:ℤ)*u) by ring]
  rw [Function.iterate_add_apply f d j,Function.iterate_add_apply f d j,lift,lift]
  have good:=apply_fit hit cell
  push_cast at good
  convert good using 2 <;> ring
#print axioms purchase
end CollatzConjecture.WalletSignedNativeKernel
