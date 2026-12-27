import Collatz.Community.Ledger.WalletFifteenGap
namespace CollatzConjecture.WalletClockPaddingCore
abbrev T := shortcutStep

theorem repeat2 (c : ℕ) (hc : c=1 ∨ c=2) (k x : ℕ) :
    T^[2*k] (c+2^(2*k)*x)=c+3^k*x :=by
  have block (u : ℕ) : T^[2] (c+4*u)=c+3*u :=by
    rcases hc with rfl|rfl <;> rw [show (4:ℕ)=2^2 by decide,shortcutIterate_add_pow]
    · rfl
    · rfl
  induction k generalizing x with
  | zero=>simp
  | succ k ih=>
    rw [show 2*(k+1)=2*k+2 by omega,Function.iterate_add_apply]
    rw [show 2^(2*k+2)*x=4*(2^(2*k)*x) by rw [pow_add];ring,block]
    rw [show 3*(2^(2*k)*x)=2^(2*k)*(3*x) by ring,ih,pow_succ,Nat.mul_assoc]

theorem anchor (z f c M : ℕ) (hc : c=1 ∨ c=2) (h : T^[200] z=c)
    (s : shortcutSlope 200 z*f=3^M) (k : ℕ) :
    T^[200+2*k] (z+f*2^(200+2*k))=c+3^(M+k) :=by
  rw [Nat.add_comm 200 (2*k),Function.iterate_add_apply]
  rw [show f*2^(2*k+200)=2^200*(2^(2*k)*f) by rw [pow_add];ring,shortcutIterate_add_pow,h]
  rw [show shortcutSlope 200 z*(2^(2*k)*f)=2^(2*k)*3^M by rw [←s];ring,repeat2 c hc]
  rw [pow_add,Nat.mul_comm (3^M)]

private theorem periodic (E : ℕ) : ∃ w,3^(2^E)=1+2^(E+1)*w :=by
  induction E with
  | zero=>exact ⟨1,by decide⟩
  | succ E ih=>
    obtain ⟨w,eq⟩:=ih
    refine ⟨w+2^E*w^2,?_⟩
    rw [pow_succ 2 E,pow_mul,eq,pow_succ 2 (E+1),pow_succ 2 E]
    ring
private theorem powers (M v j : ℕ) : ∃ w,(1+M*v)^j=1+M*w :=by
  induction j with
  | zero=>exact ⟨0,by simp⟩
  | succ j ih=>
    obtain ⟨w,e⟩:=ih
    exact ⟨w+v+M*v*w,by rw [pow_succ,e];ring⟩

theorem phase (M r D H : ℕ) : ∃ k,H≤k ∧ ∃ w,3^(M+k)=3^r+2^(D+1)*w :=by
  let p:=2^D
  have pp : 0<p :=Nat.two_pow_pos _
  let k:=r+(p-1)*M+p*H
  have sh : M+k=r+p*(M+H) :=by
    have add : p-1+1=p :=by omega
    dsimp [k]
    have mul:=congrArg (fun z : ℕ=>z*M) add
    change (p-1+1)*M=p*M at mul
    rw [Nat.add_mul,one_mul] at mul
    rw [Nat.mul_add];omega
  obtain ⟨v,ev⟩:=periodic D
  obtain ⟨w,ew⟩:=powers (2^(D+1)) v (M+H)
  refine ⟨k,by dsimp [k];have:=Nat.le_mul_of_pos_left H pp;omega,3^r*w,?_⟩
  rw [sh,pow_add,pow_mul,show p=2^D from rfl,ev,ew];ring

private theorem parity (D x w : ℕ) : T^[D] (x+2^(D+1)*w)%2=T^[D] x%2 :=by
  rw [pow_succ,Nat.mul_assoc,shortcutIterate_add_pow]
  rw [show shortcutSlope D x*(2*w)=2*(shortcutSlope D x*w) by ring,Nat.add_mul_mod_self_left]
theorem separate (D c d r δ m w : ℕ)
    (phase : 3^m=3^r+2^(D+1)*w)
    (base : T^[D] (c+3^r)%2 ≠ T^[D] (d+3^(r+δ))%2) :
    T^[D] (c+3^m)≠T^[D] (d+3^(m+δ)) :=by
  intro eq
  apply base
  have z:=congrArg (fun x:ℕ=>x%2) eq
  rw [pow_add,phase,show c+(3^r+2^(D+1)*w)=(c+3^r)+2^(D+1)*w by ring,
    show d+(3^r+2^(D+1)*w)*3^δ=(d+3^(r+δ))+2^(D+1)*(w*3^δ) by rw [pow_add];ring,
    parity,parity] at z
  exact z

theorem cycle (c : ℕ) (h : c=1 ∨ c=2) (k : ℕ) : T^[2*k] c=c :=by
  simpa using repeat2 c h k 0

theorem persist {x y p : ℕ} (h : T^[p] x≠T^[p] y) (j : ℕ) (hj : j≤p) :
    T^[j] x≠T^[j] y :=by
  intro e
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hj
  apply h;rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,e]

#print axioms anchor
#print axioms phase
#print axioms separate
end CollatzConjecture.WalletClockPaddingCore
