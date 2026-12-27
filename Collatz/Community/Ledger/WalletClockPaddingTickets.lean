import Collatz.Community.Ledger.WalletUniformScale
import Collatz.Community.Ledger.WalletClockPaddingCore
namespace CollatzConjecture.WalletClockPaddingTickets
open WalletScaledReceipts (Ticket B A)
open WalletClockPaddingCore (T)
open private r0_up r1_up r2_up from Collatz.Community.Ledger.WalletScaledReceipts

structure Data (r : Ticket) where
  e : ℕ
  M : ℕ
  δ : ℕ
  phase : ℕ
  H : ℕ
  c : ℕ
  d : ℕ
  q : ℕ
  es : e≤200
  qs : q≤200
  step : r.bs=9*2^e
  small : 0<r.b0 ∧ r.b0<2^200
  c0 : c=1 ∨ c=2
  d0 : d=1 ∨ d=2
  c200 : T^[200] r.b0=c
  d200 : T^[200] (9*r.b0-1)=d
  slope_c : shortcutSlope 200 r.b0*9=3^M
  slope_d : shortcutSlope 200 (9*r.b0-1)*81=3^(M+δ)
  phase_c : T^[H] (c+3^phase)=1
  phase_d : T^[H] (d+3^(phase+δ))=2
  contact : ∀ t,T^[q] (9*B r t-1)=T^[q+6] (9*A r t-1)
set_option maxRecDepth 16000 in
private def data0 : Data WalletScaledReceipts.r0 :=
  ⟨42,99,8,1,50,2,1,27,by decide,by decide,by decide,by decide,by decide,by decide,
   by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
   by decide +kernel,by decide +kernel,r0_up⟩
set_option maxRecDepth 16000 in
private def data1 : Data WalletScaledReceipts.r1 :=
  ⟨59,100,3,2,15,1,2,39,by decide,by decide,by decide,by decide,by decide,by decide,
   by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
   by decide +kernel,by decide +kernel,r1_up⟩
set_option maxRecDepth 16000 in
private def data2 : Data WalletScaledReceipts.r2 :=
  ⟨66,101,2,1,12,2,1,50,by decide,by decide,by decide,by decide,by decide,by decide,
   by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
   by decide +kernel,by decide +kernel,r2_up⟩

theorem data {r : Ticket} (mem : r∈WalletScaledReceipts.book) : Nonempty (Data r) :=by
  simp [WalletScaledReceipts.book] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨data0⟩
  · exact ⟨data1⟩
  · exact ⟨data2⟩

private theorem coarse (r : Ticket) (pr : Data r) (k : ℕ) :
    let n:=200+2*k
    let t:=2^(n-pr.e)
    B r t=r.b0+9*2^n ∧ (B r t).log2<n+4 ∧ (A r t).log2<n+10 :=by
  intro n t
  have de : pr.e+(n-pr.e)=n :=by have:=pr.es;dsimp [n];omega
  have shape : B r t=r.b0+9*2^n :=by
    unfold B
    rw [pr.step,Nat.mul_assoc,show 2^pr.e*t=2^n by dsimp [t];rw [←pow_add,de]]
  have big : r.b0<2^n :=pr.small.2.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [n];omega))
  have size : B r t<2^(n+4) :=by rw [shape,show 2^(n+4)=16*2^n by rw [pow_add];ring];omega
  have pos : 0<B r t :=by rw [shape];positivity
  refine ⟨shape,(Nat.log2_lt pos.ne').mpr size,(Nat.log2_lt (by unfold A;positivity : A r t≠0)).mpr ?_⟩
  unfold A
  rw [show n+10=(n+4)+6 by omega,pow_add]
  norm_num;omega

private theorem donor_at {r : Ticket} (pr : Data r) (t R : ℕ) (le : pr.q≤R)
    (apart : T^[R] (B r t)≠T^[R] (9*B r t-1)) :
    T^[R+6] (A r t)≠T^[R+6] (9*A r t-1) :=by
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le le
  intro eq
  apply apart
  have left : T^[pr.q+z+6] (A r t)=T^[pr.q+z] (B r t) :=by
    rw [Function.iterate_add_apply (m:=pr.q+z) (n:=6),show T^[6] (A r t)=B r t from WalletUniformScale.lower _]
  rw [left] at eq
  rw [show pr.q+z+6=z+(pr.q+6) by omega,
      Function.iterate_add_apply (m:=z) (n:=pr.q+6),←pr.contact] at eq
  rw [←Function.iterate_add_apply,Nat.add_comm z pr.q] at eq
  exact eq

theorem wall {r : Ticket} (mem : r∈WalletScaledReceipts.book) (L H : ℕ) :
    ∃ t,H≤t ∧
    (∀ j≤(B r t).log2+L,T^[j] (B r t)≠T^[j] (9*B r t-1)) ∧
    (∀ j≤(A r t).log2+L,T^[j] (A r t)≠T^[j] (9*A r t-1)) :=by
  obtain ⟨pr⟩:=data mem
  let D:=2*(L+4)+pr.H
  obtain ⟨k,kh,w,p⟩:=WalletClockPaddingCore.phase pr.M pr.phase D H
  let n:=200+2*k
  let t:=2^(n-pr.e)
  have kt : k≤t :=by
    apply (show k≤n-pr.e by have:=pr.es;dsimp [n];omega).trans
    exact (Nat.lt_two_pow_self).le
  obtain ⟨sb,lb,la⟩:=coarse r pr k
  change B r t=r.b0+9*2^n at sb
  change (B r t).log2<n+4 at lb
  change (A r t).log2<n+10 at la
  have upperform : 9*B r t-1=(9*r.b0-1)+81*2^n :=by
    rw [sb];have:=pr.small.1;omega
  have lo : T^[n] (B r t)=pr.c+3^(pr.M+k) :=by
    rw [sb];exact WalletClockPaddingCore.anchor _ _ _ _ pr.c0 pr.c200 pr.slope_c k
  have hi : T^[n] (9*B r t-1)=pr.d+3^(pr.M+k+pr.δ) :=by
    rw [upperform,show pr.M+k+pr.δ=pr.M+pr.δ+k by omega]
    exact WalletClockPaddingCore.anchor _ _ _ _ pr.d0 pr.d200 pr.slope_d k
  have base : T^[D] (pr.c+3^pr.phase)%2≠T^[D] (pr.d+3^(pr.phase+pr.δ))%2 :=by
    dsimp [D]
    rw [Function.iterate_add_apply,Function.iterate_add_apply,pr.phase_c,pr.phase_d,
      WalletClockPaddingCore.cycle 1 (Or.inl rfl),WalletClockPaddingCore.cycle 2 (Or.inr rfl)]
    decide
  have apart : T^[D+n] (B r t)≠T^[D+n] (9*B r t-1) :=by
    simp only [Function.iterate_add_apply (m:=D) (n:=n),lo,hi]
    exact WalletClockPaddingCore.separate _ _ _ _ _ _ _ p base
  have qbound : pr.q≤D+n :=by have:=pr.qs;dsimp [n];omega
  have da:=donor_at pr t (D+n) qbound apart
  refine ⟨t,kh.trans kt,fun j hj=>WalletClockPaddingCore.persist apart j ?_,
    fun j hj=>WalletClockPaddingCore.persist da j ?_⟩ <;> dsimp [D] <;> omega

#print axioms data
#print axioms wall
end CollatzConjecture.WalletClockPaddingTickets
