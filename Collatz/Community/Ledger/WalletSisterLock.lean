import Collatz.Community.Ledger.WalletCalledSisterCore
namespace CollatzConjecture.WalletSisterLock
open WalletWholeCalledExit (Y)
open WalletCalledSisterCore (Z L M)
open private short combine from Collatz.Community.Ledger.WalletSoleLockPurchases
local notation "T" => shortcutStep
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
private theorem clkl (k : ℕ) : T^[18] (11629323590768+33853318889472*k)=291061371152+847288609443*k :=by
  have p8:=short (a:=11629323590768) (s:=33853318889472) (j:=8) (b:=1226530222465) (z:=3570467226624) (by decide +kernel)
  have p16:=short (a:=1226530222465) (s:=3570467226624) (j:=8) (b:=1164245484608) (z:=3389154437772) (by decide +kernel)
  have p18:=short (a:=1164245484608) (s:=3389154437772) (j:=2) (b:=291061371152) (z:=847288609443) (by decide +kernel)
  exact (combine (combine p8 p16) p18) k
private theorem clkm (k : ℕ) : T^[18] (941975210851946+2742118830047232*k)=7858657021078+22876792454961*k :=by
  have p8:=short (a:=941975210851946) (s:=2742118830047232) (j:=8) (b:=33116316006514) (z:=96402615118848) (by decide +kernel)
  have p16:=short (a:=33116316006514) (s:=96402615118848) (j:=8) (b:=10478209361437) (z:=30502389939948) (by decide +kernel)
  have p18:=short (a:=10478209361437) (s:=30502389939948) (j:=2) (b:=7858657021078) (z:=22876792454961) (by decide +kernel)
  exact (combine (combine p8 p16) p18) k
private theorem clky (k : ℕ) : T^[18] (228899976237023120+666334875701477376*k)=17186882905095394+50031545098999707*k :=by
  have p8:=short (a:=228899976237023120) (s:=666334875701477376) (j:=8) (b:=24141794368748534) (z:=70277506421640192) (by decide +kernel)
  have p16:=short (a:=24141794368748534) (s:=70277506421640192) (j:=8) (b:=22915843873460525) (z:=66708726798666276) (by decide +kernel)
  have p18:=short (a:=22915843873460525) (s:=66708726798666276) (j:=2) (b:=17186882905095394) (z:=50031545098999707) (by decide +kernel)
  exact (combine (combine p8 p16) p18) k
private theorem clkz (k : ℕ) : T^[18] (25433330693002508+74037208411275264*k)=5728960968365123+16677181699666569*k :=by
  have p8:=short (a:=25433330693002508) (s:=74037208411275264) (j:=8) (b:=2682421596527609) (z:=7808611824626688) (by decide +kernel)
  have p16:=short (a:=2682421596527609) (s:=7808611824626688) (j:=8) (b:=2546204874828943) (z:=7412080755407364) (by decide +kernel)
  have p18:=short (a:=2546204874828943) (s:=7412080755407364) (j:=2) (b:=5728960968365123) (z:=16677181699666569) (by decide +kernel)
  exact (combine (combine p8 p16) p18) k

private theorem base (v u : ℕ) (lift : Y v+112=3*262144*u) :
    T^[18] (L v)=1+u ∧ T^[18] (M v)=1+27*u ∧
    T^[18] (Y v)=3*19683*u-5 ∧ T^[18] (Z v)=19683*u-10 :=by
  let k:=v/262144
  have rep : v=90051+262144*k :=by unfold Y at lift;dsimp [k];omega
  have e : u=291061371151+847288609443*k :=by unfold Y at lift;omega
  have eql : L v=11629323590768+33853318889472*k :=by unfold L;omega
  have eqm : M v=941975210851946+2742118830047232*k :=by unfold M;omega
  have eqy : Y v=228899976237023120+666334875701477376*k :=by unfold Y;omega
  have eqz : Z v=25433330693002508+74037208411275264*k :=by unfold Z;omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [eql];have w:=clkl k;omega
  · rw [eqm];have w:=clkm k;omega
  · rw [eqy];have w:=clky k;omega
  · rw [eqz];have w:=clkz k;omega

private theorem plus (x : ℕ) : T^[6] (1+64*x)=1+27*x :=
  short (a:=1) (s:=64) (j:=6) (b:=1) (z:=27) (by decide +kernel) x
private theorem minus5 {x : ℕ} (hx : 0<x) : T^[6] (64*x-5)=81*x-5 :=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [show 64*(k+1)-5=59+64*k by omega,show 81*(k+1)-5=76+81*k by omega]
  exact short (a:=59) (s:=64) (j:=6) (b:=76) (z:=81) (by decide +kernel) k
private theorem minus10 {x : ℕ} (hx : 0<x) : T^[6] (64*x-10)=81*x-10 :=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [show 64*(k+1)-10=54+64*k by omega,show 81*(k+1)-10=71+81*k by omega]
  exact short (a:=54) (s:=64) (j:=6) (b:=71) (z:=81) (by decide +kernel) k

theorem positions (t v u : ℕ) (lift : Y v+112=3*2^(18+6*t)*u) :
    T^[18+6*t] (L v)=1+27^t*u ∧ T^[18+6*t] (M v)=1+27*(27^t*u) ∧
    T^[18+6*t] (Y v)=3*(19683*(81^t*u))-5 ∧ T^[18+6*t] (Z v)=19683*(81^t*u)-10 :=by
  induction t generalizing u with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero,pow_zero,Nat.one_mul,Nat.mul_assoc] using base v u lift
  | succ t ih =>
    have h : 18+6*(t+1)=(18+6*t)+6 :=by omega
    have p : 2^(18+6*(t+1))=2^(18+6*t)*64 :=by rw [h,pow_add];rfl
    have up : 0<u :=by
      by_contra! z
      have : u=0 :=by omega
      rw [this,Nat.mul_zero] at lift
      omega
    have ⟨l,m,y,z⟩:=ih (64*u) (by rw [p] at lift;convert lift using 1 <;> ring)
    rw [show 18+6*(t+1)=6+(18+6*t) by omega]
    simp only [Function.iterate_add_apply,l,m,y,z,pow_succ]
    have a:=plus (27^t*u)
    have b:=plus (27*(27^t*u))
    have c:=minus5 (x:=3*(19683*(81^t*u))) (by positivity)
    have d:=minus10 (x:=19683*(81^t*u)) (by positivity)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using And.intro a (And.intro b (And.intro c d))
#print axioms positions
end CollatzConjecture.WalletSisterLock
