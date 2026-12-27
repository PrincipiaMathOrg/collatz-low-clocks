import Collatz.Community.Ledger.WalletSuffixKernel
import Collatz.Community.Ledger.Lower16DoublePurchase
namespace CollatzConjecture.WalletSuffixRay
open Lower16DutyEndpoints (X b)
open WalletSuffixKernel (M next)
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 12000
def low (t : ℕ):=9*X t-7
def high (t : ℕ):=2187*X t-1777
def first (h : ℕ):=next 9 h
def depth (h : ℕ):=next 2187 (first h)
def Paid (t h : ℕ):=0<shortcutStep^[50+first h] (b t) ∧ 0<shortcutStep^[50+depth h] (9*b t-1) ∧
  M*shortcutStep^[50+first h] (b t)<b t ∧ M*shortcutStep^[50+depth h] (9*b t-1)<b t

private theorem shiftX (s z : ℕ) : X (s+z)=X s+3^39*z :=by unfold X;ring
private theorem rayLow (s h m n : ℕ) : low (s+2^h*m*n)=low s+2^h*(9*3^39*m)*n :=by
  unfold low;rw [shiftX,Nat.mul_add,show 9*(3^39*(2^h*m*n))=2^h*(9*3^39*m)*n by ring]
  have l : 7≤9*X s :=by unfold X;omega
  omega
private theorem rayHigh (s h m n : ℕ) : high (s+2^h*m*n)=high s+2^h*(2187*3^39*m)*n :=by
  unfold high;rw [shiftX,Nat.mul_add,show 2187*(3^39*(2^h*m*n))=2^h*(2187*3^39*m)*n by ring]
  have l : 1777≤2187*X s :=by unfold X;omega
  omega
private theorem budgetLow (t : ℕ) : 1328*(low t+1)≤9*b t :=by
  have l:= (Lower16DutyCutoff.range t).1
  have p : 7≤9*X t :=by unfold X;omega
  unfold low;omega
private theorem budgetHigh (t : ℕ) : 1328*(high t+1)≤2187*b t :=by
  have l:=(Lower16DutyCutoff.range t).1
  have p : 1777≤2187*X t :=by unfold X;omega
  unfold high;omega
private theorem step_pos (n : ℕ) (p : 0<n) : 0<shortcutStep n :=by
  unfold shortcutStep;split_ifs with e
  · obtain ⟨k,h⟩:=e;omega
  · omega
private theorem positive {a : ℕ} (p : 0<a) (h : ℕ) : 0<shortcutStep^[h] a :=by
  induction h with
  | zero =>simpa using p
  | succ h ih =>rw [Function.iterate_succ_apply'];exact step_pos _ ih

theorem times (h : ℕ) : h≤first h ∧ first h≤depth h :=
  ⟨WalletSuffixKernel.monotime (by decide +kernel : 1328≤9*M) h,
    WalletSuffixKernel.monotime (by decide +kernel : 1328≤2187*M) _⟩
theorem wallet {t h A E x y : ℕ} (ha : first h=h+A) (he : depth h=first h+E)
    (lx : shortcutStep^[h] (low t)=2^A*x) (uy : shortcutStep^[first h] (high t)=2^E*y) : Paid t h :=by
  have bpos : 0<b t :=by have:=Lower16DutyEndpoints.large t;omega
  have L:=WalletSuffixKernel.affordable bpos (budgetLow t) ha lx
  have U:=WalletSuffixKernel.affordable bpos (budgetHigh t) he uy
  have l : shortcutStep^[50+first h] (b t)=x :=by
    rw [show 50+first h=A+(h+50) by omega,Function.iterate_add_apply (m:=A) (n:=h+50),
      Function.iterate_add_apply (m:=h) (n:=50),Lower16DutyEndpoints.lower]
    change shortcutStep^[A] (shortcutStep^[h] (low t))=x
    rw [lx,Lower16DoublePurchase.halves]
  have u : shortcutStep^[50+depth h] (9*b t-1)=y :=by
    rw [show 50+depth h=E+(first h+50) by omega,Function.iterate_add_apply (m:=E) (n:=first h+50),
      Function.iterate_add_apply (m:=first h) (n:=50),Lower16DutyEndpoints.upper]
    change shortcutStep^[E] (shortcutStep^[first h] (high t))=y
    rw [uy,Lower16DoublePurchase.halves]
  exact ⟨positive bpos _,positive (by omega : 0<9*b t-1) _,l ▸ L,u ▸ U⟩

theorem every (h seed m : ℕ) (odd : Odd m) : ∃ off<2^(depth h-h),∀ n,
    Paid (seed+2^h*m*(off+2^(depth h-h)*n)) h :=by
  let A:=first h-h
  let E:=depth h-first h
  have ts:=times h
  have ha : first h=h+A :=by dsimp [A];omega
  have he : depth h=first h+E :=by dsimp [E];omega
  have endpow : 2^(depth h-h)=2^A*2^E :=by rw [←pow_add];congr 1;omega
  have ol : Odd (9*3^39*m):=(show Odd (9*3^39:ℕ) by decide +kernel).mul odd
  have ou : Odd (2187*3^39*m):=(show Odd (2187*3^39:ℕ) by decide +kernel).mul odd
  obtain ⟨v,vp,left⟩:=WalletSuffixKernel.force (low seed) (9*3^39*m) h A ol
  let s:=seed+2^h*m*v
  obtain ⟨w,wp,right⟩:=WalletSuffixKernel.force (high s) (2187*3^39*m) (first h) E ou
  refine ⟨v+2^A*w,?_,?_⟩
  · rw [endpow]
    have le:=Nat.mul_le_mul_left (2^A) (show w+1≤2^E by omega)
    rw [Nat.mul_add,Nat.mul_one] at le;omega
  intro n
  let t:=seed+2^h*m*((v+2^A*w)+2^(depth h-h)*n)
  let j:=w+2^E*n
  have tLow : t=seed+2^h*m*(v+2^A*j) :=by dsimp [t,j];rw [endpow];ring
  have tHigh : t=s+2^(first h)*m*(w+2^E*n) :=by dsimp [s,t];rw [ha,pow_add,endpow];ring
  obtain ⟨x,lx⟩:=left j
  obtain ⟨y,uy⟩:=right n
  apply wallet (t:=t) ha he
  · rw [tLow,rayLow];exact lx
  · rw [tHigh,rayHigh];exact uy
theorem initial : first 0=2124 ∧ depth 0=5499 :=by decide +kernel
theorem twentieth : first 20=2156 ∧ depth 20=5549 :=by decide +kernel
#print axioms every
#print axioms initial
end CollatzConjecture.WalletSuffixRay
