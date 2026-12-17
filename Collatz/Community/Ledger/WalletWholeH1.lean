import Collatz.Community.Ledger.WalletSuffixKernel
import Collatz.Community.Ledger.Lower16DoublePurchase
import Collatz.Community.Ledger.OriginalEveryH1Clock
namespace CollatzConjecture.WalletWholeH1
def b (t : ℕ):=82+576*t
open WalletSuffixKernel (M next)
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 12000
def low (t : ℕ):=107+729*t
def high (t : ℕ):=935+6561*t
def first (h : ℕ):=next 1750 h
def depth (h : ℕ):=next 15159 (first h)
def Paid (t h : ℕ):=0<shortcutStep^[6+first h] (b t) ∧ 0<shortcutStep^[6+depth h] (9*b t-1) ∧
  M*shortcutStep^[6+first h] (b t)<b t ∧ M*shortcutStep^[6+depth h] (9*b t-1)<b t


private theorem rayLow (s h m n : ℕ) : low (s+2^h*m*n)=low s+2^h*(729*m)*n :=by unfold low;ring
private theorem rayHigh (s h m n : ℕ) : high (s+2^h*m*n)=high s+2^h*(6561*m)*n :=by unfold high;ring
private theorem budgetLow (t : ℕ) : 1328*(low t+1)≤1750*b t :=by unfold low b;omega
private theorem budgetHigh (t : ℕ) : 1328*(high t+1)≤15159*b t :=by unfold high b;omega
private theorem baseSix (t : ℕ) : shortcutStep^[6] (b t)=low t ∧ shortcutStep^[6] (9*b t-1)=high t :=OriginalEveryH1Clock.six t
private theorem step_pos (n : ℕ) (p : 0<n) : 0<shortcutStep n :=by
  unfold shortcutStep;split_ifs with e
  · obtain ⟨k,h⟩:=e;omega
  · omega
private theorem positive {a : ℕ} (p : 0<a) (h : ℕ) : 0<shortcutStep^[h] a :=by
  induction h with
  | zero =>simpa using p
  | succ h ih =>rw [Function.iterate_succ_apply'];exact step_pos _ ih

theorem times (h : ℕ) : h≤first h ∧ first h≤depth h :=
  ⟨WalletSuffixKernel.monotime (by decide +kernel : 1328≤1750*M) h,
    WalletSuffixKernel.monotime (by decide +kernel : 1328≤15159*M) _⟩
theorem wallet {t h A E x y : ℕ} (ha : first h=h+A) (he : depth h=first h+E)
    (lx : shortcutStep^[h] (low t)=2^A*x) (uy : shortcutStep^[first h] (high t)=2^E*y) : Paid t h :=by
  have bpos : 0<b t :=by unfold b;omega
  have L:=WalletSuffixKernel.affordable bpos (budgetLow t) ha lx
  have U:=WalletSuffixKernel.affordable bpos (budgetHigh t) he uy
  have l : shortcutStep^[6+first h] (b t)=x :=by
    rw [show 6+first h=A+(h+6) by omega,Function.iterate_add_apply (m:=A) (n:=h+6),
      Function.iterate_add_apply (m:=h) (n:=6),(baseSix t).1]
    rw [lx,Lower16DoublePurchase.halves]
  have u : shortcutStep^[6+depth h] (9*b t-1)=y :=by
    rw [show 6+depth h=E+(first h+6) by omega,Function.iterate_add_apply (m:=E) (n:=first h+6),
      Function.iterate_add_apply (m:=first h) (n:=6),(baseSix t).2]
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
  have ol : Odd (729*m):=(show Odd (729:ℕ) by decide +kernel).mul odd
  have ou : Odd (6561*m):=(show Odd (6561:ℕ) by decide +kernel).mul odd
  obtain ⟨v,vp,left⟩:=WalletSuffixKernel.force (low seed) (729*m) h A ol
  let s:=seed+2^h*m*v
  obtain ⟨w,wp,right⟩:=WalletSuffixKernel.force (high s) (6561*m) (first h) E ou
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
theorem initial : first 0=2132 ∧ depth 0=5514 :=by decide +kernel
#print axioms every
#print axioms initial
end CollatzConjecture.WalletWholeH1
