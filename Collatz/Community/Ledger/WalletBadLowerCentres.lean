import Collatz.Community.Ledger.WalletDebtZero
import Collatz.Community.Ledger.WalletScaledSignedLift
namespace CollatzConjecture.WalletBadLowerCentres
open WalletMatchedCycles (advance follow)
local notation "T" => shortcutStep

private theorem step {q n : ℤ} (hq : 0<q) (hn : 0<n) :
    0<advance q n ∧ 2*(advance q n+q)≤3*(n+q) :=by
  unfold advance
  split <;> omega

theorem growth {q n : ℤ} (hq : 0<q) (hn : 0<n) (t : ℕ) :
    0<(follow q t n).1 ∧ 2^t*((follow q t n).1+q)≤3^t*(n+q) :=by
  induction t generalizing n with
  | zero =>simpa [follow] using hn
  | succ t ih =>
    obtain ⟨positive,upper⟩:=step hq hn
    obtain ⟨p,b⟩:=ih positive
    refine ⟨p,?_⟩
    change 2^(t+1)*((follow q t (advance q n)).1+q)≤3^(t+1)*(n+q)
    have e:=mul_le_mul_of_nonneg_left upper (show 0≤(3:ℤ)^t by positivity)
    rw [pow_succ,pow_succ]
    linarith only [show 2*((2:ℤ)^t*((follow q t (advance q n)).1+q)) ≤ 2*(3^t*(advance q n+q)) by omega,e]

private theorem upper_at {q n : ℤ} (hq : 0<q) (hn : 0<n) {t m : ℕ} (le : t ≤ m) :
    2^m*((follow q t n).1+q)≤3^m*(n+q) :=by
  obtain ⟨p,u⟩:=growth hq hn t
  have b : (2:ℤ)^(m-t)≤3^(m-t) :=by gcongr; norm_num
  have prod:=mul_le_mul u b (by positivity) (by positivity)
  rw [show m=t+(m-t) by omega,pow_add,pow_add]
  linarith only [prod]

private theorem fixed (q : ℤ) (t : ℕ) : (follow q t 0).1=0 :=by
  induction t with
  | zero =>rfl
  | succ t ih => simpa [follow,advance] using ih

theorem two_centres (t : ℕ) :
    (follow 1 t 0).1=0 ∧ -3≤(follow 3 t (-2)).1 ∧ (follow 3 t (-2)).1≤0 :=by
  refine ⟨fixed 1 t,?_⟩
  cases t with
  | zero =>decide
  | succ t =>cases t with
    | zero =>decide
    | succ t =>
      change -3≤(follow 3 t 0).1 ∧ (follow 3 t 0).1≤0
      rw [fixed];decide

theorem separate {q g u v i h m : ℕ} (odd : Odd q) (og : Odd g)
    (qi : 0<q) (gi : 0<g) (hi : i ≤ m) (hh : h ≤ m)
    {A B w : ℤ} (pos : 0<B) (small : B≤2*(q:ℤ)*g)
    (centre : -(q:ℤ)≤(follow q i A).1 ∧ (follow q i A).1≤0)
    (first : (q:ℤ)*u=A+2^m*w) (second : (q:ℤ)*g*v=B+2^m*w)
    (big : 3^(m+1)*(q:ℤ)*g<2^m*w) :
    T^[i] u ≠ T^[h] v :=by
  let Q : ℤ:=(q:ℤ)*g
  have Qp : 0<Q:=by dsimp [Q];positivity
  have wu : 0<w:=by
    by_contra! n
    have b:=mul_nonpos_of_nonneg_of_nonpos (show 0≤(2:ℤ)^m by positivity) n
    have x : 0≤3^(m+1)*(q:ℤ)*g:=by positivity
    omega
  have shift (k:ℕ) (lt : k ≤ m) : (2:ℤ)^m*w=2^k*(2^(m-k)*w):=by
    rw [←mul_assoc,←pow_add,show k+(m-k)=m by omega]
  have a:=WalletScaledSignedLift.physical odd (first.trans (by rw [←shift i hi]))
  have b:=WalletScaledSignedLift.physical (n:=v) (odd.mul og)
    (show ((q*g:ℕ):ℤ)*v=B+2^h*(2^(m-h)*w) by push_cast;rw [←shift h hh];exact second)
  push_cast at b
  have bp : 0<(follow Q h B).1:=(growth Qp pos h).1
  have up:=upper_at Qp pos hh
  let D : ℤ:=(g:ℤ)*3^(follow q i A).2*2^(m-i)-3^(follow Q h B).2*2^(m-h)
  intro eq
  have slope : D*w=(follow Q h B).1-(g:ℤ)*(follow q i A).1 :=by
    dsimp [D,Q]
    rw [eq] at a
    linear_combination b-(g:ℤ)*a
  have yp : (g:ℤ)*(follow q i A).1≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) centre.2
  have dp : 0<D:= by by_contra! n;have t:=mul_nonpos_of_nonpos_of_nonneg n wu.le;omega
  have wd : w≤D*w:=by simpa using mul_le_mul_of_nonneg_right (show (1:ℤ)≤D by omega) wu.le
  have ylo:=mul_le_mul_of_nonneg_left centre.1 (show 0≤(g:ℤ) by positivity)
  have ws : w≤(follow Q h B).1+Q:=by dsimp [Q] at *;nlinarith only [slope,wd,ylo]
  have ub:=mul_le_mul_of_nonneg_left ws (show 0≤(2:ℤ)^m by positivity)
  have bs : B+Q≤3*Q:=by dsimp [Q];linarith
  have us:=mul_le_mul_of_nonneg_left bs (show 0≤(3:ℤ)^m by positivity)
  rw [pow_succ] at big
  dsimp only [Q] at up ub us
  linarith only [ub,up,us,big]

#print axioms two_centres
#print axioms separate
end CollatzConjecture.WalletBadLowerCentres
