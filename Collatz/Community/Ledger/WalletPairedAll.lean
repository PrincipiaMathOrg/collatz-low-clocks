import Collatz.Community.Ledger.WalletPairedDescent
namespace CollatzConjecture.WalletPairedAll
open WalletPairedWords
open private odd_coeff from Collatz.Community.Ledger.WalletWholePairBook
set_option maxHeartbeats 500000
def Compatible (p q : Arm) :=∃ i j : ℕ,3^i*p.slope=3^j*q.slope
private theorem order {p q : Arm} {i j : ℕ} (c : 3^i*p.slope=3^j*q.slope) (lo : j ≤ i) :
    q.slope=3^(i-j)*p.slope:=by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3:ℕ)^j)
  rw [←c,←Nat.mul_assoc,←pow_add,show j+(i-j)=i by omega]
private theorem paid (p q : Arm) (k : ℕ) (scale : q.slope=3^k*p.slope) : Joined p q:=by
  apply WalletPairedDescent.solved k ((q.base:ℤ)-3^k*(p.base:ℤ))
  intro n;dsimp only [val];push_cast
  rw [show (q.slope:ℤ)=3^k*(p.slope:ℤ) by exact_mod_cast scale];ring
theorem sufficient {p q : Arm} (h : Compatible p q) : Joined p q:=by
  obtain ⟨i,j,eq⟩:=h
  rcases Nat.le_total j i with l|r
  · exact paid p q _ (order eq l)
  · exact flip (paid q p _ (order eq.symm r))
theorem necessary {p q : Arm} (h : Joined p q) : Compatible p q:=by
  obtain ⟨d,r,_,cert⟩:=h
  have f:=cert 0;have g:=cert 1
  simp only [Nat.mul_zero,Nat.add_zero] at f
  simp only [Nat.mul_one] at g
  have shifts (p : Arm) : val p (r+2^d)=val p r+2^d*p.slope:=by dsimp [val];ring
  rw [shifts,shifts,shortcutIterate_add_pow,shortcutIterate_add_pow,f] at g
  have sl:=Nat.add_left_cancel g
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow] at sl
  exact ⟨_,_,sl⟩
theorem iff_compatible (p q : Arm) : Joined p q ↔ Compatible p q:=⟨necessary,sufficient⟩
def tailArm (p : Arm) (d s m : ℕ) (mo : Odd m) : Arm :=
  ⟨shortcutStep^[d] (val p s),shortcutSlope d (val p s)*p.slope*m,((odd_coeff ..).mul p.odd).mul mo⟩
theorem eval_prefix (p : Arm) (d s m n : ℕ) (mo : Odd m) :
    val (tailArm p d s m mo) n=shortcutStep^[d] (val p (s+2^d*m*n)) :=by
  have shape : val p (s+2^d*m*n)=val p s+2^d*(p.slope*m*n):=by dsimp [val];ring
  rw [shape,shortcutIterate_add_pow];dsimp [val,tailArm];ring
theorem compat_prefix {p q : Arm} (d s m : ℕ) (mo : Odd m) (h : Compatible p q) :
    Compatible (tailArm p d s m mo) (tailArm q d s m mo) :=by
  obtain ⟨i,j,fee⟩:=h
  let lp:=shortcutOddCount d (val p s)
  let hq:=shortcutOddCount d (val q s)
  refine ⟨i+hq,j+lp,?_⟩
  change 3^(i+hq)*(shortcutSlope d (val p s)*p.slope*m)=3^(j+lp)*(shortcutSlope d (val q s)*q.slope*m)
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,pow_add,pow_add]
  change 3^i*3^hq*(3^lp*p.slope*m)=3^j*3^lp*(3^hq*q.slope*m)
  calc
    _ = (3^i*p.slope)*(3^hq*3^lp*m) :=by ring
    _ = (3^j*q.slope)*(3^hq*3^lp*m) :=congrArg (·*(3^hq*3^lp*m)) fee
    _ = _ :=by ring
theorem every {p q : Arm} (h : Compatible p q) (d s m : ℕ) (mo : Odd m) :
    ∃ k r : ℕ,r<2^k ∧ ∀ n,let u:=s+2^d*m*(r+2^k*n)
      shortcutStep^[k+d] (val p u)=shortcutStep^[k+d] (val q u) :=by
  obtain ⟨k,r,rb,win⟩:=sufficient (compat_prefix d s m mo h)
  refine ⟨k,r,rb,?_⟩;intro n
  have yep:=win n
  rw [eval_prefix,eval_prefix] at yep
  exact (Function.iterate_add_apply ..).trans (yep.trans (Function.iterate_add_apply ..).symm)
#print axioms every
#print axioms iff_compatible
end CollatzConjecture.WalletPairedAll
