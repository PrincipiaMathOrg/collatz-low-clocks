import Mathlib.Tactic
namespace CollatzConjecture.WalletFarClockLattice
theorem bound {q p Q P K L:ℤ} {x y t:ℝ} (det:q*P-p*Q=1)
    (q0:0<q) (p0:0≤p) (Q0:0<Q) (P0:0≤P) (K0: -Q<K)
    (t0:0<t) (before:t≤q*x-p*y) (after:Q*x-P*y<0)
    (positive:0<K*x-L*y) (small:K*x-L*y<t):q+Q≤K ∧ p+P≤L:=by
  let a:=K*P-L*Q
  let b:=L*q-K*p
  have xx:a*q+b*Q=K:=by dsimp [a,b];linear_combination K*det
  have yy:a*p+b*P=L:=by dsimp [a,b];linear_combination L*det
  have xx':(a:ℝ)*q+(b:ℝ)*Q=K:=by exact_mod_cast xx
  have yy':(a:ℝ)*p+(b:ℝ)*P=L:=by exact_mod_cast yy
  let d:ℝ:=q*x-p*y
  let e:ℝ:=Q*x-P*y
  have err:(a:ℝ)*d+(b:ℝ)*e=K*x-L*y:=by dsimp [d,e];linear_combination x*xx'-y*yy'
  have ap:1≤a:=by
    by_contra! neg
    have non:a≤0:=by omega
    have negB:b<0:=by
      by_contra! nonB
      have u:(a:ℝ)*d≤0:=mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast non) (le_trans (le_of_lt t0) before)
      have v:(b:ℝ)*e≤0:=mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast nonB) (le_of_lt after)
      linarith
    have u:a*q≤0:=mul_nonpos_of_nonpos_of_nonneg non (le_of_lt q0)
    have v:b*Q≤(-1)*Q:=mul_le_mul_of_nonneg_right (by omega) (le_of_lt Q0)
    omega
  have bp:1≤b:=by
    by_contra! neg
    have non:b≤0:=by omega
    have u:1*d≤(a:ℝ)*d:=mul_le_mul_of_nonneg_right (by exact_mod_cast ap) (le_trans (le_of_lt t0) before)
    have v:0≤(b:ℝ)*e:=mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast non) (le_of_lt after)
    change t≤d at before
    linarith
  constructor
  · nlinarith only [xx,mul_nonneg (sub_nonneg.mpr ap) (le_of_lt q0),mul_nonneg (sub_nonneg.mpr bp) (le_of_lt Q0)]
  · nlinarith only [yy,mul_nonneg (sub_nonneg.mpr ap) p0,mul_nonneg (sub_nonneg.mpr bp) P0]
#print axioms bound
end CollatzConjecture.WalletFarClockLattice
