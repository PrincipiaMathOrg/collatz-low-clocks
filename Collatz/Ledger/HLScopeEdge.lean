import Collatz.Ledger.HLScopeHoles
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Locating an exterior root by logarithmic derivatives

If every zero were inside the circle then at every boundary point
the real part of the radial logarithmic derivative would be positive.
At the equally spaced zeros of the leading binomial this forces an
even divisibility condition on the shorter width.
-/

namespace CollatzConjecture.HLScopeEdge

open Polynomial

private theorem radial {t w : ℂ} (h : ‖w‖ < ‖t‖) :
    0 < (t * (1 / (t-w))).re := by
  have p := Complex.normSq_pos.mpr (sub_ne_zero.mpr (show t ≠ w by
    intro e; rw [e] at h; exact lt_irrefl _ h))
  rw [← mul_div_assoc,mul_one,Complex.div_re,← add_div]
  apply div_pos _ p
  have q : Complex.normSq w < Complex.normSq t := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    exact pow_lt_pow_left₀ h (norm_nonneg _) (by decide)
  rw [Complex.normSq_apply,Complex.normSq_apply] at q
  rw [Complex.sub_re,Complex.sub_im]
  nlinarith only [q,sq_nonneg (t.re-w.re),sq_nonneg (t.im-w.im)]

private theorem sum_radial (t : ℂ) (r : Multiset ℂ)
    (h : ∀ w ∈ r, ‖w‖ < ‖t‖) (ne : r ≠ 0) :
    0 < (t * (r.map fun w => 1/(t-w)).sum).re := by
  induction r using Multiset.induction_on with
  | empty => exact (ne rfl).elim
  | cons w r ih =>
    have a := radial (h _ (Multiset.mem_cons_self _ _))
    rw [Multiset.map_cons,Multiset.sum_cons,mul_add,Complex.add_re]
    by_cases z : r=0
    · simpa [z] using a
    exact add_pos a (ih (fun x m => h _ (Multiset.mem_cons.mpr (Or.inr m))) z)

private theorem log_pos (P : ℂ[X]) {t : ℂ} (d : P.derivative ≠ 0)
    (v : P.eval t ≠ 0) (small : ∀ z, P.eval z = 0 → ‖z‖ < ‖t‖) :
    0 < (t * (P.derivative.eval t / P.eval t)).re := by
  rw [(IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero v]
  apply sum_radial
  · intro z hz
    have p0 : P ≠ 0 := by intro h; rw [h,eval_zero] at v; contradiction
    exact small _ ((mem_roots p0).mp hz)
  apply Splits.roots_ne_zero (IsAlgClosed.splits _)
  exact derivative_ne_zero.mp d

private theorem power (n h j : ℕ) (ph : 0 < h)
    (a : ∀ t : ℂ, t^h = -(2:ℂ)^j → 0 < (t^n).re) :
    2*h ∣ n := by
  obtain ⟨t,q⟩ := IsAlgClosed.exists_pow_nat_eq (-(2:ℂ)^j) ph
  obtain ⟨ω,w⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω h := ⟨_,Complex.isPrimitiveRoot_exp h ph.ne'⟩
  have b : h ∣ n := by
    by_contra bad
    have nz : ω^n-1≠0 := sub_ne_zero.mpr (mt (w.pow_eq_one_iff_dvd n).mp bad)
    have z : (∑ i ∈ Finset.range h, (ω^n)^i)=0 := by
      apply mul_right_cancel₀ nz
      rw [zero_mul,geom_sum_mul,← pow_mul,Nat.mul_comm n h,pow_mul,w.pow_eq_one,one_pow,sub_self]
    have y : 0 < (∑ i ∈ Finset.range h, (t*ω^i)^n).re := by
      rw [Complex.re_sum]
      apply Finset.sum_pos _ (show (Finset.range h).Nonempty from ⟨0,Finset.mem_range.mpr ph⟩)
      intro i _
      apply a
      rw [mul_pow,q,← pow_mul,Nat.mul_comm i h,pow_mul,w.pow_eq_one,one_pow,mul_one]
    have e : (∑ i ∈ Finset.range h, (t*ω^i)^n)=0 := by
      calc
        _ = t^n * (∑ i ∈ Finset.range h, (ω^n)^i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm i n]
        _ = 0 := by rw [z,mul_zero]
    simp [e] at y
  obtain ⟨k,rfl⟩ := b
  rcases Nat.even_or_odd k with even|odd
  · obtain ⟨l,rfl⟩ := even
    exact ⟨l,by ring⟩
  have y := a _ q
  rw [pow_mul,q,odd.neg_pow,Complex.neg_re] at y
  have t0 : 0 ≤ (((2:ℂ)^j)^k).re := by
    exact_mod_cast (show (0:ℝ) ≤ ((2:ℝ)^j)^k by positivity)
  linarith

variable {s c d j u h : ℕ}

private theorem inside (pu : 0 < u) (ph : 0 < h)
    (sm : ∀ t z : ℂ, t^h=-(2:ℂ)^j → z^(u+h)+2^j*z^u=2^(d+j) → ‖z‖ < ‖t‖) :
    2*h ∣ u := by
  let P : ℂ[X] := X^(u+h)+C (2^j)*X^u-C (2^(d+j))
  have val (x : ℂ) : P.eval x=x^(u+h)+2^j*x^u-2^(d+j) := by simp [P]
  have deriv (x : ℂ) :
      x*P.derivative.eval x = (u+h:ℂ)*x^(u+h)+2^j*(u:ℂ)*x^u := by
    simp only [P,derivative_sub,derivative_add,derivative_mul,derivative_X_pow,
      derivative_C,zero_mul,zero_add,sub_zero,eval_add,eval_mul,eval_C,eval_pow,eval_X,
      Nat.cast_add]
    rw [show x^(u+h)=x*x^(u+h-1) by rw [← pow_succ']; congr 1; omega,
      show x^u=x*x^(u-1) by rw [← pow_succ']; congr 1; omega]
    ring
  have ne : P.derivative ≠ 0 := by
    intro v
    have q := deriv 1
    simp only [v,eval_zero,mul_zero,one_pow,mul_one] at q
    have w : (0:ℕ)=u+h+2^j*u := by exact_mod_cast q
    omega
  apply power u h j ph
  intro t e
  have v : P.eval t=-(2:ℂ)^(d+j) := by
    rw [val,pow_add t,e]
    ring
  have nz : P.eval t ≠ 0 := by rw [v]; exact neg_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have q := log_pos P ne nz (fun z hz => sm t z e (sub_eq_zero.mp ((val z).symm.trans hz)))
  have eq : t*(P.derivative.eval t/P.eval t) = ((h:ℂ)/2^d)*t^u := by
    rw [← mul_div_assoc,deriv,v,pow_add t,e,pow_add (2:ℂ)]
    field_simp
    ring
  rw [eq,show (h:ℂ)/2^d = ((h:ℝ)/2^d:ℝ) by push_cast; rfl,
    Complex.re_ofReal_mul] at q
  exact pos_of_mul_pos_right q (by positivity)

theorem outside (ps : 0 < s) (pc : 0 < c) (pj : 0 < j)
    (bad : ¬ 2*(s*j) ∣ s*d+c) :
    ∃ z, HLScopeOuter.Root s c d j z ∧ 2 < ‖z‖^s := by
  by_contra! no
  apply bad
  apply inside (d:=d) (j:=j) (by omega) (Nat.mul_pos ps pj)
  intro t z q v
  have e : HLScopeOuter.Root s c d j z := v
  have small : ‖z‖^s < 2 := (no z e).lt_of_ne (e.off pc)
  have b : (‖t‖^s)^j=2^j := by
    rw [← pow_mul,← norm_pow,q,norm_neg,norm_pow]
    simp
  by_contra! ge
  have lt := (pow_le_pow_left₀ (norm_nonneg _) ge s).trans_lt small
  exact (pow_lt_pow_left₀ lt (by positivity) pj.ne').ne b

#print axioms outside

end CollatzConjecture.HLScopeEdge
