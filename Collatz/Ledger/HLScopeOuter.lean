import Collatz.Ledger.HLScopeInterleave
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# An outer root for two-count renewal polynomials

The positive real root supplies the comparison at fixed parameters.
An outer complex root, selected by Gauss–Lucas, will terminate further
comparisons even when the difference in pulse counts tends to infinity.
-/

namespace CollatzConjecture.HLScopeOuter

open Polynomial
open scoped ComplexConjugate

def Root (s c d j : ℕ) (z : ℂ) : Prop :=
  z^(s*d+c+s*j) + 2^j*z^(s*d+c) = 2^(d+j)

variable {s c d j u v N M : ℕ} {z : ℂ}

private theorem nonunit (a : 0 < c) {x : ℂ} (i : IsIntegral ℤ x) :
    (2:ℂ)^c*x≠1 := by
  intro e
  have r : x ∈ Set.range Rat.cast := by
    refine ⟨(1:ℚ)/2^c,?_⟩
    push_cast
    field_simp
    exact e.symm
  obtain ⟨y,rfl⟩ := i.mem_range_ratCast_iff.mp r
  have g : (2:ℤ)^c*y=1 := by exact_mod_cast e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have q : (2:ℤ) ∣ 1 := by rw [← g,pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  norm_num at q

private theorem no_boundary (a : 0 < c) (b : 0 < u)
    {p : ℂ} (e : 2^c*p^u*(1+p^j)^s=1) : ‖p‖≠1 := by
  intro h
  have pc : p*conj p=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num
  have t := congrArg (conj : ℂ → ℂ) e
  simp only [map_mul,map_pow,map_ofNat,map_one,map_add] at t
  have a1 : p^u*(conj p)^u=1 := by rw [← mul_pow,pc,one_pow]
  have a2 : p^j*(1+(conj p)^j)=1+p^j := by
    rw [mul_add,mul_one,← mul_pow,pc,one_pow,add_comm]
  have q : p^(u+u+j*s)=1 := by
    calc
      _ = p^(u+u+j*s)*(2^c*conj p^u*(1+conj p^j)^s) := by rw [t,mul_one]
      _ = 2^c*p^u*(p^u*conj p^u)*(p^j*(1+conj p^j))^s := by
        rw [pow_add,pow_add,pow_mul,mul_pow]; ring
      _ = 1 := by rw [a1,mul_one,a2,e]
  have ip : IsIntegral ℤ p := IsIntegral.of_pow
    (show 0<u+u+j*s by omega) (by rw [q]; exact isIntegral_one)
  apply nonunit a ((ip.pow u).mul ((isIntegral_one.add (ip.pow j)).pow s))
  rw [← mul_assoc,e]

theorem Root.off (h : Root s c d j z) (a : 0 < c) : ‖z‖^s≠2 := by
  let p := z^s/2
  have e : z^(s*d+c)*(1+p^j)=2^d := by
    unfold Root at h
    rw [pow_add z (s*d+c),pow_add (2:ℂ)] at h
    unfold p
    rw [div_pow,← pow_mul]
    field_simp
    linear_combination h
  have q : 2^c*p^(s*d+c)*(1+p^j)^s=1 := by
    have t := congrArg (· ^ s) e
    rw [mul_pow,← pow_mul,← pow_mul] at t
    unfold p at *
    rw [div_pow,← pow_mul,Nat.mul_comm s (s*d+c),pow_add (2:ℂ) (s*d) c,Nat.mul_comm s d]
    field_simp
    simpa only [Nat.mul_comm s d] using t
  intro h0
  apply no_boundary a (by omega) q
  unfold p
  rw [norm_div,norm_pow,h0]
  norm_num

private theorem outer (P : ℂ[X]) (ne : derivative P ≠ 0) {w : ℂ}
    (root : P.derivative.eval w=0) :
    ∃ z, P.eval z=0 ∧ ‖w‖ ≤ ‖z‖ := by
  have t : w ∈ P.derivative.rootSet ℂ := by
    rw [mem_rootSet,coe_aeval_eq_eval]
    exact ⟨ne,root⟩
  have g : 0 < degree P :=
    natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero (derivative_ne_zero.mp ne))
  have h := rootSet_derivative_subset_convexHull_rootSet g t
  by_contra! bad
  have l : P.rootSet ℂ ⊆ Metric.ball (0:ℂ) ‖w‖ := by
    intro z hz
    rw [mem_rootSet,coe_aeval_eq_eval] at hz
    rw [Metric.mem_ball,dist_zero_right]
    exact bad z hz.2
  have q := convexHull_min l (convex_ball _ _) h
  rw [Metric.mem_ball,dist_zero_right] at q
  exact lt_irrefl _ q

theorem big (a : 0 < u) (b : u < v)
    (t : (v:ℝ)^N < 2^j * (u:ℝ)^N) (w : j*N=j+(v-u)*M)
    (C₀ : ℂ) :
    ∃ z : ℂ, z^v + 2^j*z^u=C₀ ∧ 2^M < ‖z‖^N := by
  let P : ℂ[X] := X^v + Polynomial.C (2^j)*X^u - Polynomial.C C₀
  have dv (z : ℂ) :
      P.derivative.eval z = z^(u-1)*((v:ℂ)*z^(v-u)+2^j*(u:ℂ)) := by
    simp only [P,derivative_sub,derivative_add,derivative_mul,derivative_X_pow,
      derivative_C,zero_mul,zero_add,sub_zero,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    rw [show v-1=(u-1)+(v-u) by omega,pow_add]
    ring
  have vp : 0 < v := by omega
  have vn : (v:ℂ) ≠ 0 := by exact_mod_cast vp.ne'
  have ne : P.derivative ≠ 0 := by
    intro h
    have q := dv 1
    simp only [h,eval_zero,one_pow,mul_one,one_mul] at q
    have e : (0:ℕ)=v+2^j*u := by exact_mod_cast q
    omega
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (-(2^j*(u:ℂ))/(v:ℂ))
    (show 0<v-u by omega)
  have yy : P.derivative.eval y=0 := by
    rw [dv,hy,mul_div_cancel₀ _ vn,neg_add_cancel,mul_zero]
  obtain ⟨z,hz,le⟩ := outer P ne yy
  refine ⟨z,?_,?_⟩
  · simpa [P,sub_eq_zero] using hz
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (norm_nonneg _) le N)
  have h : ‖y‖^(v-u) = 2^j*(u:ℝ)/v := by
    rw [← norm_pow,hy,norm_div,norm_neg,norm_mul,norm_pow]
    simp
  by_contra! bad
  have k := pow_le_pow_left₀ (by positivity) bad (v-u)
  rw [← pow_mul,Nat.mul_comm N (v-u),pow_mul,h,div_pow,mul_pow,← pow_mul,w,
    pow_add,← pow_mul,Nat.mul_comm M (v-u),div_le_iff₀ (by positivity)] at k
  rw [mul_comm (2^j:ℝ),mul_assoc] at k
  exact (not_lt_of_ge k) (mul_lt_mul_of_pos_left t (by positivity))

open Filter Topology

theorem far (ps : 0 < s) (M : ℕ) :
    ∃ N, ∀ c d j : ℕ, 0 < c → 0 < j → N ≤ s*d+c →
      ∃ z, Root s c d j z ∧ 2^M < ‖z‖^(s*M+1) := by
  have conv := ((tendsto_const_div_atTop_nhds_zero_nat (s:ℝ)).const_add 1).pow (s*M+1)
  obtain ⟨N,small⟩ := eventually_atTop.1
    (conv.eventually (gt_mem_nhds (by norm_num : (1+(0:ℝ))^(s*M+1) < 2)))
  refine ⟨N,fun c d j pc pj h => ?_⟩
  let u := s*d+c
  have pu : 0 < u := by unfold u; omega
  have q : (1+(s:ℝ)/u)^(s*M+1)<2 := small u h
  have up : 0 < (u:ℝ) := by positivity
  have diff : u < u+s*j := Nat.lt_add_of_pos_right (Nat.mul_pos ps pj)
  have t : ((u+s*j:ℕ):ℝ)^(s*M+1)<2^j*(u:ℝ)^(s*M+1) := by
    have b : ((u+s*j:ℕ):ℝ)/(u:ℝ)≤(1+(s:ℝ)/u)^j := by
      have low : (-2:ℝ) ≤ (s:ℝ)/u := le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)
      apply le_trans _ (one_add_mul_le_pow low j)
      push_cast
      field_simp
      exact le_of_eq (by ring)
    rw [← div_lt_iff₀ (by positivity : 0 < (u:ℝ)^(s*M+1)),← div_pow]
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) b (s*M+1))
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_lt_pow_left₀ q (by positivity) pj.ne'
  exact big pu diff t (M:=M) (by rw [Nat.add_sub_cancel_left]; ring) (2^(d+j))

#print axioms Root.off
#print axioms big
#print axioms far

end CollatzConjecture.HLScopeOuter
