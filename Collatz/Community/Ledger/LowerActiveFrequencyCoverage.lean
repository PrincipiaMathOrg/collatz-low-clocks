import Collatz.Community.Ledger.LowerActiveBlockDenominators

/-! The same excluded family has uniformly dense active Fourier modes:
every even-index mode is nonzero, so no two consecutive modes vanish. -/

namespace CollatzConjecture.LowerActiveBlock

open Finset
open scoped BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem character_ne_zero_of_period3 {t : ℕ} (ht : 2≤t) {z : ℂ}
    (hz : z^(3*t)=1) :
    (∑ j ∈ range (6*t), (2:ℂ)^profile t j*z^j)≠0 := by
  by_cases hz1 : z=1
  · subst z
    simp only [one_pow,mul_one]
    have hp : (0:ℕ)<∑ j ∈ range (6*t), 2^profile t j := by
      apply sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨0,mem_range.mpr (by omega),by positivity⟩
    exact_mod_cast hp.ne'
  have hz6 : z^(6*t)=1 := by
    rw [show 6*t=(3*t)*2 by omega,pow_mul,hz,one_pow]
  have hgeo : (∑ j ∈ range (6*t),z^j)=0 := by
    have hh := geom_sum_mul z (6*t)
    rw [hz6,sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hz1)
  have hz4 : z^(4*t)=z^t := by
    rw [show 4*t=3*t+t by omega,pow_add,hz,one_mul]
  have hform : (∑ j ∈ range (6*t), (2:ℂ)^profile t j*z^j)=
      14+63*z*(1+z^t+z^(2*t)) := by
    rw [character_formula ht z,hgeo,hz,hz4]
    ring
  by_cases hzt : z^t=1
  · have hz2 : z^(2*t)=1 := by
      rw [show 2*t=t*2 by omega,pow_mul,hzt,one_pow]
    rw [hform,hzt,hz2]
    intro hh
    have heq : (14:ℂ)=(-189:ℂ)*z := by linear_combination hh
    have hn := congrArg norm heq
    have hnz : ‖z‖=1 := Complex.norm_eq_one_of_pow_eq_one hz (by omega)
    norm_num [norm_mul,hnz] at hn
  · have hid : (z^t-1)*(1+z^t+z^(2*t))=z^(3*t)-1 := by
      rw [show 2*t=t*2 by omega,show 3*t=t*3 by omega,pow_mul,pow_mul]
      ring
    rw [hz,sub_self] at hid
    have hs : 1+z^t+z^(2*t)=0 :=
      (mul_eq_zero.mp hid).resolve_left (sub_ne_zero.mpr hzt)
    rw [hform,hs,mul_zero,add_zero]
    norm_num

theorem even_mode_active {t : ℕ} (ht : 2≤t) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (6*t)) (r : ℕ) :
    (∑ j ∈ range (6*t), (2:ℂ)^profile t j*(ζ^(2*r))^j)≠0 := by
  apply character_ne_zero_of_period3 ht
  rw [←pow_mul,show 2*r*(3*t)=(6*t)*r by ring,pow_mul,hζ.pow_eq_one,one_pow]

/-- A full-order zero does not create a long inactive-frequency gap. -/
theorem consecutive_modes_some_active {t : ℕ} (ht : 2≤t) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (6*t)) (i : ℕ) :
    (∑ j ∈ range (6*t), (2:ℂ)^profile t j*(ζ^i)^j)≠0 ∨
      (∑ j ∈ range (6*t), (2:ℂ)^profile t j*(ζ^(i+1))^j)≠0 := by
  rcases Nat.even_or_odd i with he | ho
  · rcases he with ⟨r,hr⟩
    have hi : i=2*r := by omega
    rw [hi]
    exact Or.inl (even_mode_active ht hζ r)
  · rcases ho with ⟨r,hr⟩
    have hi : i+1=2*(r+1) := by omega
    rw [hi]
    exact Or.inr (even_mode_active ht hζ (r+1))

end CollatzConjecture.LowerActiveBlock
