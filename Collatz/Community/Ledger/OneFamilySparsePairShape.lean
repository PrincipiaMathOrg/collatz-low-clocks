import Mathlib.Tactic.LinearCombination
import Collatz.Community.Ledger.OneFamilySparsePairMinimum

namespace CollatzConjecture.OneFamilySparsePairShape

open TriplingOneFamilySparseRequests
open OneFamilySparsePairMinimum
open private twos from Collatz.Community.Ledger.OneFamilySparsePairMinimum

private theorem twos_dvd (f n : ℕ) : 2 ^ twos f n ∣ n := by
  induction f generalizing n with
  | zero => simp [twos]
  | succ f ih =>
    by_cases even : n % 2 = 0
    · obtain ⟨u, hu⟩ := ih (n/2)
      refine ⟨u, ?_⟩
      rw [twos, ite_eq_left even, pow_add, pow_one, Nat.mul_assoc, ← hu]
      omega
    · simp [twos, even]

theorem clock_dvd (r : RequestRay) : 2 ^ clock r ∣ r.parentStride :=
  twos_dvd _ _

private theorem slope_power (h a : ℕ) : ∃ j : ℕ, shortcutSlope h a = 3^j := by
  induction h generalizing a with
  | zero => exact ⟨0, rfl⟩
  | succ h ih =>
    obtain ⟨j, hj⟩ := ih (shortcutStep a)
    by_cases e : Even a
    · exact ⟨j, by simp [shortcutSlope, e, hj]⟩
    · exact ⟨j+1, by simp [shortcutSlope, e, hj, pow_succ, Nat.mul_comm]⟩

/-- Both physical affine increments contain the same positive factor.
The upper exponent includes the additional factor nine in its starting stride. -/
theorem physical_lines (r : RequestRay) (hp : 0 < r.parentBase) (hs : 0 < r.parentStride) :
    ∃ w l u : ℕ, 0 < w ∧ ∀ t,
      ports r t = ((ports r 0).1 + (3^l*w)*t, (ports r 0).2 + (3^u*w)*t) := by
  obtain ⟨w, sw⟩ := clock_dvd r
  have hw : 0 < w := by
    by_contra! z
    rw [show w=0 by omega, Nat.mul_zero] at sw
    omega
  obtain ⟨l, hl⟩ := slope_power (clock r) r.parentBase
  obtain ⟨u, hu⟩ := slope_power (clock r) (9*r.parentBase-1)
  refine ⟨w,l,u+2,hw,fun t => ?_⟩
  have upper : 9*(r.parentBase+r.parentStride*t)-1 =
      (9*r.parentBase-1)+2^clock r*(9*w*t) := by
    have z : 9*r.parentBase-1+1=9*r.parentBase := by omega
    rw [sw, Nat.mul_add]
    rw [show 2^clock r*(9*w*t)=9*(2^clock r*w*t) by ring]
    omega
  simp only [ports, parent, Nat.mul_zero, Nat.add_zero, upper]
  apply Prod.ext
  · change shortcutStep^[clock r] (r.parentBase+r.parentStride*t) = _
    rw [sw, Nat.mul_assoc, shortcutIterate_add_pow, hl]
    ring
  · change shortcutStep^[clock r] (9*r.parentBase-1+2^clock r*(9*w*t)) = _
    rw [shortcutIterate_add_pow, hu, pow_add]
    ring

private theorem ratio_mul (w i j : ℕ) (hw : 0<w)
    (h : 3^i*w ≤ 3^j*w) : ((3^j*w)/(3^i*w))*(3^i*w) = 3^j*w := by
  apply Nat.div_mul_cancel
  have ij : i ≤ j := by
    by_contra! bad
    have powLt : (3:ℕ)^j < 3^i := Nat.pow_lt_pow_right (by decide) bad
    exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right powLt hw)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ij
  exact ⟨3^d, by rw [pow_add]; ring⟩

private theorem shape_from (r : RequestRay) (a b l u : ℕ)
    (form : ∀ t : ℕ, ordered r t=(a+l*t,b+u*t))
    (prod : (u/l)*l=u) (t : ℕ) :
    (key r t).1=(key r 0).1 := by
  have q : ratio r = u/l := by simp [ratio, form]
  have prodZ : ((u/l : ℕ):ℤ)*(l:ℤ)=(u:ℤ) := by exact_mod_cast prod
  simp [key,q,form]
  push_cast at prodZ ⊢
  linear_combination -(t:ℤ)*prodZ

/-- The slope ratio and signed offset are independent of the natural cofactor. -/
theorem fixed_shape (r : RequestRay) (hp : 0 < r.parentBase) (hs : 0 < r.parentStride)
    (t : ℕ) : (key r t).1=(key r 0).1 := by
  obtain ⟨w,l,u,hw,f⟩ := physical_lines r hp hs
  generalize ha : (ports r 0).1 = a at *
  generalize hb : (ports r 0).2 = b at *
  have one := f 1
  simp only [Nat.mul_one] at one
  have test : direction r = decide (3^l*w < 3^u*w ∨ (3^l*w = 3^u*w ∧ a≤b)) := by
    simp [direction, one, ha, hb]
  by_cases h : 3^l*w < 3^u*w ∨ (3^l*w = 3^u*w ∧ a≤b)
  · have dir : direction r = true := by simp only [test, h, decide_true]
    apply shape_from r a b (3^l*w) (3^u*w)
    · intro z
      simp [ordered,dir,f z]
    · exact ratio_mul w l u hw (by omega)
  · have dir : direction r = false := by simp only [test, h, decide_false]
    apply shape_from r b a (3^u*w) (3^l*w)
    · intro z
      simp [ordered,dir,f z]
    · exact ratio_mul w u l hw (by omega)

#print axioms fixed_shape
end CollatzConjecture.OneFamilySparsePairShape
