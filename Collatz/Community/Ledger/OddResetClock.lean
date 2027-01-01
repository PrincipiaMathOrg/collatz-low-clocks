import Collatz.Community.Ledger.ShortcutBasics
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Integer residual at unequal odd counts

Explicit steps 2 and 4 of n-43ffbe262e for actual shortcut iterates.
Theorem reset gives a proportionality at some positive ordinary time
and the difference of the two odd counts there. Its clock inequality
is an explicit sufficient hypothesis. This module does not assert the
Subspace Theorem or the existence of an escaping pair.
-/

namespace CollatzConjecture.OddReset
open Function
set_option maxHeartbeats 1800000

def coeff (a L x y t : ℕ) :=
  a * 3^(L-shortcutOddCount t x+shortcutOddCount t y)

def residual (a M L x y t : ℕ) : ℤ :=
  (M:ℤ)*shortcutStep^[t] y - (coeff a L x y t:ℤ)*shortcutStep^[t] x

theorem two_step (x : ℕ) :
    2*(shortcutStep x:ℤ)=3^(x%2)*(x:ℤ)+(x%2:ℕ) := by
  rw [shortcutStep_eq_ite_mod]
  split
  · rename_i h
    rw [h];norm_num;omega
  · rw [show x%2=1 by omega];norm_num;omega

theorem update {a M L x y t : ℕ} (cap : shortcutOddCount (t+1) x ≤ L) :
    2*residual a M L x y (t+1) =
      3^(shortcutStep^[t] y%2)*residual a M L x y t +
      (M:ℤ)*(shortcutStep^[t] y%2:ℕ) -
        (coeff a L x y (t+1):ℤ)*(shortcutStep^[t] x%2:ℕ) := by
  rw [shortcutOddCount_succ_last] at cap
  have mul : (coeff a L x y (t+1):ℤ)*3^(shortcutStep^[t] x%2) =
      (coeff a L x y t:ℤ)*3^(shortcutStep^[t] y%2) := by
    unfold coeff
    push_cast
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, shortcutOddCount_succ_last,
      shortcutOddCount_succ_last]
    congr 2
    omega
  unfold residual
  rw [iterate_succ_apply',iterate_succ_apply']
  linear_combination (M:ℤ)*two_step (shortcutStep^[t] y)
    - (coeff a L x y (t+1):ℤ)*two_step (shortcutStep^[t] x) -
      (shortcutStep^[t] x:ℤ)*mul

end CollatzConjecture.OddReset

namespace CollatzConjecture.OddReset
open Function

private theorem after_odd {x t : ℕ} (ax : x%2=1) (ht : 0 < t) :
    (shortcutStep^[t] x:ℚ) ≠ 0 ∧ padicValRat 3 (shortcutStep^[t] x:ℚ) = 0 := by
  have unit : ¬ 3 ∣ shortcutStep^[t] x := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [iterate_succ_apply]
    apply not_three_dvd_shortcutIterate
    have h := two_mul_shortcutStep_of_mod_two_eq_one ax
    omega
  refine ⟨?_,?_⟩
  · exact_mod_cast (show shortcutStep^[t] x ≠ 0 from fun hz => unit (hz ▸ dvd_zero _))
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd unit, Nat.cast_zero]

/-- At a positive reset time both terminal values are units at three. -/
theorem reset_lag {x y t : ℕ} {A : ℚ}
    (ax : x%2=1) (ay : y%2=1) (pos : 0 < A) (ht : 0 < t)
    (eq : (3:ℚ)^(shortcutOddCount t x)*(shortcutStep^[t] y:ℚ) =
      A*3^(shortcutOddCount t y)*(shortcutStep^[t] x:ℚ)) :
    (shortcutOddCount t y:ℤ) - (shortcutOddCount t x:ℤ) = -padicValRat 3 A := by
  obtain ⟨nx,vx⟩ := after_odd ax ht
  obtain ⟨ny,vy⟩ := after_odd ay ht
  have v3 : padicValRat 3 3 = 1 := by
    exact_mod_cast padicValRat.self (show 1 < 3 by decide)
  have h := congrArg (padicValRat 3) eq
  rw [padicValRat.mul (by positivity) ny, padicValRat.mul (by positivity) nx,
    padicValRat.mul pos.ne' (by positivity), padicValRat.pow, padicValRat.pow,
    v3,vx,vy] at h
  omega


end CollatzConjecture.OddReset

namespace CollatzConjecture.OddReset
open Function
set_option maxHeartbeats 1600000

theorem odd_le {t H : ℕ} (x : ℕ) (l : t ≤ H) : shortcutOddCount t x ≤ shortcutOddCount H x := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [shortcutOddCount_iterate_add]
  omega

theorem growth {r s : ℤ} {u v M c U : ℕ}
    (hu : u ≤ 1) (hv : v ≤ 1) (hc : c ≤ U) (nz : r ≠ 0)
    (e : 2*s = 3^v*r+(M:ℤ)*v-(c:ℤ)*u) :
    2*s.natAbs ≤ ((3+M)^v*(1+U)^u)*r.natAbs := by
  have tr : 2*s.natAbs ≤ 3^v*r.natAbs+M*v+c*u := by
    have t := Int.natAbs_sub_le (3^v*r+(M:ℤ)*v) ((c:ℤ)*u)
    rw [←e] at t
    have q := t.trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,show (2:ℤ).natAbs=2 by decide,
      show (3:ℤ).natAbs=3 by decide] using q
  have pos : 1 ≤ r.natAbs := Int.natAbs_pos.mpr nz
  apply tr.trans
  have m := Nat.mul_le_mul_left M pos
  have w := Nat.mul_le_mul_left U pos
  interval_cases u <;> interval_cases v <;> simp only [pow_zero,pow_one,mul_zero,mul_one,
    one_mul,add_zero,add_mul,mul_add,mul_assoc] at * <;> omega


/-- If the two coordinates never meet the proposed proportionality
at positive times, the entire duration is controlled by the two odd counts. -/
theorem duration {a M L x y n : ℕ} (cap : shortcutOddCount (n+1) x ≤ L)
    (miss : ∀ i, 0 < i → i ≤ n+1 → residual a M L x y i ≠ 0) :
    2^n ≤ (3+M)^shortcutOddCount (n+1) y * (1+a*3^(L+shortcutOddCount (n+1) y))^L *
      (residual a M L x y 1).natAbs := by
  let U := a*3^(L+shortcutOddCount (n+1) y)
  let R := residual a M L x y
  let cost (i : ℕ) := (3+M)^shortcutOddCount i y*(1+U)^shortcutOddCount i x
  have bound (k : ℕ) (h : k ≤ n) :
      2^k*(R (k+1)).natAbs ≤ cost (k+1)*(R 1).natAbs := by
    induction k with
    | zero =>
      rw [pow_zero,one_mul]
      apply Nat.le_mul_of_pos_left
      unfold cost
      positivity
    | succ k ih =>
      have le : k+1+1 ≤ n+1 := by omega
      have hx := (odd_le x le).trans cap
      have c : coeff a L x y (k+1+1) ≤ U := by
        apply Nat.mul_le_mul_left
        have := odd_le y le
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have step := growth (by omega) (by omega) c (miss (k+1) (by omega) (by omega))
        (update hx)
      let F := (3+M)^(shortcutStep^[k+1] y%2)*(1+U)^(shortcutStep^[k+1] x%2)
      have ec : cost (k+1+1) = F*cost (k+1) := by
        unfold cost F
        rw [shortcutOddCount_succ_last (k+1) y,shortcutOddCount_succ_last (k+1) x,pow_add,pow_add]
        ring
      calc
        _ = 2^k*(2*(R (k+1+1)).natAbs) := by rw [pow_succ,Nat.mul_assoc]
        _ ≤ 2^k*(F*(R (k+1)).natAbs) := Nat.mul_le_mul_left _ step
        _ = F*(2^k*(R (k+1)).natAbs) := by ring
        _ ≤ F*(cost (k+1)*(R 1).natAbs) := Nat.mul_le_mul_left F (ih (by omega))
        _ = _ := by rw [ec,←mul_assoc F]
  have pos : 0 < (R (n+1)).natAbs := Int.natAbs_pos.mpr (miss _ (by omega) le_rfl)
  apply (Nat.le_mul_of_pos_right (2^n) pos).trans
  apply (bound n le_rfl).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega : 0 < 1+U) cap))

end CollatzConjecture.OddReset

namespace CollatzConjecture.OddReset
open Function
set_option maxHeartbeats 1600000

/-- The integer numerator a and denominator M encode the rational
slope a·3^L/M, allowing at most L odd departures on the first path. -/
theorem reset_of_zero {a M L x y t : ℕ} (hm : 0 < M)
    (cap : shortcutOddCount t x ≤ L) (z : residual a M L x y t = 0) :
    (3:ℚ)^shortcutOddCount t x*(shortcutStep^[t] y:ℚ) =
      ((a:ℚ)*3^L/M)*3^shortcutOddCount t y*(shortcutStep^[t] x:ℚ) := by
  unfold residual coeff at z
  have e : (M:ℚ)*(shortcutStep^[t] y:ℚ) = (a:ℚ)*
      3^(L-shortcutOddCount t x+shortcutOddCount t y)*(shortcutStep^[t] x:ℚ) := by
    exact_mod_cast sub_eq_zero.mp z
  field_simp
  have ee := congrArg (fun w : ℚ => 3^shortcutOddCount t x*w) e
  have h : (3:ℚ)^shortcutOddCount t x * 3^(L-shortcutOddCount t x+shortcutOddCount t y) =
      3^L*3^shortcutOddCount t y := by rw [←pow_add,←pow_add,show shortcutOddCount t x +
        (L-shortcutOddCount t x+shortcutOddCount t y)=L+shortcutOddCount t y by omega]
  linear_combination ee + (a:ℚ)*(shortcutStep^[t] x:ℚ)*h

/-- An explicit clock-length test producing a proportionality on the
two physical paths, including the exact difference of odd counts. -/
theorem reset {a M L x y n : ℕ} (ha : 0 < a) (hm : 0 < M)
    (ax : x%2=1) (ay : y%2=1) (cap : shortcutOddCount (n+1) x ≤ L)
    (large : (3+M)^shortcutOddCount (n+1) y * (1+a*3^(L+shortcutOddCount (n+1) y))^L *
      (residual a M L x y 1).natAbs < 2^n) :
    ∃ t : ℕ, 0 < t ∧ t ≤ n+1 ∧
      (3:ℚ)^shortcutOddCount t x*(shortcutStep^[t] y:ℚ) =
        ((a:ℚ)*3^L/M)*3^shortcutOddCount t y*(shortcutStep^[t] x:ℚ) ∧
      (shortcutOddCount t y:ℤ)-(shortcutOddCount t x:ℤ) = -padicValRat 3 ((a:ℚ)*3^L/M) := by
  have h : ¬ ∀ i, 0 < i → i ≤ n+1 → residual a M L x y i ≠ 0 :=
    fun no => large.not_ge (duration cap no)
  push Not at h
  obtain ⟨i,lo,hi,z⟩ := h
  have e := reset_of_zero hm ((odd_le x hi).trans cap) z
  exact ⟨i,lo,hi,e,reset_lag ax ay (by positivity) lo e⟩

end CollatzConjecture.OddReset
