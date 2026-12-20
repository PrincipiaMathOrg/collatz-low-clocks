import Collatz.Ledger.OddMergerObstruction
import Collatz.Community.Ledger.RebookedCrossed33Contraction

namespace CollatzConjecture.Row314AffineClockRigidity

open Function

private theorem least_power_lt {i j a b : ℕ}
    (hij : i < j) (ha : Odd a) (eq : 2^i*a = 2^j*b) : False := by
  have split : j = i+(j-i-1)+1 := by omega
  have product : 2^j*b = 2^i*((2^(j-i-1)*b)*2) := by
    conv_lhs => rw [split]
    rw [pow_succ, pow_add]
    ac_rfl
  rw [product] at eq
  have p : 0 < (2 : ℕ)^i := by positivity
  have odd_even := Nat.eq_of_mul_eq_mul_left p eq
  have remainder := Nat.odd_iff.mp ha
  rw [odd_even, Nat.mul_mod] at remainder
  simp at remainder

private theorem least_power_eq {i j a b : ℕ}
    (ha : Odd a) (hb : Odd b) (eq : 2^i*a = 2^j*b) : i=j := by
  rcases lt_trichotomy i j with lt | same | gt
  · exact (least_power_lt lt ha eq).elim
  · exact same
  · exact (least_power_lt gt hb eq.symm).elim

private theorem shortcut_iterate_le (i a : ℕ) :
    shortcutStep^[i] a ≤ 2^i*a := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step_le (x : ℕ) : shortcutStep x ≤ 2*x := by
      unfold shortcutStep
      split <;> omega
    rw [iterate_succ_apply']
    calc
      shortcutStep (shortcutStep^[i] a) ≤ 2*(shortcutStep^[i] a) := step_le _
      _ ≤ 2*(2^i*a) := Nat.mul_le_mul_left 2 ih
      _ = 2^(i+1)*a := by rw [pow_succ]; ac_rfl

private theorem affine_shift {i M : ℕ} (hi : i ≤ M) (a s u : ℕ) :
    shortcutStep^[i] (a+2^M*s*u) =
      shortcutStep^[i] a + (2^(M-i)*shortcutSlope i a*s)*u := by
  have exponent : 2^i*2^(M-i)=2^M := by
    rw [← pow_add, show i+(M-i)=M by omega]
  have shift : 2^M*s*u=2^i*(2^(M-i)*(s*u)) := by rw [← exponent]; ac_rfl
  rw [shift, shortcutIterate_add_pow]
  ac_rfl

private theorem coefficients_eq {x y a b u : ℕ}
    (hx : x < u) (hy : y < u) (eq : x+a*u=y+b*u) : a=b := by
  have positive : 0 < u := by omega
  have e := congrArg (fun z : ℕ => z/u) eq
  simpa only [Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt hx,
    Nat.div_eq_of_lt hy, Nat.zero_add] using e

/-- On the indicated affine tail, separate bounded clocks can collide only when equal.
The odd multiplier allows the two initial slopes to have the same 2-adic valuation. -/
theorem clocks_eq {M i j a b s q u : ℕ} (hi : i ≤ M) (hj : j ≤ M) (hs : 0 < s)
    (hq : Odd q) (hu : 2^M*max a b < u)
    (meet : shortcutStep^[i] (a+2^M*s*u) = shortcutStep^[j] (b+2^M*(q*s)*u)) : i=j := by
  rw [affine_shift hi, affine_shift hj] at meet
  have lowBound : shortcutStep^[i] a < u :=
    lt_of_le_of_lt ((shortcut_iterate_le i a).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) (le_max_left _ _))) hu
  have highBound : shortcutStep^[j] b < u :=
    lt_of_le_of_lt ((shortcut_iterate_le j b).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj) (le_max_right _ _))) hu
  have sameSlope := coefficients_eq lowBound highBound meet
  have factored : 2^(M-j)*shortcutSlope j b*(q*s) =
      (2^(M-j)*(q*shortcutSlope j b))*s := by ac_rfl
  rw [factored] at sameSlope
  have oddLow : Odd (shortcutSlope i a) := by
    rw [shortcutSlope_eq_three_pow]
    exact (by decide : Odd (3 : ℕ)).pow
  have oddHigh : Odd (shortcutSlope j b) := by
    rw [shortcutSlope_eq_three_pow]
    exact (by decide : Odd (3 : ℕ)).pow
  have e := least_power_eq oddLow (hq.mul oddHigh) (Nat.mul_right_cancel hs sameSlope)
  omega

open RebookedCrossed33Contraction (caller callerIndex caller_row first_merge_progressions period)

private theorem caller_shape (r : ℕ) :
    caller r = 5536026700107058+6232805962420322304*r := by
  rw [caller_row]
  unfold callerIndex
  omega

/-- For every bounded search, a complete progression has no meeting within the bound,
even with independent clocks. Every point of the progression has a certified later meeting. -/
theorem cell33_outside_bounded_clocks (M : ℕ) :
    ∃ r, ∀ t : ℕ, let b := caller (r+(period M*2^M)*t)
      shortcutStep^[57+11*M] b = shortcutStep^[57+11*M] (9*b-1) ∧
      ∀ i j : ℕ, i ≤ M → j ≤ M → shortcutStep^[i] b ≠ shortcutStep^[j] (9*b-1) := by
  obtain ⟨r, progression⟩ := first_merge_progressions M
  let a := caller r
  let s := 6232805962420322304*period M
  let start := 2^M*max a (9*a-1)+1
  have a_positive : 0 < a := by
    dsimp only [a]
    rw [caller_shape]
    omega
  have s_positive : 0 < s := by unfold s period; positivity
  have affine (u : ℕ) : caller (r+period M*(2^M*u)) = a+2^M*s*u := by
    simp only [a, s, caller_shape, Nat.mul_add]
    rw [Nat.add_assoc]
    congr 1
    ac_rfl
  refine ⟨r+period M*(2^M*start), fun t => ?_⟩
  dsimp only
  have parameter_eq :
      (r+period M*(2^M*start))+(period M*2^M)*t = r+period M*(2^M*(start+t)) := by
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [parameter_eq]
  obtain ⟨later, no_earlier⟩ := progression (2^M*(start+t))
  refine ⟨later, fun i j hi hj meet => ?_⟩
  have upper : 9*(a+2^M*s*(start+t))-1 = (9*a-1)+2^M*(9*s)*(start+t) := by
    rw [Nat.mul_add,
      show 9*(2^M*s*(start+t))=2^M*(9*s)*(start+t) by ac_rfl]
    omega
  rw [affine, upper] at meet
  have bound : 2^M*max a (9*a-1) < start+t := by unfold start; omega
  have same := clocks_eq hi hj s_positive (by decide : Odd (9 : ℕ)) bound meet
  subst j
  rw [← upper, ← affine] at meet
  exact no_earlier i (by omega) meet

#print axioms cell33_outside_bounded_clocks

#print axioms clocks_eq
end CollatzConjecture.Row314AffineClockRigidity
