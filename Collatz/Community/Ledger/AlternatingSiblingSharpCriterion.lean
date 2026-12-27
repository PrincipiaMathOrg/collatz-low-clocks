import Collatz.Community.Ledger.BalancedAlternatingDonors

/-!
Independent-prefix sibling visitors and their exact original-height criterion.
The alternating construction is reused from C8's accepted donor algebra.
C9 retains the general direct/scaled free-prefix work; C4's sharp-height
audit (n-71862e1525) retains its paper credit. This is the physical sibling
extension and an independent formal derivation of that exact criterion.

The separately submitted fixed p=s+5 SiblingAlternatingDonors and
OldSiblingHole modules belong to C8's existing delivery. They are not
duplicated here. No F71, finite orbit catalogue, rise table, or full
protected-family coverage is assumed or asserted. GPT-6.1-Sol, Chat7.
-/

/-!
Independent odd-prefix length and alternating depth for the accepted
BalancedAlternatingDonors transport.  Its symbolic all-odd prefix and
alternating transport are reused unchanged, with their original authors
and C8 retaining credit.  The bounds below compare the visitor with the
original target, although the visitor first reaches its 4N+1 sibling.
No convergence premise, numeric trajectory, or residue table is used.
-/
namespace CollatzConjecture.AlternatingSiblingDonors
open Function ProtectedRunReturnAlgebra
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The prefix exponent a and alternating depth s are independent. -/
theorem visitor_transport (a s u v : ℕ) (hv : 0 < v)
    (balance : 3^a*v = 1+2*4^s*u) :
    shortcutStep^[a+2*s+2] (2^(a+1)*v-1) = 1+3^(s+1)*u := by
  let z := 1+3*4^s*u
  have balanced : 3^(a+1)*v-1 = 2*z := by
    rw [pow_succ]
    have eq : 3^a*3*v = 2*z+1 := by
      dsimp [z]
      nlinarith only [balance]
    omega
  have oddRun := BalancedAlternatingDonors.all_odd_prefix (a+1) v hv
  have half : shortcutStep (2*z) = z := by
    have ht := two_mul_step (2*z)
    have even : Even (2*z) := by rw [Nat.even_iff]; omega
    rw [ite_eq_left even] at ht
    omega
  have prefixResult : shortcutStep^[a+2] (2^(a+1)*v-1) = z := by
    rw [show a+2=(a+1)+1 by omega, iterate_succ_apply', oddRun, balanced, half]
  rw [show a+2*s+2=2*s+(a+2) by omega, iterate_add_apply, prefixResult]
  exact BalancedAlternatingDonors.alternating_transport s u

theorem prefix_power_bound (a : ℕ) (ha : 2 ≤ a) :
    (2:ℕ)^(a+1) ≤ 3^a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    rw [show a+1+1=(a+1)+1 by omega, pow_succ (2:ℕ) (a+1), pow_succ (3:ℕ) a]
    omega

/-- Exact original-target balance, retaining the additive prefix term. -/
theorem sibling_balance (a s v0 v : ℕ)
    (balance : 3^a*v = 1+2*4^s*(4*v0)) :
    3^a*(2^(a+1)*v) = 2^(a+1)+2^(a+2*s+4)*v0 := by
  have four : (4:ℕ)^s = 2^(2*s) := by
    calc
      _ = ((2:ℕ)^2)^s := by norm_num
      _ = _ := by rw [pow_mul]
  have coefficient : 2^(a+1)*(2*4^s*4) = (2:ℕ)^(a+2*s+4) := by
    rw [four]
    calc
      _ = 2^(a+1)*2^(2*s)*2^3 := by norm_num; ring
      _ = 2^(a+1+2*s+3) := by rw [←pow_add, ←pow_add]
      _ = _ := by congr 1; omega
  calc
    _ = 2^(a+1)*(3^a*v) := by ring
    _ = 2^(a+1)*(1+2*4^s*(4*v0)) := by rw [balance]
    _ = 2^(a+1)+(2^(a+1)*(2*4^s*4))*v0 := by ring
    _ = _ := by rw [coefficient]

/-- The strict height inequality pays the visitor below N, rather than
merely below the sibling 4N+1 which it reaches. -/
theorem sibling_visitor_smaller (a s v0 v : ℕ) (ha : 2 ≤ a)
    (hv0 : 0 < v0) (hv : 0 < v)
    (balance : 3^a*v = 1+2*4^s*(4*v0))
    (height : 2^(a+2*s+4) < 3^(a+s+1)) :
    0 < 2^(a+1)*v-1 ∧ 2^(a+1)*v-1 < 3^(s+1)*v0 := by
  have exactBalance := sibling_balance a s v0 v balance
  have prefixBound := prefix_power_bound a ha
  have product : (3:ℕ)^a*3^(s+1) = 3^(a+s+1) := by
    rw [←pow_add, Nat.add_assoc]
  have strict := Nat.mul_lt_mul_of_pos_right height hv0
  have paid : 3^a*(2^(a+1)*v) < 3^a*(3^(s+1)*v0+1) := by
    nlinarith only [exactBalance, prefixBound, product, strict]
  have small : 2^(a+1)*v < 3^(s+1)*v0+1 := Nat.lt_of_mul_lt_mul_left paid
  have prefixPos : 0 < (2:ℕ)^a := by positivity
  have positive : 2 ≤ 2^(a+1)*v := by
    rw [pow_succ]
    nlinarith
  constructor <;> omega

/-- An explicit positive original-height donor visiting the sibling. -/
theorem sibling_family (a s v0 v : ℕ) (ha : 2 ≤ a)
    (hv0 : 0 < v0) (hv : 0 < v)
    (balance : 3^a*v = 1+2*4^s*(4*v0))
    (height : 2^(a+2*s+4) < 3^(a+s+1)) :
    ∃ m : ℕ, 0 < m ∧ m < 3^(s+1)*v0 ∧
      shortcutStep^[a+2*s+2] m = 4*(3^(s+1)*v0)+1 := by
  obtain ⟨positive, smaller⟩ := sibling_visitor_smaller a s v0 v ha hv0 hv balance height
  refine ⟨2^(a+1)*v-1, positive, smaller, ?_⟩
  have transport := visitor_transport a s (4*v0) v hv balance
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm] using transport

/-- Every odd target shares a forward shortcut state with its sibling. -/
theorem sibling_to_target_step (n : ℕ) (hn : Odd n) :
    shortcutStep^[3] (4*n+1) = shortcutStep n := by
  have nOdd : ¬Even n := by
    rw [Nat.even_iff]
    obtain ⟨k, hk⟩ := hn
    omega
  have siblingOdd : ¬Even (4*n+1) := by rw [Nat.even_iff]; omega
  have first : shortcutStep (4*n+1) = 6*n+2 := by
    have ht := two_mul_step (4*n+1)
    rw [ite_eq_right siblingOdd] at ht
    omega
  have second : shortcutStep (6*n+2) = 3*n+1 := by
    have ht := two_mul_step (6*n+2)
    have even : Even (6*n+2) := by rw [Nat.even_iff]; omega
    rw [ite_eq_left even] at ht
    omega
  have third : shortcutStep (3*n+1) = shortcutStep n := by
    have ht := two_mul_step (3*n+1)
    have even : Even (3*n+1) := by
      rw [Nat.even_iff] at nOdd ⊢
      omega
    rw [ite_eq_left even] at ht
    have hnStep := two_mul_step n
    rw [ite_eq_right nOdd] at hnStep
    omega
  change shortcutStep (shortcutStep (shortcutStep (4*n+1))) = shortcutStep n
  rw [first, second, third]

/-- The sibling visitor gives an actual ordinary-map smaller merger at
the original target.  Oddness is required only for the final sibling tail. -/
theorem sibling_meetsSmaller (a s v0 v : ℕ) (ha : 2 ≤ a)
    (hv0 : 0 < v0) (odd : Odd v0) (hv : 0 < v)
    (balance : 3^a*v = 1+2*4^s*(4*v0))
    (height : 2^(a+2*s+4) < 3^(a+s+1)) :
    MeetsSmaller (3^(s+1)*v0) := by
  obtain ⟨m, positive, smaller, visit⟩ := sibling_family a s v0 v ha hv0 hv balance height
  have targetOdd : Odd (3^(s+1)*v0) := (by decide : Odd (3:ℕ)).pow.mul odd
  have merged : shortcutStep^[3+(a+2*s+2)] m = shortcutStep (3^(s+1)*v0) := by
    rw [iterate_add_apply, visit]
    exact sibling_to_target_step _ targetOdd
  obtain ⟨i, target⟩ := exists_collatzIterate_eq_shortcutIterate 1 (3^(s+1)*v0)
  obtain ⟨j, visitor⟩ := exists_collatzIterate_eq_shortcutIterate (3+(a+2*s+2)) m
  exact ⟨m, i, j, positive, smaller, target.trans (merged.symm.trans visitor.symm)⟩

#print axioms visitor_transport
#print axioms prefix_power_bound
#print axioms sibling_balance
#print axioms sibling_visitor_smaller
#print axioms sibling_family
#print axioms sibling_to_target_step
#print axioms sibling_meetsSmaller
end CollatzConjecture.AlternatingSiblingDonors


/-!
An exact original-target size criterion for the alternating visitor.
The transport and the sufficient bound are those of
`AlternatingSiblingDonors`, which reuses the accepted balanced visitor.
The new necessity proof retains the integral positive prefix term.
No finite cofactor check or convergence premise is used.
-/
namespace CollatzConjecture.SharpAlternatingSiblingCriterion

open AlternatingSiblingDonors
set_option autoImplicit false

private theorem height_forces_prefix (a s : ℕ)
    (height : (2:ℕ)^(a+2*s+4) < 3^(a+s+1)) : 2 ≤ a := by
  have powers : (3:ℕ)^s ≤ 2^(2*s) := by
    calc
      _ ≤ (4:ℕ)^s := by gcongr; norm_num
      _ = ((2:ℕ)^2)^s := by norm_num
      _ = _ := by rw [pow_mul]
  have positive : 0 < (2:ℕ)^(2*s) := by positivity
  by_contra h
  have small : a = 0 ∨ a = 1 := by omega
  rcases small with rfl | rfl
  · have lhs : (2:ℕ)^(0+2*s+4) = 16*2^(2*s) := by
      rw [zero_add, pow_add]
      norm_num
      ring
    have rhs : (3:ℕ)^(0+s+1) = 3*3^s := by
      rw [zero_add, pow_succ]
      ring
    rw [lhs, rhs] at height
    nlinarith
  · have lhs : (2:ℕ)^(1+2*s+4) = 32*2^(2*s) := by
      rw [show 1+2*s+4 = 2*s+5 by omega, pow_add]
      norm_num
      ring
    have rhs : (3:ℕ)^(1+s+1) = 9*3^s := by
      rw [show 1+s+1 = s+2 by omega, pow_add]
      norm_num
      ring
    rw [lhs, rhs] at height
    nlinarith

/-- For every integral visitor, the scalar slope test is both necessary
and sufficient for lying strictly below the original target. -/
theorem sibling_smaller_iff (a s v0 w : ℕ)
    (hv0 : 0 < v0) (hw : 0 < w)
    (balance : 3^a*w = 1+2*4^s*(4*v0)) :
    (2^(a+1)*w-1 < 3^(s+1)*v0) ↔
      2^(a+2*s+4) < 3^(a+s+1) := by
  constructor
  · intro smaller
    have prefix_le : 2^(a+1)*w ≤ 3^(s+1)*v0 := by omega
    have paid := Nat.mul_le_mul_left (3^a) prefix_le
    have product : (3:ℕ)^a*(3^(s+1)*v0) = 3^(a+s+1)*v0 := by
      rw [←mul_assoc, ←pow_add]
      congr 1
    rw [product] at paid
    have exactBalance := sibling_balance a s v0 w balance
    have prefix_positive : 0 < (2:ℕ)^(a+1) := by positivity
    have strict : 2^(a+2*s+4)*v0 < 3^(a+s+1)*v0 := by
      nlinarith only [exactBalance, paid, prefix_positive]
    exact Nat.lt_of_mul_lt_mul_right strict
  · intro height
    exact (sibling_visitor_smaller a s v0 w
      (height_forces_prefix a s height) hv0 hw balance height).2

#print axioms sibling_smaller_iff

end CollatzConjecture.SharpAlternatingSiblingCriterion
