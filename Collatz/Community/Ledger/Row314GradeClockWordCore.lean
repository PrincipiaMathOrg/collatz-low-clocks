import Collatz.Community.Ledger.ThreeGradeLadder
import Mathlib.Tactic.Ring

namespace CollatzConjecture.Row314GradeClockWordCore
open Function

/-- The observed parity word from an ordinary shortcut state. -/
def observed : ℕ → ℕ → List Bool
  | 0,_ => []
  | k+1,n => decide (n%2=1) :: observed k (shortcutStep n)

def oddCount : List Bool → ℕ
  | [] => 0
  | b::w => (if b then 1 else 0)+oddCount w

/-- On appending a first odd step, add the subsequent odd multiplier to
its affine numerator; doubling propagates every subsequent offset. -/
def offset : List Bool → ℕ
  | [] => 0
  | b::w => (if b then 3^(oddCount w) else 0)+2*offset w

abbrev numerator (w : List Bool) (n : ℕ) : ℕ := 3^(oddCount w)*n+offset w

private theorem odd_pow_mod (k : ℕ) : (3:ℕ)^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

private theorem numerator_first {b : Bool} {w : List Bool} {n : ℕ}
    (parity : decide (n%2=1)=b) : numerator (b::w) n=2*numerator w (shortcutStep n) := by
  cases b with
  | false =>
    have even : n%2=0 := by simp at parity; omega
    have half : 2*shortcutStep n=n := by
      rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr even)]
      omega
    simp only [numerator,oddCount,offset,Bool.false_eq_true,ite_false,zero_add]
    conv_lhs => rw [← half]
    ring
  | true =>
    have odd : n%2=1 := of_decide_eq_true parity
    have multiple : 2*shortcutStep n=3*n+1 := by
      rw [shortcutStep,ite_eq_right (Nat.not_even_iff.mpr odd)]
      omega
    simp only [numerator,oddCount,offset,ite_true]
    rw [pow_add,pow_one]
    calc
      _ = 3^(oddCount w)*(3*n+1)+2*offset w := by ring
      _ = _ := by rw [← multiple]; ring

/-- The exact ordinary numerator identity, without synthetic parity choices. -/
theorem actual_numerator (k n : ℕ) :
    2^k*shortcutStep^[k] n=numerator (observed k n) n := by
  induction k generalizing n with
  | zero => simp [observed,numerator,offset,oddCount]
  | succ k ih =>
    rw [observed,numerator_first rfl,iterate_succ_apply,←ih,pow_succ]
    ring

private theorem parity_of_even_numerator {b : Bool} {w : List Bool} {n : ℕ}
    (even : 2 ∣ numerator (b::w) n) : decide (n%2=1)=b := by
  have evenMod := Nat.mod_eq_zero_of_dvd even
  cases b with
  | false =>
    simp only [numerator,oddCount,offset,Bool.false_eq_true,ite_false,zero_add] at evenMod
    rw [Nat.add_mul_mod_self_left,Nat.mul_mod,odd_pow_mod,Nat.one_mul,Nat.mod_mod] at evenMod
    simp [evenMod]
  | true =>
    simp only [numerator,oddCount,offset,ite_true] at evenMod
    rw [←Nat.add_assoc,Nat.add_mul_mod_self_left,Nat.add_mod,Nat.mul_mod,odd_pow_mod,
      odd_pow_mod,Nat.one_mul,Nat.mod_mod] at evenMod
    exact decide_eq_true_eq.mpr (by omega)

/-- Integrality of the affine denominator is enough to realize the entire
prescribed physical ordinary word, not merely its terminal polynomial. -/
theorem word_realized (w : List Bool) (n : ℕ) (divisible : 2^w.length ∣ numerator w n) :
    observed w.length n=w ∧ 2^w.length*shortcutStep^[w.length] n=numerator w n := by
  induction w generalizing n with
  | nil => simp [observed,numerator,offset,oddCount]
  | cons b w ih =>
    have even : 2 ∣ numerator (b::w) n := by
      apply (pow_dvd_pow 2 (show 1≤(b::w).length by simp)).trans
      exact divisible
    have parity := parity_of_even_numerator even
    have factor := numerator_first (w:=w) parity
    have reduced : 2^w.length ∣ numerator w (shortcutStep n) := by
      rw [factor,List.length_cons,pow_succ'] at divisible
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<(2:ℕ)) divisible
    obtain ⟨word,_⟩ := ih (shortcutStep n) reduced
    have complete : observed (b::w).length n=b::w := by simp [observed,parity,word]
    refine ⟨complete,?_⟩
    calc
      _ = numerator (observed (b::w).length n) n := actual_numerator _ _
      _ = _ := by rw [complete]

#print axioms actual_numerator
#print axioms word_realized
end CollatzConjecture.Row314GradeClockWordCore
