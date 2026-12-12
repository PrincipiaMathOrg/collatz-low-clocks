import Collatz.Ledger.MixedResiduesMore

/-! # An exact affine floor and excursion height for ordinary arrivals

The coefficients of the source floor and the required height are independent.
A reverse branch may stop at equality with the height. At every other node,
the floor excludes a trajectory that has already run out of steps.
-/
namespace CollatzConjecture.OriginalAffineExcursionFloor

open Function
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 8000

/-- The current value is `a+b*t`, the source floor is `f0+f1*t`, and
the required excursion height is `h0+h1*t`. -/
def inspect (f0 f1 h0 h1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,a,b => decide (h0 ≤ a ∧ h1 ≤ b)
  | n+1,a,b => if h0 ≤ a ∧ h1 ≤ b then true else
      decide (f0 ≤ a ∧ f1 ≤ b ∧ b%3=0) &&
      inspect f0 f1 h0 h1 n (2*a) (2*b) &&
      (if (2*a)%3=1 then inspect f0 f1 h0 h1 n ((2*a-1)/3) ((2*b)/3) else true)

private theorem evaluate {c d a b : ℕ} (low : c ≤ a ∧ d ≤ b) (t : ℕ) :
    c+d*t ≤ a+b*t := Nat.add_le_add low.1 (Nat.mul_le_mul_right t low.2)

private theorem predecessor {x a b t : ℕ} (edge : T x=a+b*t) (unit : b%3=0) :
    x=2*a+(2*b)*t ∨ (2*a)%3=1 ∧ x=(2*a-1)/3+((2*b)/3)*t := by
  by_cases par : Even x
  · left
    have value : x=2*T x := by rw [shortcutStep,ite_eq_left par];rw [Nat.even_iff] at par;omega
    rw [value,edge];ring
  · have value : 3*x+1=2*T x := by rw [shortcutStep,ite_eq_right par];rw [Nat.even_iff] at par;omega
    obtain ⟨q,bq⟩:=Nat.dvd_of_mod_eq_zero unit
    have balance : 3*x+1=2*a+3*((2*q)*t) := by rw [value,edge,bq];ring
    have phase : (2*a)%3=1 := by omega
    have part : 2*a=3*((2*a-1)/3)+1 := by omega
    refine Or.inr ⟨phase,?_⟩
    rw [show 2*b=3*(2*q) by rw [bq];ring,Nat.mul_div_cancel_left _ (by decide : 0<3)]
    omega

/-- Every ordinary arrival from strictly below the given affine floor attains
at least the prescribed affine height in the last `n` steps. This also covers
arrivals shorter than `n`. -/
theorem sound {f0 f1 h0 h1 n a b t y j : ℕ} (check : inspect f0 f1 h0 h1 n a b=true)
    (cheap : y<f0+f1*t) (arrival : T^[j] y=a+b*t) :
    ∃ i ≤ j, j ≤ i+n ∧ h0+h1*t ≤ T^[i] y := by
  induction n generalizing a b j with
  | zero =>
    have high : h0 ≤ a ∧ h1 ≤ b := by simpa only [inspect,decide_eq_true_eq] using check
    exact ⟨j,le_rfl,le_rfl,arrival ▸ evaluate high t⟩
  | succ n ih =>
    rw [inspect] at check
    split at check <;> rename_i high
    · exact ⟨j,le_rfl,Nat.le_add_right ..,arrival ▸ evaluate high t⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨f,g,unit⟩,even⟩,odd⟩:=check
      cases j with
      | zero =>
        change y=a+b*t at arrival
        exact (cheap.not_ge (arrival ▸ evaluate ⟨f,g⟩ t)).elim
      | succ j =>
        have one : T (T^[j] y)=a+b*t := by simpa only [iterate_succ_apply'] using arrival
        have reach : ∃ i ≤ j, j ≤ i+n ∧ h0+h1*t ≤ T^[i] y := by
          rcases predecessor one unit with left|⟨phase,right⟩
          · exact ih even left
          · rw [ite_eq_left phase] at odd
            exact ih odd right
        obtain ⟨i,prior,late,height⟩:=reach
        exact ⟨i,by omega,by omega,height⟩

#print axioms sound
end CollatzConjecture.OriginalAffineExcursionFloor
