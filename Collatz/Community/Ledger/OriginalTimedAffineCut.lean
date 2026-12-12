import Collatz.Community.Ledger.OriginalAffineExcursionFloor

/-! # A compulsory affine vertex at an exact reverse distance

A path begins below a chosen floor and stays under an affine ceiling. Each
branch of its reverse tree must reach the marked affine vertex at the given
age or exceed that ceiling. The certificate checks the two coefficient
inequalities on the entire progression, including its initial member.
-/
namespace CollatzConjecture.OriginalTimedAffineCut

open Function
open private predecessor evaluate from Collatz.Community.Ledger.OriginalAffineExcursionFloor
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 8000

private abbrev Stop (c0 c1 w0 w1 d age a b : ℕ) : Prop :=
  (age=d ∧ a=w0 ∧ b=w1) ∨ (c0<a ∧ c1 ≤ b)

/-- The final four arguments are remaining search depth, reverse age,
current intercept and current stride. Begin at reverse age zero. -/
def inspect (f0 f1 c0 c1 w0 w1 d : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,age,a,b => decide (Stop c0 c1 w0 w1 d age a b)
  | n+1,age,a,b => if Stop c0 c1 w0 w1 d age a b then true else
      decide (f0 ≤ a ∧ f1 ≤ b ∧ b%3=0) &&
      inspect f0 f1 c0 c1 w0 w1 d n (age+1) (2*a) (2*b) &&
      (if (2*a)%3=1 then inspect f0 f1 c0 c1 w0 w1 d n (age+1) ((2*a-1)/3) ((2*b)/3) else true)

private theorem stopped {c0 c1 w0 w1 d age a b t y j : ℕ} (stop : Stop c0 c1 w0 w1 d age a b)
    (bounded : T^[j] y ≤ c0+c1*t) (arrival : T^[j] y=a+b*t) :
    ∃ i, j+age=i+d ∧ T^[i] y=w0+w1*t := by
  rcases stop with ⟨rfl,rfl,rfl⟩ | ⟨above,stride⟩
  · exact ⟨j,rfl,arrival⟩
  · have large : c0+c1*t<a+b*t := Nat.add_lt_add_of_lt_of_le above (Nat.mul_le_mul_right t stride)
    exact (large.not_ge (arrival ▸ bounded)).elim

private theorem walk {f0 f1 c0 c1 w0 w1 d n age a b t y j : ℕ}
    (check : inspect f0 f1 c0 c1 w0 w1 d n age a b=true) (cheap : y<f0+f1*t)
    (cap : ∀ i ≤ j, T^[i] y ≤ c0+c1*t) (arrival : T^[j] y=a+b*t) :
    ∃ i, j+age=i+d ∧ T^[i] y=w0+w1*t := by
  induction n generalizing age a b j with
  | zero =>
    exact stopped (by simpa only [inspect,decide_eq_true_eq] using check) (cap j le_rfl) arrival
  | succ n ih =>
    rw [inspect] at check
    split at check <;> rename_i endHere
    · exact stopped endHere (cap j le_rfl) arrival
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨lo,sc,digits⟩,even⟩,odd⟩:=check
      cases j with
      | zero =>
        change y=a+b*t at arrival
        exact (cheap.not_ge (arrival ▸ evaluate ⟨lo,sc⟩ t)).elim
      | succ j =>
        have step : T (T^[j] y)=a+b*t := by simpa only [iterate_succ_apply'] using arrival
        have prior (i : ℕ) (hi : i ≤ j) := cap i (hi.trans (Nat.le_succ j))
        have branch : ∃ i, j+(age+1)=i+d ∧ T^[i] y=w0+w1*t := by
          rcases predecessor step digits with left|⟨phase,right⟩
          · exact ih even prior left
          · rw [ite_eq_left phase] at odd
            exact ih odd prior right
        obtain ⟨i,clock,marked⟩:=branch
        exact ⟨i,by omega,marked⟩

/-- A bounded ordinary orbit that reaches `a+b*t` from below the floor
must have visited the marked value exactly `d` steps before its arrival. -/
theorem sound {f0 f1 c0 c1 w0 w1 d n a b t y j : ℕ}
    (check : inspect f0 f1 c0 c1 w0 w1 d n 0 a b=true) (cheap : y<f0+f1*t)
    (cap : ∀ i ≤ j, T^[i] y ≤ c0+c1*t) (arrival : T^[j] y=a+b*t) :
    ∃ i, j=i+d ∧ T^[i] y=w0+w1*t := by
  simpa only [Nat.add_zero] using walk check cheap cap arrival

#print axioms sound
end CollatzConjecture.OriginalTimedAffineCut
