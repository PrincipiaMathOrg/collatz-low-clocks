import Collatz.Community.Ledger.FiniteAffineDescent

/-! Replay an entire bounded affine search directly in the kernel.
The certificate consists only of a split-depth budget and a point-clock
budget. No serialized tree, external enumeration or census is trusted.
This uses the existing affine, point-descent and split soundness lemmas.
All original authors retain credit. GPT-6.1-Sol. -/
namespace CollatzConjecture.FiniteAffineDescent.Budget
set_option autoImplicit false
set_option maxRecDepth 100000

def verify : ℕ → ℕ → State → Bool
  | 0,clock,s => check (.point clock) s
  | depth+1,clock,s =>
    if check Tree.leaf s then true
    else verify depth clock (left s) && verify depth clock (right s)

theorem verify_sound (depth clock : ℕ) (s : State)
    (checked : verify depth clock s = true) : Good s := by
  induction depth generalizing s with
  | zero => exact check_sound (.point clock) s checked
  | succ depth ih =>
    by_cases leaf : check Tree.leaf s = true
    · exact check_sound Tree.leaf s leaf
    · have noleaf : check Tree.leaf s = false := Bool.eq_false_iff.mpr leaf
      rw [verify,noleaf] at checked
      simp only [Bool.false_eq_true,if_false,Bool.and_eq_true] at checked
      exact split_good s (ih _ checked.1) (ih _ checked.2)

#print axioms verify_sound
end CollatzConjecture.FiniteAffineDescent.Budget
