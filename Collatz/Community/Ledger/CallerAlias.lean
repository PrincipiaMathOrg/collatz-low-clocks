import Collatz.Ledger.MixedResiduesMore

/-!
# Two callers with the same 5-side

The later caller 16*m+1 on odd m has the same 5-side as m. The 3-sides
give the trit-1 instance of the one-sided sixfold comparison. The common
5-side persists at every iterate, with explicit clocks and a size bound.
-/

namespace CollatzConjecture.CallerAlias
open Function

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def later (m : ℕ) : ℕ := 16*m + 1

def fee (b : ℕ → ℤ) (m : ℕ) : ℤ := b (3*m) - b (5*m)

private theorem ev (x y : ℕ) (e : x = 2*y) : shortcutStep x = y := by
  rw [shortcutStep, ite_eq_left (show Even x by rw [Nat.even_iff]; omega)]
  omega

private theorem od (x y : ℕ) (a : x%2 = 1) (e : 3*x+1 = 2*y) :
    shortcutStep x = y := by
  rw [shortcutStep, ite_eq_right (show ¬Even x by rw [Nat.even_iff]; omega)]
  omega

theorem five (m : ℕ) (h : m%2=1) :
    shortcutStep^[5] (5 * later m) = shortcutStep (5*m) := by
  conv => lhs; unfold later
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (5 * (16*m+1)))))) = _
  rw [od (5 * (16*m+1)) (120*m+8) (by omega) (by omega),
      ev (120*m+8) (60*m+4) (by omega),
      ev (60*m+4) (30*m+2) (by omega),
      ev (30*m+2) (15*m+1) (by omega),
      ev (15*m+1) ((15*m+1)/2) (by omega),
      od (5*m) ((15*m+1)/2) (by omega) (by omega)]

theorem three (m : ℕ) :
    shortcutStep^[4] (3 * later m) = shortcutStep (18*m+1) := by
  unfold later
  change shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (3 * (16*m+1))))) = _
  rw [od (3 * (16*m+1)) (72*m+5) (by omega) (by omega),
      od (72*m+5) (108*m+8) (by omega) (by omega),
      ev (108*m+8) (54*m+4) (by omega),
      ev (54*m+4) (27*m+2) (by omega),
      od (18*m+1) (27*m+2) (by omega) (by omega)]

theorem clocks (m k : ℕ) (h : m%2=1) :
    shortcutStep^[4*k+1] (5 * later^[k] m) = shortcutStep (5*m) ∧
    later^[k] m % 2 = 1 ∧ 16^k * m ≤ later^[k] m := by
  induction k with
  | zero => simp [h]
  | succ k ih =>
    rw [show later^[k+1] m = later (later^[k] m) from iterate_succ_apply' later k m,pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [show 4*(k+1)+1 = 4*k+5 by omega, iterate_add_apply,
         five _ ih.2.1]
      rw [iterate_succ_apply] at ih
      exact ih.1
    · unfold later
      omega
    · rw [Nat.mul_comm (16^k) 16, Nat.mul_assoc]
      change 16 * (16^k*m) ≤ 16 * later^[k] m + 1
      omega

theorem triple (m : ℕ) :
    shortcutStep^[12] (3 * later^[3] m) = 729*m + 49 := by
  rw [show 3 * later^[3] m = 12288*m+819 by
    change 3 * later (later (later m)) = _
    unfold later
    omega]
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (12288*m+819)))))))))))) = _
  rw [od (12288*m+819) (18432*m+1229) (by omega) (by omega),
      od (18432*m+1229) (27648*m+1844) (by omega) (by omega),
      ev (27648*m+1844) (13824*m+922) (by omega),
      ev (13824*m+922) (6912*m+461) (by omega),
      od (6912*m+461) (10368*m+692) (by omega) (by omega),
      ev (10368*m+692) (5184*m+346) (by omega),
      ev (5184*m+346) (2592*m+173) (by omega),
      od (2592*m+173) (3888*m+260) (by omega) (by omega),
      ev (3888*m+260) (1944*m+130) (by omega),
      ev (1944*m+130) (972*m+65) (by omega),
      od (972*m+65) (1458*m+98) (by omega) (by omega),
      ev (1458*m+98) (729*m+49) (by omega)]

/-- At all depths at least three, both arms have a witness below one
sixteenth of the arm. The witnesses need not coincide. -/
theorem cheap (m k : ℕ) (h : m%2 = 1) :
    16 * (5 * later^[k+2] m) < 5 * later^[k+3] m ∧
    shortcutStep^[5] (5 * later^[k+3] m) = shortcutStep (5 * later^[k+2] m) ∧
    16 * shortcutStep^[12] (3 * later^[k+3] m) < 3 * later^[k+3] m := by
  have a : later^[k+3] m = later (later^[k+2] m) := iterate_succ_apply' later (k+2) m
  refine ⟨?_, ?_, ?_⟩
  · rw [a]
    change 16 * (5 * later^[k+2] m) < 5 * (16 * later^[k+2] m + 1)
    omega
  · rw [a]
    exact five _ (clocks m (k+2) h).2.1
  · rw [Nat.add_comm k 3, iterate_add_apply, triple]
    generalize later^[k] m = x
    change 16 * (729*x+49) < 3 * later (later (later x))
    unfold later
    omega

private theorem same (b : ℕ → ℤ) (inv : ∀ x, b x = b (shortcutStep x)) (x k : ℕ) :
    b x = b (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ← inv, ← ih]

theorem cancel (b : ℕ → ℤ) (inv : ∀ x, b x = b (shortcutStep x))
    (m k : ℕ) (h : m%2=1) :
    fee b m - fee b (later^[k] m) = b (3*m) - b (3*later^[k] m) := by
  have e := same b inv (5*later^[k] m) (4*k+1)
  rw [(clocks m k h).1, ← inv] at e
  unfold fee
  rw [e]
  ring

theorem drop_eq (b : ℕ → ℤ) (inv : ∀ x, b x = b (shortcutStep x))
    (m : ℕ) (h : m%2=1) :
    fee b m - fee b (later m) = b (3*m) - b (18*m+1) := by
  have a := same b inv (3*later m) 4
  rw [three, ← inv] at a
  have e := cancel b inv m 1 h
  rw [iterate_one, a] at e
  exact e

end CollatzConjecture.CallerAlias

#print axioms CollatzConjecture.CallerAlias.five
#print axioms CollatzConjecture.CallerAlias.three
#print axioms CollatzConjecture.CallerAlias.clocks
#print axioms CollatzConjecture.CallerAlias.triple
#print axioms CollatzConjecture.CallerAlias.cheap
#print axioms CollatzConjecture.CallerAlias.cancel
#print axioms CollatzConjecture.CallerAlias.drop_eq
