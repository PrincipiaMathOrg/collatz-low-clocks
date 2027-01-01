import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.Row314OriginalPeriodicAnchors

namespace CollatzConjecture.Row314DyadicPortComparison
open Row314OriginalPeriodicAnchors

/-- Evaluate an ordinary shortcut prefix and its exact affine multiplier. -/
def reading : ℕ → ℕ → ℕ × ℕ
  | 0,x => (x,1)
  | h+1,x =>
    let r := reading h (shortcutStep x)
    (r.1, (if Even x then 1 else 3)*r.2)

set_option exponentiation.threshold 4096

private theorem reading_value (h x : ℕ) : (reading h x).1 = shortcutStep^[h] x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => exact ih (shortcutStep x)

private theorem step_add (x t : ℕ) :
    shortcutStep (x+2*t) = shortcutStep x + (if Even x then 1 else 3)*t := by
  have he : Even (x+2*t) ↔ Even x := by simp only [Nat.even_iff]; omega
  simp only [shortcutStep, he]
  split_ifs <;> omega

private theorem lifted (h x t : ℕ) :
    shortcutStep^[h] (x+2^h*t) = (reading h x).1 + (reading h x).2*t := by
  induction h generalizing x t with
  | zero => simp [reading]
  | succ h ih =>
    rw [Function.iterate_succ_apply, pow_succ,
        show x+2^h*2*t = x+2*(2^h*t) by ring,step_add]
    rw [show (if Even x then 1 else 3)*(2^h*t) = 2^h*((if Even x then 1 else 3)*t) by ring, ih]
    simp only [reading]
    ring

/-- A price test on the least member and the coefficient of a whole progression. -/
def funded (a d x z h : ℕ) : Bool :=
  let r := reading h x
  decide (0 < r.1 ∧ 2^1029*r.1 ≤ a ∧ z = 2^h*(z/2^h) ∧
    2^1029*(r.2*(z/2^h)) ≤ d)

theorem physical {a d x z h : ℕ} (cert : funded a d x z h = true) (t : ℕ) :
    At (2^1029) (a+d*t) (x+z*t) := by
  simp only [funded,decide_eq_true_eq] at cert
  obtain ⟨pos,base,per,step⟩ := cert
  let y := (reading h x).1 + ((reading h x).2*(z/2^h))*t
  have py : 0 < y := Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  have cy : 2^1029*y ≤ a+d*t := by
    dsimp [y]
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add base (Nat.mul_le_mul_right t step)
  apply of_hit (i:=h) py cy
  calc
    shortcutStep^[h] (x+z*t) = shortcutStep^[h] (x+2^h*((z/2^h)*t)) := by
      congr 2
      rw [← Nat.mul_assoc, ← per]
    _ = y := by rw [lifted]; simp only [y,Nat.mul_assoc]

theorem original {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P)
    (r m i j : ℕ) (lo : funded (82+576*r) (576*m) (82+576*r) (576*m) i)
    (hi : funded (82+576*r) (576*m) (9*(82+576*r)-1) (9*(576*m)) j) (t : ℕ)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*(r+m*t))) :
    ThreeLowPairRank.Q P (82+576*(r+m*t)) := by
  have eq : 82+576*(r+m*t) = 82+576*r+(576*m)*t := by ring
  have upper : 9*(82+576*(r+m*t))-1 = 9*(82+576*r)-1+(9*(576*m))*t := by
    rw [eq,Nat.mul_add,←Nat.mul_assoc]
    omega
  apply three inv (r+m*t) below
  · rw [eq]
    exact physical lo t
  · rw [upper,eq]
    exact physical hi t

#print axioms physical
#print axioms original
end CollatzConjecture.Row314DyadicPortComparison
