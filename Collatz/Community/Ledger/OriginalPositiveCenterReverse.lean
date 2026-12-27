import Mathlib

/-! # Reverse certificate at the two positive centers

The depth records the binary denominator remaining in a virtual target.
The odd branch uses the numerator condition for an ordinary inverse step.
The four roots cover both original arms above the centers one and nineteen.
-/
namespace CollatzConjecture.OriginalPositiveCenterReverse

def base (sector : Bool) : ℕ := if sector then 19 else 1
def cut (sector : Bool) : ℕ := if sector then 2 else 1
def degree (arm : Bool) : ℕ := if arm then 19 else 22

def initial : Bool → Bool → ℕ
  | false, false => 33456544537
  | false, true => 1259015387
  | true, false => 157943040509
  | true, true => 5859684295

/-- The small leaves retain the exact odd count spent in the binary suffix. -/
def Leaf : Bool → Bool → ℕ → ℕ → Prop
  | false, false, n, o => 4<n ∨ n=2 ∧ o=21
  | false, true, n, o => 4<n ∨ (n=2 ∨ n=4) ∧ o=17
  | true, false, n, o => 128<n ∨ n=44 ∧ o=20
  | true, true, n, o => 128<n ∨ (n=125 ∨ n=126 ∨ n=128) ∧ o=16

instance (s a : Bool) (n o : ℕ) : Decidable (Leaf s a n o) := by
  cases s <;> cases a <;> unfold Leaf <;> infer_instance

/-- A short path ending before the cut is tested at its current denominator. -/
def Short (s a : Bool) (d n o : ℕ) : Prop :=
  n%9=2^d%9 → 2^d*base s≤n ∧ 2^(d+cut s)*3^o≤3^(degree a)

instance (s a : Bool) (d n o : ℕ) : Decidable (Short s a d n o) := by
  unfold Short
  infer_instance

def inspect (s a : Bool) : ℕ → ℕ → ℕ → Bool
  | 0,n,o => decide (Leaf s a n o)
  | d+1,n,o => decide (Short s a (d+1) n o) && inspect s a d n o &&
      (if n%3=2^d%3 then decide (2^d≤n) && inspect s a d ((n-2^d)/3) (o+1) else true)

theorem unpack {s a : Bool} {d n o : ℕ} (h : inspect s a (d+1) n o=true) :
    Short s a (d+1) n o ∧ inspect s a d n o=true ∧
    (n%3=2^d%3 → 2^d≤n ∧ inspect s a d ((n-2^d)/3) (o+1)=true) := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro phase
  simpa [phase] using h.2

theorem leaf_of_check {s a : Bool} {n o : ℕ} (h : inspect s a 0 n o=true) : Leaf s a n o := by
  simpa only [inspect,decide_eq_true_eq] using h

theorem leaf_positive {s a : Bool} {n o : ℕ} (h : Leaf s a n o) : 0<n := by
  cases s <;> cases a <;> simp only [Leaf] at h <;> omega

theorem initial_scale (s a : Bool) : 2^(cut s)*initial s a≤(base s+2)*3^(degree a) := by
  cases s <;> cases a <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem certificate (s a : Bool) : inspect s a (30-cut s) (initial s a) 0=true := by
  cases s <;> cases a <;> decide +kernel

end CollatzConjecture.OriginalPositiveCenterReverse
