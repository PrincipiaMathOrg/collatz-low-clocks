import Collatz.Community.Ledger.ScaledSignedPeriodicPump

namespace CollatzConjecture.PureSignedOffsetShape
open Function ScaledSignedPeriodicPump

def evenClocks : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, x => (if x%2=0 then 1 else 0) + evenClocks n (step 1 x)

private theorem negative_step (x : ℤ) (hx : x < 0) : step 1 x < 0 := by
  unfold step
  split <;> omega

private theorem oneMagnitude (x : ℤ) (hx : x < 0) :
    -x ≤ (2:ℤ)^(if x%2=0 then (1:ℕ) else 0) * -(step 1 x) := by
  by_cases h : x%2=0
  · simp only [h, if_true, pow_one, step]
    omega
  · simp only [h, if_false, pow_zero, one_mul, step]
    omega

theorem signedMagnitude (n : ℕ) (x : ℤ) (hx : x < 0) :
    -x ≤ (2:ℤ)^(evenClocks n x) * -((step 1)^[n] x) := by
  induction n generalizing x with
  | zero => simp [evenClocks]
  | succ n ih =>
    rw [evenClocks, pow_add, iterate_succ_apply]
    calc
      -x ≤ (2:ℤ)^(if x%2=0 then (1:ℕ) else 0) * -(step 1 x) :=
        oneMagnitude x hx
      _ ≤ (2:ℤ)^(if x%2=0 then (1:ℕ) else 0) *
          (2^(evenClocks n (step 1 x)) * -((step 1)^[n] (step 1 x))) :=
        mul_le_mul_of_nonneg_left (ih (step 1 x) (negative_step x hx))
          (by positivity)
      _ = _ := by rw [mul_assoc]

theorem inverseBound (n d : ℕ) (hd : 0 < d)
    (arrives : (step 1)^[n] (-(d:ℤ)) = -1) :
    (d:ℤ) ≤ (2:ℤ)^(evenClocks n (-(d:ℤ))) := by
  have h := signedMagnitude n (-(d:ℤ)) (by exact neg_neg_of_pos (by exact_mod_cast hd))
  simpa [arrives] using h

theorem signedExit (a d v : ℕ) (h : d ≤ 2^a*v) :
    ((shortcutStep^[a] (2^a*v-d) : ℕ) : ℤ) =
      (step 1)^[a] (-(d:ℤ)) + slope 1 a (-(d:ℤ))*(v:ℤ) := by
  have phys := physicalIterate 0 a (2^a*v-d)
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at phys
  have repr : (((2^a*v-d : ℕ) : ℤ)) = -(d:ℤ)+2^a*(v:ℤ) := by
    push_cast [Nat.cast_sub h]
    ring
  rw [repr, shift] at phys
  exact phys.symm

theorem fixedOffsetExits (a d : ℕ) (h : d < 2^a) :
    ((shortcutStep^[a] (2^a-d) : ℕ) : ℤ) =
      (step 1)^[a] (-(d:ℤ)) + slope 1 a (-(d:ℤ)) ∧
    ((shortcutStep^[a] (9*(2^a-d)-1) : ℕ) : ℤ) =
      (step 1)^[a] (-((9*d+1 : ℕ) : ℤ)) + 9*slope 1 a (-((9*d+1 : ℕ) : ℤ)) := by
  have low : d≤2^a*1 := by simpa using h.le
  have high : 9*d+1≤2^a*9 := by omega
  have input : 9*(2^a-d)-1=2^a*9-(9*d+1) := by omega
  constructor
  · simpa using signedExit a d 1 low
  · rw [input, signedExit a (9*d+1) 9 high]
    push_cast
    ring

#print axioms signedMagnitude
#print axioms inverseBound
#print axioms signedExit
#print axioms fixedOffsetExits
end CollatzConjecture.PureSignedOffsetShape
