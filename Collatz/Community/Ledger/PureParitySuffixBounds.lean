import Mathlib

namespace CollatzConjecture.PureParitySuffixBounds

def oddCount : List Bool → ℕ
  | [] => 0
  | false :: rest => oddCount rest
  | true :: rest => oddCount rest + 1

-- After m shortcut steps, 2^m times the shifted value x+1 is
-- affine in the input shifted value. This is its constant term.
def intercept : List Bool → ℕ
  | [] => 0
  | false :: rest => 3^oddCount rest + 2*intercept rest
  | true :: rest => 2*intercept rest

theorem oddCount_le (word : List Bool) : oddCount word ≤ word.length := by
  induction word with
  | nil => simp [oddCount]
  | cons bit rest ih =>
    cases bit <;> simp only [oddCount,List.length_cons] <;> omega

theorem interceptBounds (word : List Bool) :
    2^word.length ≤ intercept word + 2^oddCount word ∧
      intercept word+3^oddCount word ≤ 3^oddCount word*2^(word.length-oddCount word) := by
  induction word with
  | nil => norm_num [intercept,oddCount]
  | cons bit rest ih =>
    obtain ⟨lower,upper⟩ := ih
    have odds := oddCount_le rest
    cases bit
    · simp only [intercept,oddCount,List.length_cons]
      rw [show rest.length+1-oddCount rest=(rest.length-oddCount rest)+1 by omega,
        pow_succ (2:ℕ) rest.length,pow_succ (2:ℕ) (rest.length-oddCount rest)]
      have p : (2:ℕ)^oddCount rest ≤ 3^oddCount rest :=
        Nat.pow_le_pow_left (by decide) _
      constructor
      · omega
      · calc
          _ = 2*(intercept rest+3^oddCount rest) := by ring
          _ ≤ 2*(3^oddCount rest*2^(rest.length-oddCount rest)) := Nat.mul_le_mul_left _ upper
          _ = _ := by ring
    · simp only [intercept,oddCount,List.length_cons]
      rw [show rest.length+1-(oddCount rest+1)=rest.length-oddCount rest by omega,
        pow_succ (2:ℕ) rest.length,pow_succ (2:ℕ) (oddCount rest),
        pow_succ (3:ℕ) (oddCount rest)]
      constructor
      · omega
      · calc
          _ ≤ 3*(intercept rest+3^oddCount rest) := by omega
          _ ≤ 3*(3^oddCount rest*2^(rest.length-oddCount rest)) := Nat.mul_le_mul_left _ upper
          _ = _ := by ring

theorem differenceBounds (parent donor : List Bool) :
    ((2:ℕ)^parent.length:ℤ) - (2:ℤ)^oddCount parent -
        (3:ℤ)^oddCount donor * (2^(donor.length-oddCount donor)-1) ≤
      (intercept parent:ℤ) - (intercept donor:ℤ) ∧
    (intercept parent:ℤ) - (intercept donor:ℤ) ≤
      (3:ℤ)^oddCount parent * (2^(parent.length-oddCount parent)-1) -
        (2:ℤ)^donor.length + (2:ℤ)^oddCount donor := by
  obtain ⟨pl,pu⟩ := interceptBounds parent
  obtain ⟨dl,du⟩ := interceptBounds donor
  have pl' : (2:ℤ)^parent.length ≤ (intercept parent:ℤ)+(2:ℤ)^oddCount parent := by exact_mod_cast pl
  have dl' : (2:ℤ)^donor.length ≤ (intercept donor:ℤ)+(2:ℤ)^oddCount donor := by exact_mod_cast dl
  have pu' : (intercept parent:ℤ)+(3:ℤ)^oddCount parent ≤
      (3:ℤ)^oddCount parent*2^(parent.length-oddCount parent) := by exact_mod_cast pu
  have du' : (intercept donor:ℤ)+(3:ℤ)^oddCount donor ≤
      (3:ℤ)^oddCount donor*2^(donor.length-oddCount donor) := by exact_mod_cast du
  push_cast
  simp only [mul_sub,mul_one]
  omega

#print axioms oddCount_le
#print axioms interceptBounds
#print axioms differenceBounds
end CollatzConjecture.PureParitySuffixBounds
