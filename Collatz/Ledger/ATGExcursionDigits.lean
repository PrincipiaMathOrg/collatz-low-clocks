import Collatz.Ledger.ATGExcursionState

/-!
# Parallel arithmetic on 32-bit digits of an unbounded natural number

The upper bit is reserved so that adding two values and a rounding
unit never carries into the next position. The shift extracts the
rounded average only in the presence of the repeated low-bit mask.
-/

namespace CollatzConjecture.ATGExcursionDigits

abbrev base : ℕ := 4294967296
abbrev guard : ℕ := 2147483648

def digit (x i : ℕ) := (x >>> (i*32)) % base
def Clean (x n : ℕ) := ∀ i < n, digit x i < guard
def fence (n : ℕ) := ((1:ℕ) <<< (n*32))-1
def ones (n : ℕ) := fence n / 4294967295
def mask (n : ℕ) := ones n * 2147483647
def average (n x : ℕ) := ((x+ones n) >>> 1) &&& mask n
def low (n x : ℕ) := x &&& fence n

theorem base_pow (n : ℕ) : 2^(n*32) = base^n := by
  rw [Nat.mul_comm, pow_mul]
  rfl

theorem digit_div (x i : ℕ) : digit x i = x / base^i % base := by
  rw [digit, Nat.shiftRight_eq_div_pow, base_pow]

theorem digit_zero (x : ℕ) : digit x 0 = x % base := by simp [digit]

theorem digit_succ (x i : ℕ) : digit x (i+1) = digit (x/base) i := by
  rw [digit_div, digit_div, pow_succ', Nat.div_div_eq_div_mul]

theorem down (x d i : ℕ) :
    digit (x >>> (d*32)) i = digit x (d+i) := by
  rw [digit, digit, ← Nat.shiftRight_add, Nat.add_mul]

theorem up (x d i : ℕ) :
    digit (x <<< (d*32)) (d+i) = digit x i := by
  rw [digit_div, digit_div, Nat.shiftLeft_eq, base_pow, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (by positivity)]

theorem up_small (x : ℕ) {d i : ℕ} (h : i < d) : digit (x <<< (d*32)) i = 0 := by
  have he : d = (i+1)+(d-(i+1)) := (Nat.add_sub_of_le h).symm
  rw [digit_div, Nat.shiftLeft_eq, base_pow, he, pow_add, pow_succ, ← mul_assoc,
    ← mul_assoc, mul_right_comm x (base^i), mul_right_comm _ (base^i),
    Nat.mul_div_cancel _ (by positivity), mul_right_comm, Nat.mul_mod_left]

theorem fence_eq (n : ℕ) : fence n = base^n-1 := by
  rw [fence, Nat.shiftLeft_eq, base_pow, one_mul]

theorem ones_eq (n : ℕ) : ones n * 4294967295 + 1 = base^n := by
  suffices ∃ a, a * 4294967295 + 1 = base^n by
    obtain ⟨a,ha⟩ := this
    rw [ones, fence_eq, ← ha, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨1+base*a,?_⟩
    rw [pow_succ', ← ha]
    unfold base
    ring

theorem ones_succ (n : ℕ) : ones (n+1) = 1+base*ones n := by
  have h := ones_eq (n+1)
  rw [pow_succ', ← ones_eq n] at h
  unfold base at *
  omega

theorem digit_repeat (d : ℕ) (hd : d < base) (n : ℕ) {i : ℕ} (hi : i < n) :
    digit (ones n*d) i = d := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [ones_succ, add_mul, one_mul, mul_assoc]
    cases i with
    | zero => rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    | succ i =>
      rw [digit_succ, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hd, zero_add]
      exact ih (by omega)

theorem digit_ones (n : ℕ) {i : ℕ} (hi : i < n) : digit (ones n) i = 1 := by
  simpa using digit_repeat 1 (by decide) n hi

theorem low_eq (n x : ℕ) : low n x = x % base^n := by
  rw [low, fence, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, base_pow]

theorem low_lt (n x : ℕ) : low n x < base^n := by
  rw [low_eq]
  exact Nat.mod_lt _ (by positivity)

theorem digit_low (x n : ℕ) {i : ℕ} (hi : i < n) : digit (low n x) i = digit x i := by
  rw [digit_div, digit_div, low_eq]
  have hd : base^i*base ∣ base^n := by rw [← pow_succ]; exact pow_dvd_pow _ hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ hd]

theorem insert_top (v x n : ℕ) (hv : v < base) (hx : x < base^n) :
    digit ((v <<< (n*32))+x) n = v := by
  rw [digit_div, Nat.shiftLeft_eq, base_pow, add_comm,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add, Nat.mod_eq_of_lt hv]

theorem insert_low (v x n : ℕ) {i : ℕ} (hi : i < n) :
    digit ((v <<< (n*32))+x) i = digit x i := by
  rw [← digit_low _ n hi, low_eq, Nat.shiftLeft_eq, base_pow, add_comm,
    Nat.add_mul_mod_self_right, ← low_eq, digit_low x n hi]

theorem digit_and (a b i : ℕ) :
    digit (a &&& b) i = (digit a i &&& digit b i) := by
  simp only [digit, Nat.shiftRight_and_distrib]
  change (_ % 2^32) = (_ % 2^32 &&& _ % 2^32)
  exact Nat.and_mod_two_pow

theorem no_carry {a b c n : ℕ}
    (h : ∀ i < n, digit a i + digit b i + digit c i < base) :
    ((a+b+c) >>> (n*32)) =
      (a >>> (n*32)) + (b >>> (n*32)) + (c >>> (n*32)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := h n (Nat.lt_succ_self _)
    unfold digit base at hp
    rw [Nat.succ_mul]
    simp only [Nat.shiftRight_add _ (n*32) 32, ih (fun i hi => h i (by omega)),
      Nat.shiftRight_eq_div_pow _ 32]
    norm_num
    omega

theorem two_add {a b i : ℕ} (h : ∀ j ≤ i, digit a j + digit b j < base) :
    digit (a+b) i = digit a i + digit b i := by
  have hf : ∀ j < i, digit a j+digit b j+digit 0 j < base := by
    intro j hj
    rw [digit_div 0, Nat.zero_div, Nat.zero_mod, add_zero]
    exact h j hj.le
  have he := no_carry hf
  rw [add_zero, Nat.shiftRight_eq_div_pow 0, Nat.zero_div, add_zero] at he
  have hp := h i le_rfl
  unfold digit
  rw [he, Nat.add_mod]
  exact Nat.mod_eq_of_lt hp

theorem average_lt (n x : ℕ) : average n x < base^n := by
  have h : mask n < base^n := by
    have hg := ones_eq n
    unfold mask
    omega
  exact lt_of_le_of_lt Nat.and_le_right h

theorem average_digit {a b i n : ℕ} (ha : Clean a n) (hb : Clean b n) (hi : i < n) :
    digit (average n (a+b)) i = (digit a i+digit b i+1)/2 := by
  have hf : ∀ j < i, digit a j + digit b j + digit (ones n) j < base := by
    intro j hj
    have hjn := hj.trans hi
    rw [digit_ones n hjn]
    have h₁ := ha _ hjn
    have h₂ := hb _ hjn
    unfold base
    unfold guard at h₁ h₂
    omega
  have h₁ := ha _ hi
  have h₂ := hb _ hi
  have h₃ := digit_ones n hi
  rw [average, digit_and, mask, digit_repeat _ (by decide) n hi]
  change digit _ i &&& (2^31-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, digit, ← Nat.shiftRight_add, add_comm 1,
    Nat.shiftRight_add, no_carry hf, Nat.shiftRight_eq_div_pow _ 1]
  unfold digit guard base at *
  norm_num
  omega

theorem average_clean (a b n : ℕ) (ha : Clean a n) (hb : Clean b n) :
    Clean (average n (a+b)) n := by
  intro i hi
  rw [average_digit ha hb hi]
  have h₁ := ha i hi
  have h₂ := hb i hi
  omega

end CollatzConjecture.ATGExcursionDigits

#print axioms CollatzConjecture.ATGExcursionDigits.base_pow
#print axioms CollatzConjecture.ATGExcursionDigits.digit_div
#print axioms CollatzConjecture.ATGExcursionDigits.digit_zero
#print axioms CollatzConjecture.ATGExcursionDigits.digit_succ
#print axioms CollatzConjecture.ATGExcursionDigits.down
#print axioms CollatzConjecture.ATGExcursionDigits.up
#print axioms CollatzConjecture.ATGExcursionDigits.up_small
#print axioms CollatzConjecture.ATGExcursionDigits.fence_eq
#print axioms CollatzConjecture.ATGExcursionDigits.ones_eq
#print axioms CollatzConjecture.ATGExcursionDigits.ones_succ
#print axioms CollatzConjecture.ATGExcursionDigits.digit_repeat
#print axioms CollatzConjecture.ATGExcursionDigits.digit_ones
#print axioms CollatzConjecture.ATGExcursionDigits.low_eq
#print axioms CollatzConjecture.ATGExcursionDigits.low_lt
#print axioms CollatzConjecture.ATGExcursionDigits.digit_low
#print axioms CollatzConjecture.ATGExcursionDigits.insert_top
#print axioms CollatzConjecture.ATGExcursionDigits.insert_low
#print axioms CollatzConjecture.ATGExcursionDigits.digit_and
#print axioms CollatzConjecture.ATGExcursionDigits.no_carry
#print axioms CollatzConjecture.ATGExcursionDigits.two_add
#print axioms CollatzConjecture.ATGExcursionDigits.average_lt
#print axioms CollatzConjecture.ATGExcursionDigits.average_digit
#print axioms CollatzConjecture.ATGExcursionDigits.average_clean
