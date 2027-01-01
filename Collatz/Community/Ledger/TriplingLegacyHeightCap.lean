import Collatz.Community.Ledger.TriplingOrbitComponentResidual

namespace CollatzConjecture.TriplingLegacyHeightCap

/-- Inclusive binary horizon of the original forward and full inverse tests. -/
abbrev horizon (B : ℕ) : ℕ := B.log2 + 1

/-- A common cap for ordinary prefixes through the legacy horizon. -/
def heightCap (B : ℕ) : ℕ := (3 ^ horizon B * (9 * B)) / 2 ^ horizon B

theorem log2_succ_le_horizon {B : ℕ} (pos : 0 < B) : (B+1).log2 ≤ horizon B := by
  have lt : B < 2 ^ horizon B :=
    (Nat.log2_lt (by omega : B ≠ 0)).mp (by unfold horizon; omega)
  have hi : B + 1 < 2 ^ (horizon B + 1) := by
    rw [pow_succ]
    have p : 0 < (2 : ℕ) ^ horizon B := by positivity
    omega
  have h := (Nat.log2_lt (by omega : B+1 ≠ 0)).mpr hi
  omega

private theorem scale_base (r : ℕ) :
    (2 : ℕ) ^ r * (9 * 3 ^ (10 + 3*r + 1)) ≤ 2 ^ (2*(10 + 3*r) + 1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have e : 10+3*(r+1)+1=(10+3*r+1)+3 := by omega
    have f : 2*(10+3*(r+1))+1=(2*(10+3*r)+1)+6 := by omega
    calc
      _ = 54 * (2^r * (9 * 3^(10+3*r+1))) := by
        rw [e, pow_add (3 : ℕ) (10+3*r+1) 3, pow_succ (2 : ℕ) r]
        norm_num <;> ring
      _ ≤ 54 * 2^(2*(10+3*r)+1) := Nat.mul_le_mul_left _ ih
      _ ≤ 64 * 2^(2*(10+3*r)+1) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [f, pow_add (2 : ℕ) (2*(10+3*r)+1) 6]; norm_num <;> ring

private theorem scale_bound (r m : ℕ) (depth : 10 + 3*r ≤ m) :
    (2 : ℕ) ^ r * (9 * 3 ^ (m+1)) ≤ 2 ^ (2*m+1) := by
  induction m, depth using Nat.le_induction with
  | base => exact scale_base r
  | succ m _ ih =>
    calc
      _ = 3 * (2^r * (9 * 3^(m+1))) := by rw [pow_succ (3 : ℕ) (m+1)]; ring
      _ ≤ 3 * 2^(2*m+1) := Nat.mul_le_mul_left _ ih
      _ ≤ 4 * 2^(2*m+1) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by
        rw [show 2*(m+1)+1=(2*m+1)+2 by omega, pow_add (2 : ℕ) (2*m+1) 2]
        norm_num <;> ring

/-- Each three extra binary digits in the parent allow another factor of two in the cap comparison. -/
theorem heightCap_savings {B r : ℕ} (pos : 0 < B) (digits : 10 + 3*r ≤ B.log2) :
    2 ^ r * heightCap B ≤ B^2 := by
  let m := B.log2
  have floor : 2^m ≤ B := by
    by_contra! wrong
    have h := (Nat.log2_lt (by omega : B ≠ 0)).mpr wrong
    exact (lt_irrefl _) h
  have divBound : heightCap B * 2^(m+1) ≤ 3^(m+1) * (9*B) :=
    Nat.div_mul_le_self _ _
  have mul : (2^r * heightCap B) * 2^(m+1) ≤ B^2 * 2^(m+1) := calc
    _ = 2^r * (heightCap B * 2^(m+1)) := by ring
    _ ≤ 2^r * (3^(m+1) * (9*B)) := Nat.mul_le_mul_left _ divBound
    _ = (2^r * (9*3^(m+1))) * B := by ring
    _ ≤ 2^(2*m+1) * B := Nat.mul_le_mul_right _ (scale_bound r m digits)
    _ = (2^m * B) * 2^(m+1) := by
      rw [show 2*m+1=m+(m+1) by omega, pow_add (2 : ℕ) m (m+1)]
      ring
    _ ≤ (B * B) * 2^(m+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ floor)
    _ = _ := by rw [pow_two]
  exact Nat.le_of_mul_le_mul_right mul (by positivity)

theorem heightCap_le_square {B : ℕ} (wallet : 196609 ≤ B) : heightCap B ≤ B^2 := by
  have digits : 10 ≤ B.log2 := by
    by_contra! h
    have tooSmall := (Nat.log2_lt (by omega : B ≠ 0)).mp h
    norm_num at tooSmall
    omega
  simpa using heightCap_savings (r := 0) (by omega : 0 < B) (by omega)

#print axioms heightCap_savings
#print axioms heightCap_le_square

end CollatzConjecture.TriplingLegacyHeightCap
