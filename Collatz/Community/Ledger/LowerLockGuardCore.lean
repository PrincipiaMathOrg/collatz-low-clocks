import Mathlib.Tactic

-- Lower lock Source H<=16 guard, staged 2-adic core (lean-88fc40133ae3).
-- Exact valuation/divisibility arithmetic for 112+729q and the
-- 32-shape residue count.
-- NOT established: genuine Source restriction excluding the bad
-- congruence class, chain max price / PaidCrossed, exact H shape
-- construction.  Collatz not proved; both open steps open.

namespace CollatzConjecture.LowerLockGuardCore

/-- The lock expression. -/
def lock (q : ℕ) : ℕ := 112 + 729 * q

theorem lock_eq (q : ℕ) : lock q = 112 + 729 * q := rfl

/-- `729 = 3^6`, `112 = 16 * 7`. -/
theorem constants : 729 = 3 ^ 6 ∧ 112 = 16 * 7 ∧ 2 ^ 17 = 131072 := by
  norm_num

/-- Odd `q`: lock is odd, valuation `0`. -/
theorem lock_odd_of_odd {q : ℕ} (hq : Odd q) : Odd (lock q) := by
  unfold lock
  obtain ⟨k, hk⟩ := hq
  use 420 + 729 * k
  omega

/-- `q ≡ 0 mod 16` gives `16 ∣ lock q` but the exact valuation is
    governed by higher digits: at `q = 16`, `lock = 11776 = 2^9 * 23`. -/
theorem lock_sixteen : lock 16 = 2 ^ 9 * 23 := by
  unfold lock; norm_num

/-- Divisibility by `2^5 = 32` iff `q ≡ 16 mod 32`:
    the 32 shapes, exactly one of which reaches depth `5`. -/
theorem thirtytwo_dvd_lock_iff (q : ℕ) :
    32 ∣ lock q ↔ q % 32 = 16 := by
  unfold lock
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, q = 32 * k + 16 := ⟨q / 32, by omega⟩
    use 368 + 729 * k
    omega

/-- Exactly one of the 32 residue shapes has `32 ∣ lock`. -/
theorem one_shape_of_32 :
    (Finset.filter (fun q => 32 ∣ lock q) (Finset.range 32)).card = 1 := by
  decide

/-- Valuation table mod 32, as divisibility by `16`:
    `16 ∣ lock q ↔ q % 16 = 0`. -/
theorem sixteen_dvd_lock_iff (q : ℕ) :
    16 ∣ lock q ↔ q % 16 = 0 := by
  unfold lock
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, q = 16 * k := ⟨q / 16, by omega⟩
    use 7 + 729 * k
    omega

/-- The bad class for depth 17: `2^17 ∣ lock q` iff
    `q ≡ 74256 (mod 131072)`.  So the guard is exactly the statement
    that genuine Source `q` avoids this single class; the class
    itself is nonempty in naturals. -/
theorem two_pow_17_dvd_lock_iff (q : ℕ) :
    2 ^ 17 ∣ lock q ↔ q % 131072 = 74256 := by
  unfold lock
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    -- 729 inverse mod 131072 is 23913; omega with the multiplier
    have hmul : (23913 * (112 + 729 * q)) % 131072 = 0 := by
      rw [hk]
      have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
      rw [h17, Nat.mul_comm 23913 (131072 * k), Nat.mul_assoc,
        Nat.mul_mod_right]
    have hcong : (23913 * 112 + q) % 131072 = 0 := by
      have e : 23913 * (112 + 729 * q)
          = 23913 * 112 + q + 131072 * (133 * q) := by ring
      rw [e] at hmul
      omega
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, q = 131072 * k + 74256 := ⟨q / 131072, by omega⟩
    use 413 + 729 * k
    omega

/-- Guard form: if `q` avoids the bad class, depth 17 is impossible,
    i.e. the `H ≤ 16` guard.  (Genuine-Source avoidance is the
    remaining input.) -/
theorem guard_of_avoids {q : ℕ} (h : q % 131072 ≠ 74256) :
    ¬ 2 ^ 17 ∣ lock q := by
  rw [two_pow_17_dvd_lock_iff]
  exact h

/-- The bad class is a single subprogression: all solutions are
    `q = 74256 + 131072 k`. -/
theorem bad_class_subprogression {q : ℕ} (h : 2 ^ 17 ∣ lock q) :
    ∃ k, q = 74256 + 131072 * k := by
  rw [two_pow_17_dvd_lock_iff] at h
  exact ⟨q / 131072, by omega⟩

end CollatzConjecture.LowerLockGuardCore
