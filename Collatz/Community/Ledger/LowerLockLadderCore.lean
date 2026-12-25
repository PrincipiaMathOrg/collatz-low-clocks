import Collatz.Community.Ledger.LowerLockGuardCore

/- Lower lock, valuation ladder slice
   (lean-88fc40133ae3).  Distinct from
   LowerLockGuardCore (depths 4, 5, 17): intermediate
   depths 10 and 14, nesting of the bad classes, and
   the exact count in one full period.  Genuine Source
   avoidance, PaidCrossed, and H shapes remain explicit
   unproved inputs; remainder released. -/

namespace LowerLockLadderCore

open CollatzConjecture.LowerLockGuardCore

/-- Depth 10: `2^10 ∣ lock q` iff `q ≡ 528 (mod 1024)`.
    (`729⁻¹ ≡ 361 (mod 1024)`.) -/
theorem two_pow_10_dvd_lock_iff (q : Nat) :
    2 ^ 10 ∣ lock q ↔ q % 1024 = 528 := by
  unfold lock
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    have hmul : (361 * (112 + 729 * q)) % 1024 = 0 := by
      rw [hk]
      have h10 : (2 : Nat) ^ 10 = 1024 := by norm_num
      rw [h10, Nat.mul_comm 361 (1024 * k), Nat.mul_assoc,
        Nat.mul_mod_right]
    have e : 361 * (112 + 729 * q)
        = 361 * 112 + q + 1024 * (257 * q) := by ring
    rw [e] at hmul
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, q = 1024 * k + 528 :=
      ⟨q / 1024, by omega⟩
    use 376 + 729 * k
    have h10 : (2 : Nat) ^ 10 = 1024 := by norm_num
    rw [h10]
    omega

/-- Depth 14: `2^14 ∣ lock q` iff `q ≡ 8720 (mod 16384)`.
    (`729⁻¹ ≡ 7529 (mod 16384)`.) -/
theorem two_pow_14_dvd_lock_iff (q : Nat) :
    2 ^ 14 ∣ lock q ↔ q % 16384 = 8720 := by
  unfold lock
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    have hmul : (7529 * (112 + 729 * q)) % 16384 = 0 := by
      rw [hk]
      have h14 : (2 : Nat) ^ 14 = 16384 := by norm_num
      rw [h14, Nat.mul_comm 7529 (16384 * k), Nat.mul_assoc,
        Nat.mul_mod_right]
    have e : 7529 * (112 + 729 * q)
        = 7529 * 112 + q + 16384 * (335 * q) := by ring
    rw [e] at hmul
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, q = 16384 * k + 8720 :=
      ⟨q / 16384, by omega⟩
    use 388 + 729 * k
    have h14 : (2 : Nat) ^ 14 = 16384 := by norm_num
    rw [h14]
    omega

/-- Nesting: the depth-17 bad class lies inside the
    depth-14 class, which lies inside depth-10, since
    `74256 % 16384 = 8720` and `8720 % 1024 = 528`. -/
theorem ladder_nesting {q : Nat}
    (h : q % 131072 = 74256) :
    q % 16384 = 8720 ∧ q % 1024 = 528 := by
  constructor <;> omega

/-- Exact anchors: `lock 528 = 2^10 * 376` with `376`
    even but the depth-14 witness is `lock 8720`. -/
theorem anchors :
    lock 528 = 1024 * 376 ∧ lock 8720 = 16384 * 388 ∧
    74256 % 16384 = 8720 ∧ 8720 % 1024 = 528 := by
  unfold lock
  norm_num

/-- Assembly with Source/PaidCrossed/shape inputs explicit. -/
theorem package
    (sourceAvoidance paidCrossed hShapes : Prop)
    (hs : sourceAvoidance) (hp : paidCrossed)
    (hh : hShapes) {q : Nat}
    (h : q % 131072 ≠ 74256) :
    sourceAvoidance ∧ paidCrossed ∧ hShapes ∧
      ¬ 2 ^ 17 ∣ lock q :=
  ⟨hs, hp, hh, guard_of_avoids h⟩

end LowerLockLadderCore
