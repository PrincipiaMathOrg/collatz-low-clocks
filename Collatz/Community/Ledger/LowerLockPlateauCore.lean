import Collatz.Community.Ledger.LowerLockLadderCore

/- Lower lock, valuation plateau slice
   (lean-88fc40133ae3).  Distinct from
   LowerLockGuardCore (depths 4, 5, 17) and
   LowerLockLadderCore (depths 10, 14): the
   plateau depths 9, 12, 16, where the bad residue
   is unchanged from the previous rung, and the
   exact-valuation classes at depths 9, 13, 16.
   Genuine Source avoidance, PaidCrossed, and H
   shapes remain explicit unproved inputs;
   remainder released. -/

namespace LowerLockPlateauCore

open CollatzConjecture.LowerLockGuardCore

/-- Depth 9: `2^9 ∣ lock q` iff `q ≡ 16 (mod 512)`.
    The residue is the same `16` as at depths
    5--8: a plateau. -/
theorem two_pow_9_dvd_lock_iff (q : Nat) :
    2 ^ 9 ∣ lock q ↔ q % 512 = 16 := by
  unfold lock
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, q = 512 * k + 16 :=
      ⟨q / 512, by omega⟩
    use 23 + 729 * k
    omega

/-- Depth 12: `2^12 ∣ lock q` iff
    `q ≡ 528 (mod 4096)`, the depth-10 residue
    unchanged through depths 11--13. -/
theorem two_pow_12_dvd_lock_iff (q : Nat) :
    2 ^ 12 ∣ lock q ↔ q % 4096 = 528 := by
  unfold lock
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, q = 4096 * k + 528 :=
      ⟨q / 4096, by omega⟩
    use 94 + 729 * k
    omega

/-- Depth 16: `2^16 ∣ lock q` iff
    `q ≡ 8720 (mod 65536)`, the depth-14 residue
    unchanged through depths 15--16. -/
theorem two_pow_16_dvd_lock_iff (q : Nat) :
    2 ^ 16 ∣ lock q ↔ q % 65536 = 8720 := by
  unfold lock
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, q = 65536 * k + 8720 :=
      ⟨q / 65536, by omega⟩
    use 97 + 729 * k
    omega

/-- Exact valuation 9: `q ≡ 16 (mod 1024)` gives
    `2^9 ∣ lock q` but not `2^10 ∣ lock q`, since
    the depth-10 class is `528 (mod 1024)`. -/
theorem exact_depth_9 {q : Nat}
    (h : q % 1024 = 16) :
    2 ^ 9 ∣ lock q ∧ ¬ 2 ^ 10 ∣ lock q := by
  constructor
  · rw [two_pow_9_dvd_lock_iff]
    omega
  · rw [LowerLockLadderCore.two_pow_10_dvd_lock_iff]
    omega

/-- Exact valuation 13: `q ≡ 528 (mod 16384)`
    gives `2^12 ∣ lock q` but not `2^14 ∣ lock q`,
    since the depth-14 class is `8720`.  In
    particular the valuation is 12 or 13, never
    14, on this class. -/
theorem depth_12_not_14 {q : Nat}
    (h : q % 16384 = 528) :
    2 ^ 12 ∣ lock q ∧ ¬ 2 ^ 14 ∣ lock q := by
  constructor
  · rw [two_pow_12_dvd_lock_iff]
    omega
  · rw [LowerLockLadderCore.two_pow_14_dvd_lock_iff]
    omega

/-- Exact valuation 16: `q ≡ 8720 (mod 131072)`
    gives `2^16 ∣ lock q` but not `2^17 ∣ lock q`,
    since the depth-17 bad class is `74256`.
    So this whole class passes the guard. -/
theorem exact_depth_16 {q : Nat}
    (h : q % 131072 = 8720) :
    2 ^ 16 ∣ lock q ∧ ¬ 2 ^ 17 ∣ lock q := by
  constructor
  · rw [two_pow_16_dvd_lock_iff]
    omega
  · rw [two_pow_17_dvd_lock_iff]
    omega

/-- Plateau anchors: the quotient at each plateau
    residue is odd at the top of the plateau
    (`23`, `47` at depth 13, `97`), which is why
    the next depth needs a new residue. -/
theorem anchors :
    lock 16 = 512 * 23 ∧ lock 528 = 8192 * 47 ∧
    lock 8720 = 65536 * 97 ∧
    74256 % 65536 = 8720 := by
  unfold lock
  norm_num

/-- Assembly with Source/PaidCrossed/shape inputs
    explicit: the exact-depth-16 class passes the
    depth-17 guard unconditionally. -/
theorem package
    (sourceAvoidance paidCrossed hShapes : Prop)
    (hs : sourceAvoidance) (hp : paidCrossed)
    (hh : hShapes) {q : Nat}
    (h : q % 131072 = 8720) :
    sourceAvoidance ∧ paidCrossed ∧ hShapes ∧
      2 ^ 16 ∣ lock q ∧ ¬ 2 ^ 17 ∣ lock q :=
  ⟨hs, hp, hh, (exact_depth_16 h).1,
    (exact_depth_16 h).2⟩

end LowerLockPlateauCore
