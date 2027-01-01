import Mathlib

/-!
# Native-25 upper lock: arithmetic core

Exact arithmetic for the lock `2^25 ∣ 940 + 6561 * q`: since
`6561 * 20318817 ≡ 1 (mod 2^25)`, the lock holds iff
`q ≡ 26338260 (mod 2^25)`, and at the least residue
`940 + 6561 * 26338260 = 5150 * 2^25`. The parent parameter
`b(v) = 1363353590621576530 + 2495937495082991616 * v` satisfies
`b(v) ≡ 1 (mod 9)` and is even for all `v`. Conditional stitch
form: certificate support at `b(v)` plus a Below-to-Q transfer
hypothesis gives `Q` at `b(v)`.

Explicitly NOT established: certificate support, the 455 tariffs /
1132 path pages, `HeavyLockOriginalPrice.price` instantiation, or
either open step.
-/

namespace CollatzConjecture.Native25UpperLock

/-- Inverse of `6561` modulo `2^25` (exact). -/
theorem inv6561 : (6561 * 20318817) % 33554432 = 1 := by norm_num

/-- Least lock residue value. -/
theorem lock_base : 940 + 6561 * 26338260 = 5150 * 33554432 := by
  norm_num

set_option maxHeartbeats 800000 in
/-- Lock characterization: `2^25 ∣ 940 + 6561 q` iff
`q ≡ 26338260 (mod 2^25)`. -/
theorem lock_iff (q : ℕ) :
    33554432 ∣ 940 + 6561 * q ↔ q % 33554432 = 26338260 := by
  have hcop : Nat.Coprime 33554432 6561 := by
    have h : Nat.Coprime (2 ^ 25) 6561 :=
      (Nat.coprime_pow_left_iff (by norm_num : 0 < 25) 2 6561).mpr (by decide)
    simpa using h
  have key : 6561 * (q + 7216172) = (940 + 6561 * q) + 33554432 * 1411 := by
    ring
  constructor
  · intro h
    have hdvd : 33554432 ∣ 6561 * (q + 7216172) := by
      rw [key]; exact dvd_add h (dvd_mul_right _ _)
    have h2 : 33554432 ∣ q + 7216172 :=
      hcop.dvd_of_dvd_mul_left hdvd
    obtain ⟨k, hk⟩ := h2
    omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, q = 26338260 + 33554432 * k :=
      ⟨q / 33554432, by omega⟩
    rw [hk]
    use 5150 + 6561 * k
    ring

/-- Parent parameter affine form. -/
def b (v : ℕ) : ℕ := 1363353590621576530 + 2495937495082991616 * v

theorem b_mod9 (v : ℕ) : b v % 9 = 1 := by
  unfold b; omega

theorem b_even (v : ℕ) : b v % 2 = 0 := by
  unfold b; omega

theorem b_pos (v : ℕ) : 0 < b v := by
  unfold b; omega

/-- Conditional Below-to-Q stitch: support at `b v` plus the
transfer hypothesis gives `Q (b v)` for every `v`. -/
theorem stitch {Support Q : ℕ → Prop}
    (htransfer : ∀ n, Support n → Q n)
    (hsupport : ∀ v, Support (b v)) (v : ℕ) : Q (b v) :=
  htransfer _ (hsupport v)

end CollatzConjecture.Native25UpperLock
