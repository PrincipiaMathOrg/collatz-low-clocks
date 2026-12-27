import Mathlib.Tactic

/- Residue class density and anti-cash example,
   exact pointwise slice (lean-fde10c1df16a).
   Critic steer disclosed: this lands only the
   pointwise identity `T^20 (2^20 - 1) =
   3^20 - 1` for the shortcut map; no density
   statement is claimed, and density would not
   reach the every-member sparse-set link.
   Deep residue transfer and StepOnS remain
   explicit unproved inputs; remainder
   released. -/

namespace AntiCashResidueCore

/-- Shortcut Collatz map on naturals. -/
def T (x : Nat) : Nat :=
  if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Iterate formula on the anti-cash start:
    for `k ≤ 20`,
    `T^[k] (2^20 - 1) = 3^k * 2^(20-k) - 1`,
    which is odd for `k < 20`. -/
theorem iterate_formula :
    ∀ k : Nat, k ≤ 20 →
      T^[k] (2 ^ 20 - 1) = 3 ^ k * 2 ^ (20 - k) - 1 := by
  intro k
  induction k with
  | zero => intro _; norm_num [T]
  | succ k ih =>
    intro hk
    have hk20 : k ≤ 20 := by omega
    have h := ih hk20
    rw [Function.iterate_succ_apply', h]
    by_cases hk19 : k < 20
    · set a : Nat := 3 ^ k * 2 ^ (19 - k) with ha
      have hapos : 1 ≤ a := by
        rw [ha]
        apply Nat.one_le_iff_ne_zero.mpr
        positivity
      have h20 : 3 ^ k * 2 ^ (20 - k) = 2 * a := by
        have h4 : (20 : Nat) - k = (19 - k) + 1 := by omega
        rw [h4, pow_succ, ha]
        ring
      have hodd : (3 ^ k * 2 ^ (20 - k) - 1) % 2 = 1 := by
        rw [h20]; omega
      unfold T
      rw [if_pos hodd]
      have h3 : 20 - (k + 1) = 19 - k := by omega
      rw [h3]
      have hnext : 3 ^ (k + 1) * 2 ^ (19 - k) = 3 * a := by
        rw [pow_succ, ha]; ring
      rw [hnext, h20]
      omega
    · have : k = 20 := by omega
      subst this
      norm_num at hk

/-- Endpoint: `T^20 (2^20 - 1) = 3^20 - 1`,
    an even number `3486784400`, so the
    anti-cash start gains by factor
    `(3/2)^20` up to the `-1` terms and does
    not descend within 20 shortcut steps. -/
theorem endpoint :
    T^[20] (2 ^ 20 - 1) = 3 ^ 20 - 1 ∧
    3 ^ 20 - 1 = 3486784400 ∧
    (3 ^ 20 - 1) % 2 = 0 ∧
    2 ^ 20 - 1 < 3 ^ 20 - 1 := by
  have h := iterate_formula 20 (le_refl 20)
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  norm_num at h
  exact h

/-- No descent within the window: every
    iterate `T^[k] (2^20 - 1)` for `1 ≤ k ≤ 20`
    exceeds the start, since
    `3^k * 2^(20-k) > 2^20` for `k ≥ 1`
    (as `3^k > 2^k`). -/
theorem no_descent {k : Nat} (hk1 : 1 ≤ k)
    (hk20 : k ≤ 20) :
    2 ^ 20 - 1 < T^[k] (2 ^ 20 - 1) := by
  rw [iterate_formula k hk20]
  have h32 : 2 ^ k < 3 ^ k :=
    Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hsplit : (2 : Nat) ^ 20 = 2 ^ k * 2 ^ (20 - k) := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : 0 < 2 ^ (20 - k) := by positivity
  have hmul : 2 ^ k * 2 ^ (20 - k) <
      3 ^ k * 2 ^ (20 - k) :=
    (Nat.mul_lt_mul_right hpos).mpr h32
  omega

/-- Assembly with density/transfer/StepOnS
    inputs explicit. -/
theorem package
    (density transfer stepOnS : Prop)
    (hd : density) (ht : transfer) (hs : stepOnS) :
    density ∧ transfer ∧ stepOnS ∧
      T^[20] (2 ^ 20 - 1) = 3 ^ 20 - 1 :=
  ⟨hd, ht, hs, endpoint.1⟩

end AntiCashResidueCore
