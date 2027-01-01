import Mathlib
import Collatz.Community.Ledger.TerrasShrink

/-!
# Iterated shrinking: r rounds of 25p steps, union bound

`Bad p z`: `z > 2^p 3^(25p)` and `T^(25p) z ≥ z / 2^p` (the round fails to remove `p` bits).
`Fail p r z`: some round `i < r` fails, i.e. `Bad p (T^(25p i) z)`.

`fail_count`: for `y` odd and every `x`,
`108^(5p) · 2^(25p) · #{t < 2^(25p r) : Fail p r (x + y t)} ≤ r · 3125^(5p) · 2^(25p r)`,
so the fraction of an odd-slope progression that fails some round is at most
`r (3125/3456)^(5p) < r · 0.607^p`. The step uses the shift identity
`T^ℓ(z + 2^ℓ w) = T^ℓ z + 3^(oddCount ℓ z) w` to see the residue classes of the next round
again as odd-slope progressions. This is the round iteration of the restart argument
(n-a9bd8a5d1a §2, page 3 of the sketch), without the record selection.
-/

namespace CollatzConjecture.TerrasRounds


open Finset CollatzConjecture.SignedPrefixGate Classical

def Bad (p z : ℕ) : Prop := 2 ^ p * 3 ^ (25 * p) < z ∧ z ≤ 2 ^ p * shortcutStep^[25 * p] z

def Fail (p : ℕ) : ℕ → ℕ → Prop
  | 0, _ => False
  | r + 1, z => Bad p z ∨ Fail p r (shortcutStep^[25 * p] z)

noncomputable def cnt (N : ℕ) (g : ℕ → Prop) : ℕ := ∑ t ∈ range N, if g t then 1 else 0

theorem shift : ∀ ℓ z w : ℕ,
    shortcutStep^[ℓ] (z + 2 ^ ℓ * w) = shortcutStep^[ℓ] z + 3 ^ oddCount ℓ z * w
  | 0, z, w => by simp [oddCount]
  | ℓ + 1, z, w => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCount]
    have hz2 : z + 2 ^ (ℓ + 1) * w = z + 2 * (2 ^ ℓ * w) := by ring
    rw [hz2]
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · have h1 : shortcutStep (z + 2 * (2 ^ ℓ * w)) = shortcutStep z + 2 ^ ℓ * w := by
        generalize 2 ^ ℓ * w = B
        rw [TenHalvingMerger.step_of_even (by omega), TenHalvingMerger.step_of_even hz]; omega
      rw [h1, shift ℓ, if_pos (Nat.even_iff.mpr hz), zero_add]
    · have h1 : shortcutStep (z + 2 * (2 ^ ℓ * w)) = shortcutStep z + 2 ^ ℓ * (3 * w) := by
        rw [show 2 ^ ℓ * (3 * w) = 3 * (2 ^ ℓ * w) by ring]
        generalize 2 ^ ℓ * w = B
        rw [TenHalvingMerger.step_of_odd (by omega), TenHalvingMerger.step_of_odd hz]; omega
      rw [h1, shift ℓ, if_neg (by rw [Nat.even_iff]; omega), add_comm 1, pow_succ]
      ring

theorem cnt_or (N : ℕ) (A B : ℕ → Prop) :
    cnt N (fun t => A t ∨ B t) ≤ cnt N A + cnt N B := by
  unfold cnt
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  split_ifs <;> simp_all

theorem cnt_blocks (B : ℕ) (g : ℕ → Prop) : ∀ N,
    cnt (B * N) g = ∑ j ∈ range N, cnt B (fun s => g (B * j + s))
  | 0 => by simp [cnt]
  | N + 1 => by
    rw [sum_range_succ, ← cnt_blocks B g N, cnt, cnt, cnt, show B * (N + 1) = B * N + B by ring,
      sum_range_add]

theorem cnt_resid (B : ℕ) (g : ℕ → Prop) : ∀ N,
    cnt (B * N) g = ∑ s ∈ range B, cnt N (fun m => g (s + B * m))
  | 0 => by simp [cnt]
  | N + 1 => by
    rw [show B * (N + 1) = B * N + B by ring, cnt, sum_range_add, ← cnt, cnt_resid B g N,
      ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [cnt, cnt, sum_range_succ, add_comm s]

theorem round_one (p x y j : ℕ) (hy : y % 2 = 1) :
    108 ^ (5 * p) * cnt (2 ^ (25 * p)) (fun s => Bad p (x + y * (2 ^ (25 * p) * j + s))) ≤
      3125 ^ (5 * p) := by
  have h := TerrasShrink.nonshrink_ap p x y (2 ^ (25 * p) * j) hy
  rw [card_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
  unfold cnt Bad
  convert h

theorem fail_count (p : ℕ) : ∀ r x y : ℕ, y % 2 = 1 →
    108 ^ (5 * p) * 2 ^ (25 * p) * cnt (2 ^ (25 * p * r)) (fun t => Fail p r (x + y * t)) ≤
      r * 3125 ^ (5 * p) * 2 ^ (25 * p * r)
  | 0, x, y, _ => by simp [cnt, Fail]
  | r + 1, x, y, hy => by
    set L := 25 * p
    set N := 2 ^ (L * r)
    have hW : 2 ^ (L * (r + 1)) = 2 ^ L * N := by
      rw [show L * (r + 1) = L + L * r by ring, pow_add]
    rw [hW]
    have hsplit := cnt_or (2 ^ L * N) (fun t => Bad p (x + y * t))
      (fun t => Fail p r (shortcutStep^[L] (x + y * t)))
    -- bad rounds, block by block
    have hbad : 108 ^ (5 * p) * cnt (2 ^ L * N) (fun t => Bad p (x + y * t)) ≤
        N * 3125 ^ (5 * p) := by
      rw [cnt_blocks, mul_sum]
      calc ∑ j ∈ range N, 108 ^ (5 * p) * cnt (2 ^ L) (fun s => Bad p (x + y * (2 ^ L * j + s)))
          ≤ ∑ _j ∈ range N, 3125 ^ (5 * p) := sum_le_sum fun j _ => round_one p x y j hy
        _ = N * 3125 ^ (5 * p) := by rw [sum_const, card_range, smul_eq_mul]
    -- later rounds, residue class by residue class
    have hrest : 108 ^ (5 * p) * 2 ^ L *
        cnt (2 ^ L * N) (fun t => Fail p r (shortcutStep^[L] (x + y * t))) ≤
        2 ^ L * (r * 3125 ^ (5 * p) * N) := by
      rw [cnt_resid, mul_sum]
      calc ∑ s ∈ range (2 ^ L), 108 ^ (5 * p) * 2 ^ L *
            cnt N (fun m => Fail p r (shortcutStep^[L] (x + y * (s + 2 ^ L * m))))
          ≤ ∑ _s ∈ range (2 ^ L), r * 3125 ^ (5 * p) * N := by
            refine sum_le_sum fun s _ => ?_
            have e : ∀ m, shortcutStep^[L] (x + y * (s + 2 ^ L * m)) =
                shortcutStep^[L] (x + y * s) + (3 ^ oddCount L (x + y * s) * y) * m := by
              intro m
              rw [show x + y * (s + 2 ^ L * m) = (x + y * s) + 2 ^ L * (y * m) by ring, shift]
              ring
            simp only [e]
            have hY : (3 ^ oddCount L (x + y * s) * y) % 2 = 1 := by
              rw [Nat.mul_mod, Nat.pow_mod]; simp [hy]
            exact fail_count p r _ _ hY
        _ = 2 ^ L * (r * 3125 ^ (5 * p) * N) := by rw [sum_const, card_range, smul_eq_mul]
    have hF : cnt (2 ^ L * N) (fun t => Fail p (r + 1) (x + y * t)) =
        cnt (2 ^ L * N) (fun t => Bad p (x + y * t) ∨
          Fail p r (shortcutStep^[L] (x + y * t))) := rfl
    rw [hF]
    generalize cnt (2 ^ L * N) (fun t => Bad p (x + y * t) ∨
      Fail p r (shortcutStep^[L] (x + y * t))) = c at hsplit ⊢
    generalize cnt (2 ^ L * N) (fun t => Bad p (x + y * t)) = b at hsplit hbad
    generalize cnt (2 ^ L * N) (fun t => Fail p r (shortcutStep^[L] (x + y * t))) = f
      at hsplit hrest
    generalize 108 ^ (5 * p) = A at hbad hrest ⊢
    generalize 3125 ^ (5 * p) = C at hbad hrest ⊢
    generalize 2 ^ L = B at hrest ⊢
    calc A * B * c ≤ A * B * (b + f) := Nat.mul_le_mul_left _ hsplit
      _ = B * (A * b) + A * B * f := by ring
      _ ≤ B * (N * C) + B * (r * C * N) := Nat.add_le_add (Nat.mul_le_mul_left _ hbad) hrest
      _ = (r + 1) * C * (B * N) := by ring

end CollatzConjecture.TerrasRounds
