import Mathlib
import Collatz.Community.Ledger.TerrasDropProgression

/-!
# Geometric shrinking of the log-height: one bit per 25 steps outside a 0.607^p fraction

`shrink`: if `2^s 3^ℓ < z` and `2^s 3^J < 2^ℓ` (`J = oddCount ℓ z`) then `2^s T^ℓ z < z`.

`nonshrink_ap p x y u` (`y` odd): among `x + y t`, `u ≤ t < u + 2^(25p)`, the terms
`> 2^p 3^(25p)` with `T^(25p)(x + y t) ≥ (x + y t)/2^p` number at most `3125^(5p)/108^(5p)`,
i.e. a fraction `≤ (3125/3456)^(5p) < 0.607^p`. So along any odd-slope progression, after `25p`
steps all but an exponentially small fraction of starts have lost `p` bits. This is the round
lemma behind the "geometric decrease of the log height" of the restart argument
(n-a9bd8a5d1a §2, page 3 of the sketch).
-/

namespace CollatzConjecture.TerrasShrink


open Finset CollatzConjecture.SignedPrefixGate

theorem shrink {ℓ s z : ℕ} (hz : 2 ^ s * 3 ^ ℓ < z) (hJ : 2 ^ s * 3 ^ oddCount ℓ z < 2 ^ ℓ) :
    2 ^ s * shortcutStep^[ℓ] z < z := by
  have h := TerrasDropCount.excess ℓ z
  generalize shortcutStep^[ℓ] z = A at h ⊢
  generalize 3 ^ oddCount ℓ z = P at h hJ
  generalize 2 ^ ℓ = B at h hJ
  generalize 3 ^ ℓ = Q at h hz
  generalize 2 ^ s = S at hz hJ ⊢
  by_contra hc
  push_neg at hc
  nlinarith

/-- `#{t ∈ window : θ ≤ oddCount ℓ (x + y t)} = ∑_{θ ≤ a ≤ ℓ} C(ℓ,a)`. -/
theorem ge_card (ℓ θ x y u : ℕ) (hy : y % 2 = 1) :
    ((Ico u (u + 2 ^ ℓ)).filter (fun t => θ ≤ oddCount ℓ (x + y * t))).card =
      ∑ a ∈ Ico θ (ℓ + 1), ℓ.choose a := by
  rw [card_eq_sum_card_fiberwise (f := fun t => oddCount ℓ (x + y * t)) (t := Ico θ (ℓ + 1))]
  · refine sum_congr rfl fun a ha => ?_
    rw [mem_Ico] at ha
    rw [filter_filter, ← AffineOddCount.exact_count_window ℓ x y u a hy]
    congr 1
    refine filter_congr fun t _ => ?_
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨h ▸ ha.1, h⟩
  · intro t ht
    simp only [Finset.mem_coe, mem_filter, mem_Ico] at ht ⊢
    exact ⟨ht.2, Nat.lt_succ_of_le (oddCount_le ℓ _)⟩

theorem key (p : ℕ) : 2 ^ p * 3 ^ (15 * p) ≤ 2 ^ (25 * p) := by
  rw [pow_mul, pow_mul, ← mul_pow, show (2 : ℕ) ^ 25 = 33554432 by norm_num]
  exact Nat.pow_le_pow_left (by norm_num) p

theorem nonshrink_ap (p x y u : ℕ) (hy : y % 2 = 1) :
    108 ^ (5 * p) * ((Ico u (u + 2 ^ (25 * p))).filter (fun t =>
      2 ^ p * 3 ^ (25 * p) < x + y * t ∧
      x + y * t ≤ 2 ^ p * shortcutStep^[25 * p] (x + y * t))).card ≤ 3125 ^ (5 * p) := by
  have hsub : (Ico u (u + 2 ^ (25 * p))).filter (fun t =>
      2 ^ p * 3 ^ (25 * p) < x + y * t ∧
      x + y * t ≤ 2 ^ p * shortcutStep^[25 * p] (x + y * t)) ⊆
      (Ico u (u + 2 ^ (25 * p))).filter (fun t => 15 * p ≤ oddCount (25 * p) (x + y * t)) := by
    intro t ht
    rw [mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩
    by_contra h
    push_neg at h
    have h3 : 3 ^ oddCount (25 * p) (x + y * t) < 3 ^ (15 * p) :=
      Nat.pow_lt_pow_right (by norm_num) h
    have hJ : 2 ^ p * 3 ^ oddCount (25 * p) (x + y * t) < 2 ^ (25 * p) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h3 (by positivity)) (key p)
    exact absurd (shrink ht.2.1 hJ) (not_lt.mpr ht.2.2)
  calc 108 ^ (5 * p) * _ ≤ 108 ^ (5 * p) * ∑ a ∈ Ico (3 * (5 * p)) (5 * (5 * p) + 1),
        (5 * (5 * p)).choose a := by
        apply Nat.mul_le_mul_left
        refine (card_le_card hsub).trans (le_of_eq ?_)
        rw [ge_card _ _ x y u hy]
        congr 1 <;> ring_nf
    _ ≤ 3125 ^ (5 * p) := OddHeavyTail.binom_tail (5 * p)

end CollatzConjecture.TerrasShrink
