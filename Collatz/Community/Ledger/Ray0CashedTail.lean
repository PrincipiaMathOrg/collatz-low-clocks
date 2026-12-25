import Mathlib

/-!
Ray-0 S plus cashed e=0 gap forces a long post-survival word tail.

Ledger-linked chain (part goal): a uniform necessary condition on every
ray-0 S member admitting a cashed actual e=0 join, constraining any future
parametric Step family feeding `OneFamilyChainEndToEnd.StepOnS` toward
`noDivergentOrbit`. The StepOnS link itself is not proved here.
-/

namespace Ray0CashedTail

/-- Key combined inequality: eliminating `w`, `2^h` and `3^h` from the
ray-0 bound and the positive e=0 gap gives `2^(b+21) * 3^d < 27 * 2^p`. -/
theorem key_inequality {h d p m s w b : ℕ}
    (hb : 2 ^ b ≤ 2 * w) (hB : 8 * 2 ^ h * w ≤ 243 * 3 ^ h)
    (hm : m + 19 ≤ h) (hs : s ≤ p)
    (hgap : 3 ^ (h + 2 + d) < 2 ^ (m + s)) :
    2 ^ (b + 21) * 3 ^ d < 27 * 2 ^ p := by
  have h1 : 4 * 2 ^ h * 2 ^ b ≤ 243 * 3 ^ h := by
    have hmul := Nat.mul_le_mul_left (4 * 2 ^ h) hb
    nlinarith [hmul, hB]
  have h2 : 2 ^ 19 * 9 * 3 ^ d * 3 ^ h < 2 ^ h * 2 ^ p := by
    have hgap' : 9 * 3 ^ d * 3 ^ h < 2 ^ (m + s) := by
      have e : (3 : ℕ) ^ (h + 2 + d) = 9 * 3 ^ d * 3 ^ h := by
        rw [pow_add, pow_add]; ring
      rw [e] at hgap; exact hgap
    have hmul := Nat.mul_lt_mul_of_pos_left hgap' (by positivity : (0:ℕ) < 2 ^ 19)
    have hle : 2 ^ 19 * 2 ^ (m + s) ≤ 2 ^ h * 2 ^ p := by
      have e1 : (2 : ℕ) ^ 19 * 2 ^ (m + s) = 2 ^ (m + s + 19) := by
        rw [← pow_add]; ring_nf
      have e2 : (2 : ℕ) ^ h * 2 ^ p = 2 ^ (h + p) := by rw [← pow_add]
      rw [e1, e2]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith [hmul, hle]
  have hA : (0 : ℕ) < 2 ^ h := pow_pos (by norm_num) h
  have h1' := Nat.mul_le_mul_left (2 ^ 19 * 9 * 3 ^ d) h1
  have h2' := Nat.mul_lt_mul_of_pos_left h2 (by norm_num : (0:ℕ) < 243)
  have h9 : 9 * (2 ^ h * (2 ^ (b + 21) * 3 ^ d)) < 9 * (2 ^ h * (27 * 2 ^ p)) := by
    have e1 : 9 * (2 ^ h * (2 ^ (b + 21) * 3 ^ d))
        = (2 ^ 19 * 9 * 3 ^ d) * (4 * 2 ^ h * 2 ^ b) := by
      rw [pow_add]; ring
    have e2 : 9 * (2 ^ h * (27 * 2 ^ p)) = 243 * (2 ^ h * 2 ^ p) := by ring
    rw [e1, e2]
    have h2'' : (2 ^ 19 * 9 * 3 ^ d) * (243 * 3 ^ h) < 243 * (2 ^ h * 2 ^ p) := by
      have h := h2'
      ring_nf at h ⊢
      exact h
    exact lt_of_le_of_lt h1' h2''
  have hlt : 2 ^ h * (2 ^ (b + 21) * 3 ^ d) < 2 ^ h * (27 * 2 ^ p) :=
    (Nat.mul_lt_mul_left (by norm_num : (0:ℕ) < 9)).mp h9
  exact (Nat.mul_lt_mul_left hA).mp hlt

/-- Main statement: the cashed e=0 gap forces the post-survival tail
length `p` to exceed the bitlength witness `b` by the stated margins. -/
theorem cashed_tail {h d p m s w b : ℕ}
    (hw : 0 < w) (hb : 2 ^ b ≤ 2 * w) (hB : 8 * 2 ^ h * w ≤ 243 * 3 ^ h)
    (hm : m + 19 ≤ h) (hs : s ≤ p)
    (hgap : 3 ^ (h + 2 + d) < 2 ^ (m + s)) :
    (d = 1 → b + 18 ≤ p) ∧ (d = 2 → b + 20 ≤ p) ∧
      (3 ≤ d → b + d + 19 ≤ p) := by
  have key := key_inequality hb hB hm hs hgap
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  · subst hd
    by_contra hlt
    push_neg at hlt
    have hle : (27 : ℕ) * 2 ^ p ≤ 27 * 2 ^ (b + 17) :=
      Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have e : (2 : ℕ) ^ (b + 21) * 3 ^ 1 = 48 * 2 ^ (b + 17) := by
      rw [pow_add]; ring
    rw [e] at key
    nlinarith [key, hle, pow_pos (show (0:ℕ) < 2 by norm_num) (b + 17)]
  · subst hd
    by_contra hlt
    push_neg at hlt
    have hle : (27 : ℕ) * 2 ^ p ≤ 27 * 2 ^ (b + 19) :=
      Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have e : (2 : ℕ) ^ (b + 21) * 3 ^ 2 = 36 * 2 ^ (b + 19) := by
      rw [pow_add]; ring
    rw [e] at key
    nlinarith [key, hle, pow_pos (show (0:ℕ) < 2 by norm_num) (b + 19)]
  · by_contra hlt
    push_neg at hlt
    have hle : (27 : ℕ) * 2 ^ p ≤ 27 * 2 ^ (b + d + 18) :=
      Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpow : (27 : ℕ) * 2 ^ d ≤ 8 * 3 ^ d := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
      have hstep : (2 : ℕ) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
      have e1 : (27 : ℕ) * 2 ^ (k + 3) = 27 * 8 * 2 ^ k := by rw [pow_add]; ring
      have e2 : (8 : ℕ) * 3 ^ (k + 3) = 8 * 27 * 3 ^ k := by rw [pow_add]; ring
      rw [e1, e2]
      exact Nat.mul_le_mul_left _ hstep
    have hge : (27 : ℕ) * 2 ^ (b + d + 18) ≤ 2 ^ (b + 21) * 3 ^ d := by
      have e1 : (27 : ℕ) * 2 ^ (b + d + 18) = 2 ^ (b + 18) * (27 * 2 ^ d) := by
        rw [pow_add, pow_add]; ring
      have e2 : (2 : ℕ) ^ (b + 21) * 3 ^ d = 2 ^ (b + 18) * (8 * 3 ^ d) := by
        rw [pow_add]; ring
      rw [e1, e2]
      exact Nat.mul_le_mul_left _ hpow
    nlinarith [key, hle, hge]

/-- Instantiation with `b = Nat.size w`. -/
theorem cashed_tail_size {h d p m s w : ℕ}
    (hw : 0 < w) (hB : 8 * 2 ^ h * w ≤ 243 * 3 ^ h)
    (hm : m + 19 ≤ h) (hs : s ≤ p)
    (hgap : 3 ^ (h + 2 + d) < 2 ^ (m + s)) :
    (d = 1 → Nat.size w + 18 ≤ p) ∧ (d = 2 → Nat.size w + 20 ≤ p) ∧
      (3 ≤ d → Nat.size w + d + 19 ≤ p) := by
  apply cashed_tail hw _ hB hm hs hgap
  by_contra hlt
  push_neg at hlt
  have hsize_pos : 0 < Nat.size w := by
    by_contra hz
    push_neg at hz
    interval_cases hsz : Nat.size w
    · have : w < 2 ^ 0 := Nat.size_le.mp (by omega)
      simp at this; omega
  have hlt' : w < 2 ^ (Nat.size w - 1) := by
    have e : (2 : ℕ) ^ Nat.size w = 2 * 2 ^ (Nat.size w - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsize_pos]
      rw [pow_add]; ring
    omega
  have := Nat.size_le.mpr hlt'
  omega

end Ray0CashedTail
