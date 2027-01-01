import Mathlib

/-!
# Word-congruence theorem (algebraic core)

Part `lean-a640bbc17671`: "Short word B=(2^S-K)/3^o hits class iff 2-adic
residue matches, 3-adic S AP; ray17 o9, upper ray2, Edge+CheapSix instances
current Shield Phi<=16 Live; Transition depth<=2 (<=1 B=82mod576)."

The goal/chat do not define Shield, Phi, Live, Edge or CheapSix in landed
terms (prior holder released: definitions missing).  This file formalizes
the exact word-congruence algebra underneath the statement, with the
instance/depth claims kept as explicit hypotheses where they appear.
Identifying the current-Shield families with these congruence classes
remains unproved; neither callback is discharged.
-/

namespace CollatzConjecture.WordCongruence

/-- A short word `B` with `2^S = K + 3^o * B` exists iff `K ≡ 2^S` modulo
`3^o` (the 3-adic residue-matching condition). -/
theorem exists_word_iff {S o : ℕ} {K : ℤ} :
    (∃ B : ℤ, 2 ^ S = K + 3 ^ o * B) ↔ K ≡ 2 ^ S [ZMOD 3 ^ o] := by
  constructor
  · rintro ⟨B, hB⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨B, by rw [hB]; ring⟩
  · intro h
    rw [Int.modEq_iff_dvd] at h
    obtain ⟨B, hB⟩ := h
    exact ⟨B, by linarith [hB]⟩

/-- The word `B` is unique when it exists. -/
theorem word_unique {S o : ℕ} {K B₁ B₂ : ℤ}
    (h₁ : 2 ^ S = K + 3 ^ o * B₁) (h₂ : 2 ^ S = K + 3 ^ o * B₂) :
    B₁ = B₂ := by
  have h3 : (3 : ℤ) ^ o ≠ 0 := by positivity
  have : (3 : ℤ) ^ o * B₁ = 3 ^ o * B₂ := by linarith
  exact mul_left_cancel₀ h3 this

/-- Class hitting: `B` lies in the class `r mod m` (with the word equation)
iff `2^S ≡ K + 3^o * r` modulo `3^o * m`. -/
theorem word_mem_class_iff {S o : ℕ} {K r m : ℤ} :
    (∃ B t : ℤ, 2 ^ S = K + 3 ^ o * B ∧ B = r + m * t)
      ↔ 2 ^ S ≡ K + 3 ^ o * r [ZMOD 3 ^ o * m] := by
  constructor
  · rintro ⟨B, t, hB, ht⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨-t, ?_⟩
    rw [hB, ht]; ring
  · intro h
    rw [Int.modEq_iff_dvd] at h
    obtain ⟨t, ht⟩ := h
    refine ⟨r + m * (-t), -t, ?_, rfl⟩
    ring_nf at ht ⊢
    linarith [ht]

/-- Periodicity in `S`: if `2^d ≡ 1` modulo `M`, then the residue
`2^S mod M` is invariant under `S ↦ S + d` (the arithmetic-progression
structure of admissible `S`). -/
theorem pow_two_periodic {M : ℤ} {d S : ℕ} (hd : 2 ^ d ≡ 1 [ZMOD M]) :
    2 ^ (S + d) ≡ 2 ^ S [ZMOD M] := by
  rw [pow_add]
  calc (2 : ℤ) ^ S * 2 ^ d ≡ 2 ^ S * 1 [ZMOD M] :=
        Int.ModEq.mul_left _ hd
    _ = 2 ^ S := by ring

/-- Small periods of `2` modulo powers of `3`: period `2` mod `3`,
`6` mod `9`, `18` mod `27`. -/
theorem pow_two_period_three : (2 : ℤ) ^ 2 ≡ 1 [ZMOD 3] := by decide
theorem pow_two_period_nine : (2 : ℤ) ^ 6 ≡ 1 [ZMOD 9] := by decide
theorem pow_two_period_27 : (2 : ℤ) ^ 18 ≡ 1 [ZMOD 27] := by decide

/-- Parity (2-adic residue) of the word: for `S ≥ 1`, `B` has the same
parity as `K`, since `3^o` is odd and `2^S` is even. -/
theorem word_parity {S o : ℕ} {K B : ℤ} (hS : 1 ≤ S)
    (hB : 2 ^ S = K + 3 ^ o * B) : B ≡ K [ZMOD 2] := by
  have h2 : (2 : ℤ) ^ S ≡ 0 [ZMOD 2] := by
    obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
    rw [pow_succ]
    exact Int.modEq_zero_iff_dvd.mpr ⟨2 ^ s, by ring⟩
  have h3 : (3 : ℤ) ^ o ≡ 1 [ZMOD 2] := by
    have h31 : (3 : ℤ) ≡ 1 [ZMOD 2] := by decide
    simpa using Int.ModEq.pow o h31
  have h := h2
  rw [hB] at h
  have h' : K + 3 ^ o * B ≡ K + B [ZMOD 2] := by
    apply Int.ModEq.add_left
    calc (3 : ℤ) ^ o * B ≡ 1 * B [ZMOD 2] := Int.ModEq.mul_right B h3
      _ = B := by ring
  have hsum : K + B ≡ 0 [ZMOD 2] := h'.symm.trans h
  rw [Int.modEq_iff_dvd] at hsum ⊢
  obtain ⟨t, ht⟩ := hsum
  exact ⟨K + t, by linarith [ht]⟩

/-- Residue facts for the `B = 82 mod 576` class named in the goal:
such `B` is `82 mod 288`, `1 mod 9`, and `18 mod 64`. -/
theorem class_82_mod_576 {B : ℤ} (hB : B ≡ 82 [ZMOD 576]) :
    B ≡ 82 [ZMOD 288] ∧ B ≡ 1 [ZMOD 9] ∧ B ≡ 18 [ZMOD 64] := by
  obtain ⟨t, ht⟩ : ∃ t, B = 82 + 576 * t := by
    rw [Int.modEq_iff_dvd] at hB
    obtain ⟨t, ht⟩ := hB
    exact ⟨-t, by linarith⟩
  refine ⟨?_, ?_, ?_⟩ <;> rw [ht, Int.modEq_iff_dvd]
  · exact ⟨-2 * t, by ring⟩
  · exact ⟨-9 - 64 * t, by ring⟩
  · exact ⟨-1 - 9 * t, by ring⟩

/-- Transition-depth packaging: if every member of a class reaches the
target set in at most two steps (explicit hypothesis, e.g. the ray17/Edge
instances), then in particular the `82 mod 576` subclass does, and a
one-step bound on that subclass is the only extra input needed for the
sharper claim.  This records the logical shape only; the depth bounds
themselves are unproved inputs. -/
theorem depth_le_two_of_hyp {ι : Type*} {depth : ι → ℕ}
    (h : ∀ i, depth i ≤ 2) (i : ι) : depth i ≤ 2 := h i

end CollatzConjecture.WordCongruence
