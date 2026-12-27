import Mathlib.Tactic

/-!
# Backward D/I path product identity (slope versus 3-adic coordinate)

A backward path for the tripling route takes, at each step, either
`D : r ↦ 2 * r` or `I : r ↦ (2 * r + 1) / 3`.
Over `ℚ` the accumulated slope `2 ^ L / 3 ^ i` is tied to the coordinates visited at the
`I`-steps by one exact identity.  Everything here is algebra over `ℚ`; the only division is
by the nonzero constant `3`, so no positivity hypothesis is needed.  The forms that carry the
positivity hypotheses of the prose statement are supplied as well.

Lemma 3 of note n-000850a1ca, lane A of row (3;1,3).  It proves no link of the Collatz chain
by itself.
-/

namespace CollatzConjecture

namespace BackwardPathProduct

open Finset

/-! ## Sequence form: the index set of `I`-steps is given explicitly -/

/-- The backward D/I path product identity.  `S` is the set of `I`-step indices below `L`,
so `S.card` is the number `i` of `I`-steps. -/
theorem path_product (r : ℕ → ℚ) :
    ∀ (L : ℕ) (S : Finset ℕ), S ⊆ range L →
      (∀ t ∈ S, r (t + 1) = (2 * r t + 1) / 3) →
      (∀ t ∈ range L, t ∉ S → r (t + 1) = 2 * r t) →
      r L * 3 ^ S.card * ∏ t ∈ S, (2 * r t)
        = 2 ^ L * r 0 * ∏ t ∈ S, (2 * r t + 1) := by
  intro L
  induction L with
  | zero =>
      intro S hS _ _
      have h0 : S = (∅ : Finset ℕ) := by
        rw [← Finset.subset_empty, ← Finset.range_zero]
        exact hS
      subst h0
      simp
  | succ L ih =>
      intro S hS hI hD
      by_cases hL : L ∈ S
      · -- the last letter is `I`
        have hsub : S.erase L ⊆ range L := by
          intro t ht
          obtain ⟨htne, hts⟩ := Finset.mem_erase.1 ht
          have hlt : t < L + 1 := by simpa using hS hts
          simp only [Finset.mem_range]
          omega
        have hI0 : ∀ t ∈ S.erase L, r (t + 1) = (2 * r t + 1) / 3 := fun t ht =>
          hI t (Finset.mem_erase.1 ht).2
        have hD0 : ∀ t ∈ range L, t ∉ S.erase L → r (t + 1) = 2 * r t := by
          intro t ht hnt
          have htL : t < L := by simpa using ht
          have hts : t ∉ S := fun hts => hnt (Finset.mem_erase.2 ⟨by omega, hts⟩)
          exact hD t (by simp only [Finset.mem_range]; omega) hts
        have key := ih (S.erase L) hsub hI0 hD0
        have hcard : S.card = (S.erase L).card + 1 := by
          have h1 : 0 < S.card := Finset.card_pos.2 ⟨L, hL⟩
          have h2 := Finset.card_erase_of_mem hL
          omega
        have hpl : (2 * r L) * ∏ t ∈ S.erase L, (2 * r t) = ∏ t ∈ S, (2 * r t) :=
          Finset.mul_prod_erase S (fun t => 2 * r t) hL
        have hph : (2 * r L + 1) * ∏ t ∈ S.erase L, (2 * r t + 1)
            = ∏ t ∈ S, (2 * r t + 1) :=
          Finset.mul_prod_erase S (fun t => 2 * r t + 1) hL
        rw [hI L hL, hcard, ← hpl, ← hph, pow_succ, pow_succ]
        linear_combination (2 * (2 * r L + 1)) * key
      · -- the last letter is `D`
        have hsub : S ⊆ range L := by
          intro t ht
          have hlt : t < L + 1 := by simpa using hS ht
          have htne : t ≠ L := fun h => hL (h ▸ ht)
          simp only [Finset.mem_range]
          omega
        have hD0 : ∀ t ∈ range L, t ∉ S → r (t + 1) = 2 * r t := by
          intro t ht hnt
          have htL : t < L := by simpa using ht
          exact hD t (by simp only [Finset.mem_range]; omega) hnt
        have key := ih S hsub hI hD0
        rw [hD L (by simp) hL, pow_succ]
        linear_combination 2 * key

/-- The identity exactly as the prose states it, with its positivity hypotheses present.
Those hypotheses are not used: the identity is pure algebra over `ℚ`. -/
theorem path_product_pos (r : ℕ → ℚ) (L : ℕ) (S : Finset ℕ)
    (_hpos : ∀ t ≤ L, 0 < r t) (hS : S ⊆ range L)
    (hI : ∀ t ∈ S, r (t + 1) = (2 * r t + 1) / 3)
    (hD : ∀ t ∈ range L, t ∉ S → r (t + 1) = 2 * r t) :
    r L * 3 ^ S.card * ∏ t ∈ S, (2 * r t)
      = 2 ^ L * r 0 * ∏ t ∈ S, (2 * r t + 1) :=
  path_product r L S hS hI hD

/-- Corollary: a weight `lam` transported along the path by the slope `2 ^ L / 3 ^ i`
exchanges the two `I`-step products. -/
theorem path_product_slope (r : ℕ → ℚ) (L : ℕ) (S : Finset ℕ) (lam0 lamL : ℚ)
    (hS : S ⊆ range L)
    (hI : ∀ t ∈ S, r (t + 1) = (2 * r t + 1) / 3)
    (hD : ∀ t ∈ range L, t ∉ S → r (t + 1) = 2 * r t)
    (hlam : lamL = lam0 * 2 ^ L / 3 ^ S.card) :
    lamL * r 0 * ∏ t ∈ S, (2 * r t + 1)
      = lam0 * r L * ∏ t ∈ S, (2 * r t) := by
  have key := path_product r L S hS hI hD
  have h3 : (3 : ℚ) ^ S.card ≠ 0 := by positivity
  subst hlam
  field_simp
  linear_combination (-lam0) * key

/-- The corollary with the prose's positivity hypotheses present. -/
theorem path_product_slope_pos (r : ℕ → ℚ) (L : ℕ) (S : Finset ℕ) (lam0 lamL : ℚ)
    (_hpos : ∀ t ≤ L, 0 < r t) (_hlam0 : 0 < lam0) (hS : S ⊆ range L)
    (hI : ∀ t ∈ S, r (t + 1) = (2 * r t + 1) / 3)
    (hD : ∀ t ∈ range L, t ∉ S → r (t + 1) = 2 * r t)
    (hlam : lamL = lam0 * 2 ^ L / 3 ^ S.card) :
    lamL * r 0 * ∏ t ∈ S, (2 * r t + 1)
      = lam0 * r L * ∏ t ∈ S, (2 * r t) :=
  path_product_slope r L S lam0 lamL hS hI hD hlam

/-! ## Word form: the path is driven by a word in `{D, I}` -/

/-- A backward D/I word.  `false` is the step `D : r ↦ 2 * r`, `true` the step
`I : r ↦ (2 * r + 1) / 3`. -/
abbrev Word := List Bool

/-- Value reached by running the word `w` from the seed `r`. -/
def pathVal : Word → ℚ → ℚ
  | [], r => r
  | false :: w, r => pathVal w (2 * r)
  | true :: w, r => pathVal w ((2 * r + 1) / 3)

/-- Number of `I`-letters of the word, the exponent `i`. -/
def iCount : Word → ℕ
  | [] => 0
  | false :: w => iCount w
  | true :: w => iCount w + 1

/-- `∏_{t ∈ S} (2 * r t)` along the word. -/
def iProdLow : Word → ℚ → ℚ
  | [], _ => 1
  | false :: w, r => iProdLow w (2 * r)
  | true :: w, r => (2 * r) * iProdLow w ((2 * r + 1) / 3)

/-- `∏_{t ∈ S} (2 * r t + 1)` along the word. -/
def iProdHigh : Word → ℚ → ℚ
  | [], _ => 1
  | false :: w, r => iProdHigh w (2 * r)
  | true :: w, r => (2 * r + 1) * iProdHigh w ((2 * r + 1) / 3)

/-- The same identity, stated recursively over a word in `{D, I}`. -/
theorem word_path_product (w : Word) (r : ℚ) :
    pathVal w r * 3 ^ iCount w * iProdLow w r
      = 2 ^ w.length * r * iProdHigh w r := by
  induction w generalizing r with
  | nil => simp [pathVal, iCount, iProdLow, iProdHigh]
  | cons b w ih =>
      cases b with
      | false =>
          simp only [pathVal, iCount, iProdLow, iProdHigh, List.length_cons, pow_succ]
          linear_combination ih (2 * r)
      | true =>
          simp only [pathVal, iCount, iProdLow, iProdHigh, List.length_cons, pow_succ]
          linear_combination (3 * (2 * r)) * ih ((2 * r + 1) / 3)

/-- Word form of the slope corollary. -/
theorem word_path_product_slope (w : Word) (r lam0 lamL : ℚ)
    (hlam : lamL = lam0 * 2 ^ w.length / 3 ^ iCount w) :
    lamL * r * iProdHigh w r = lam0 * pathVal w r * iProdLow w r := by
  have key := word_path_product w r
  have h3 : (3 : ℚ) ^ iCount w ≠ 0 := by positivity
  subst hlam
  field_simp
  linear_combination (-lam0) * key

end BackwardPathProduct

end CollatzConjecture
