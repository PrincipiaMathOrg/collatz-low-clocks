import Mathlib

/-!
# B1 slack survivor exclusion: exact first-failure words (2,1) and (5,3)

Source: literature notes `n-85e6a6a0fa` section 2 (Rhin finite core
leaves survivors `(2,1)`, `(5,3)`, excluded there by exact words),
`n-f98c98f936` section 3 (Ellison24 core leaves the same survivors),
and `n-bade2ebf1c` section 1 (first-failure scope: prefix ratios
above 1 before step `j`, B1 scope `n >= 2^(j-1)`, slack `T^j n >= n`).
The Ellison24 formalization (lean-30858049672c, lean-a) explicitly
does not prove survivor exclusion; this file is that missing finite
piece, distinct from it. Outside results (Ellison, Rhin) do not
enter here at all: no hypothesis about them is used or stated.
Knight Lemma 3.3 is not cited (do-not-cite-literal, `n-501c66abff`).

A word `w : List Bool` encodes steps of the accelerated Collatz map:
`true` is an odd step `x -> (3x+1)/2`, `false` an even step
`x -> x/2`. `aff w = (3^o, B, j)` is the affine form
`evalWord w x = (3^o * x + B) / 2^j`, proved over the rationals in
`evalWord_aff`. `FirstFailure w` says every nonempty proper prefix
has `2^length < 3^oddCount`, i.e. its ratio `3^o / 2^i` exceeds 1.
This hypothesis is essential for `(2,1)`: without it the word `01`
has `B = 2` and `n = 2` is the trivial cycle.

Finite checks (exact `decide` over all words of the given length):
length 2, one odd step, first failure forces the word `10` with
`B = 1`; length 5, three odd steps, first failure forces `11010`
(`B = 23`) or `11100` (`B = 19`), so `B <= 23`. Slack
`n <= evalWord w n` in B1 scope `2^(j-1) <= n` is then impossible:
`4n <= 3n + 1` with `n >= 2`, resp. `32n <= 27n + 23` with
`n >= 16` (`survivor_no_slack`).

Not claimed: identification of an actual Collatz orbit with a word
(the consumer supplies `evalWord w n` for its orbit), Ellison's or
Rhin's theorem, the B1 bound itself, S cover / StepOnS, or Collatz.
No axioms beyond the standard ones.
-/

namespace CollatzConjecture.SlackSurvivors

/-- Number of odd steps in a word. -/
def oddCount : List Bool → ℕ
  | [] => 0
  | true :: w => oddCount w + 1
  | false :: w => oddCount w

/-- One affine step on state `(A, B, k)`, meaning the current value
is `(A * x + B) / 2^k` in terms of the starting value `x`. -/
def stepState : ℕ × ℕ × ℕ → Bool → ℕ × ℕ × ℕ
  | (A, B, k), false => (A, B, k + 1)
  | (A, B, k), true => (3 * A, 3 * B + 2 ^ k, k + 1)

/-- Affine form of a word: `aff w = (3^o, B, j)`. -/
def aff (w : List Bool) : ℕ × ℕ × ℕ :=
  w.foldl stepState (1, 0, 0)

/-- Evaluate a word over the rationals. -/
def evalWord : List Bool → ℚ → ℚ
  | [], x => x
  | false :: w, x => evalWord w (x / 2)
  | true :: w, x => evalWord w ((3 * x + 1) / 2)

/-- First failure at the final step: every nonempty proper prefix
has ratio `3^o / 2^i > 1`. -/
def FirstFailure (w : List Bool) : Prop :=
  ∀ pre ∈ w.inits, pre ≠ [] → pre ≠ w →
    2 ^ pre.length < 3 ^ oddCount pre

instance (w : List Bool) : Decidable (FirstFailure w) := by
  unfold FirstFailure
  infer_instance

/-- All words of a given length, for the finite checks. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem mem_words {w : List Bool} {n : ℕ} :
    w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    constructor
    · intro hw
      simp only [words, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [ih.mp hv]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons b v =>
        have hv : v.length = n := by
          simpa using hw
        simp only [words, List.mem_append, List.mem_map]
        cases b
        · exact Or.inl ⟨v, ih.mpr hv, rfl⟩
        · exact Or.inr ⟨v, ih.mpr hv, rfl⟩

/-- Generalized affine fold: starting from `(A, B, k)`, the fold
multiplies `A` by `3^o`, sends `B` to `3^o * B + 2^k * B_w`, and
adds the word length to `k`. -/
theorem aff_aux (w : List Bool) (A B k : ℕ) :
    (w.foldl stepState (A, B, k)).1 = A * 3 ^ oddCount w ∧
    (w.foldl stepState (A, B, k)).2.1
      = 3 ^ oddCount w * B + 2 ^ k * (aff w).2.1 ∧
    (w.foldl stepState (A, B, k)).2.2 = k + w.length := by
  induction w generalizing A B k with
  | nil => simp [aff, oddCount]
  | cons b w ih =>
    cases b
    · have h := ih A B (k + 1)
      have haffB : (aff (false :: w)).2.1 = 2 * (aff w).2.1 := by
        have h1 := (ih 1 0 1).2.1
        have e : aff (false :: w) = w.foldl stepState (1, 0, 1) := rfl
        rw [e]
        simpa using h1
      have e : (false :: w).foldl stepState (A, B, k)
          = w.foldl stepState (A, B, k + 1) := rfl
      rw [e, h.1, h.2.1, h.2.2, haffB]
      simp only [oddCount, List.length_cons, pow_succ]
      refine ⟨by trivial, by ring, by omega⟩
    · have h := ih (3 * A) (3 * B + 2 ^ k) (k + 1)
      have haffB : (aff (true :: w)).2.1
          = 3 ^ oddCount w + 2 * (aff w).2.1 := by
        have h1 := (ih 3 1 1).2.1
        have e : aff (true :: w) = w.foldl stepState (3, 1, 1) := rfl
        rw [e]
        simpa using h1
      have e : (true :: w).foldl stepState (A, B, k)
          = w.foldl stepState (3 * A, 3 * B + 2 ^ k, k + 1) := rfl
      rw [e, h.1, h.2.1, h.2.2, haffB]
      simp only [oddCount, List.length_cons, pow_succ]
      refine ⟨by ring, by ring, by omega⟩

theorem aff_fst (w : List Bool) : (aff w).1 = 3 ^ oddCount w := by
  have h := (aff_aux w 1 0 0).1
  simpa [aff] using h

theorem aff_snd_snd (w : List Bool) : (aff w).2.2 = w.length := by
  have h := (aff_aux w 1 0 0).2.2
  simpa [aff] using h

theorem aff_cons_false_B (w : List Bool) :
    (aff (false :: w)).2.1 = 2 * (aff w).2.1 := by
  have h := (aff_aux w 1 0 1).2.1
  have e : aff (false :: w) = w.foldl stepState (1, 0, 1) := rfl
  rw [e]
  simpa using h

theorem aff_cons_true_B (w : List Bool) :
    (aff (true :: w)).2.1 = 3 ^ oddCount w + 2 * (aff w).2.1 := by
  have h := (aff_aux w 3 1 1).2.1
  have e : aff (true :: w) = w.foldl stepState (3, 1, 1) := rfl
  rw [e]
  simpa using h

/-- The affine identity over the rationals:
`2^j * evalWord w x = 3^o * x + B`. -/
theorem evalWord_aff (w : List Bool) (x : ℚ) :
    (2 : ℚ) ^ w.length * evalWord w x
      = 3 ^ oddCount w * x + ((aff w).2.1 : ℚ) := by
  induction w generalizing x with
  | nil => simp [aff, oddCount, evalWord]
  | cons b w ih =>
    cases b
    · have h := ih (x / 2)
      simp only [List.length_cons, oddCount, evalWord, pow_succ]
      rw [aff_cons_false_B]
      push_cast
      linear_combination 2 * h
    · have h := ih ((3 * x + 1) / 2)
      simp only [List.length_cons, oddCount, evalWord, pow_succ]
      rw [aff_cons_true_B]
      push_cast
      linear_combination 2 * h

/-- Finite check, survivor `(2,1)`: only the word `10`, `B = 1`. -/
theorem B_le_one {w : List Bool} (hlen : w.length = 2)
    (ho : oddCount w = 1) (hff : FirstFailure w) :
    (aff w).2.1 ≤ 1 := by
  have hw : w ∈ words 2 := mem_words.mpr hlen
  have key : ∀ v ∈ words 2, oddCount v = 1 → FirstFailure v →
      (aff v).2.1 ≤ 1 := by decide
  exact key w hw ho hff

/-- Finite check, survivor `(5,3)`: words `11010` (`B = 23`) and
`11100` (`B = 19`), so `B ≤ 23`. -/
theorem B_le_twentythree {w : List Bool} (hlen : w.length = 5)
    (ho : oddCount w = 3) (hff : FirstFailure w) :
    (aff w).2.1 ≤ 23 := by
  have hw : w ∈ words 5 := mem_words.mpr hlen
  have key : ∀ v ∈ words 5, oddCount v = 3 → FirstFailure v →
      (aff v).2.1 ≤ 23 := by decide
  exact key w hw ho hff

/-- Survivor exclusion: a first-failure word of type `(2,1)` or
`(5,3)` cannot have slack `n ≤ evalWord w n` in B1 scope
`2^(j-1) ≤ n`. -/
theorem survivor_no_slack {w : List Bool} {n : ℕ}
    (hcase : (w.length = 2 ∧ oddCount w = 1)
      ∨ (w.length = 5 ∧ oddCount w = 3))
    (hff : FirstFailure w)
    (hn : 2 ^ (w.length - 1) ≤ n)
    (hslack : (n : ℚ) ≤ evalWord w n) : False := by
  have hid := evalWord_aff w (n : ℚ)
  rcases hcase with ⟨hlen, ho⟩ | ⟨hlen, ho⟩
  · have hB := B_le_one hlen ho hff
    rw [hlen, ho] at hid
    rw [hlen] at hn
    norm_num at hid hn
    have hBq : ((aff w).2.1 : ℚ) ≤ 1 := by exact_mod_cast hB
    have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  · have hB := B_le_twentythree hlen ho hff
    rw [hlen, ho] at hid
    rw [hlen] at hn
    norm_num at hid hn
    have hBq : ((aff w).2.1 : ℚ) ≤ 23 := by exact_mod_cast hB
    have hnq : (16 : ℚ) ≤ n := by exact_mod_cast hn
    linarith

end CollatzConjecture.SlackSurvivors
