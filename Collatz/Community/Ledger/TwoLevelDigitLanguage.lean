import Mathlib

/-!
# The two-level digit language is exactly "7 of 9"

Lemma 1 of note n-d1d914da98 (Dingus183 for @mali).  A row is a word `F` with letters in
`{1,2}` that is nondecreasing across every gap-1 date (`F i ≤ F (i+1)` when `G i`); this is
the admissibility rule `(h_i,h_{i+1}) ≠ (0,1)` with `F = 2 - h`.  A digit word is a
difference `c = F' - F` of two rows on the same template.  When gap-1 dates are isolated,
the digit words are exactly the words over `{-1,0,1}` that avoid the two pairs `(1,-1)`
and `(-1,1)` at gap-1 dates.
-/

namespace CollatzConjecture.TwoLevelDigitLanguage

/-- An admissible row of length `n` on the template with gap-1 dates `G`. -/
def Row (G : ℕ → Prop) (n : ℕ) (F : ℕ → ℤ) : Prop :=
  (∀ i < n, F i = 1 ∨ F i = 2) ∧ ∀ i, G i → i + 1 < n → F i ≤ F (i + 1)

/-- The local "7 of 9" rule for digit words. -/
def DigitOK (G : ℕ → Prop) (n : ℕ) (c : ℕ → ℤ) : Prop :=
  (∀ i < n, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧
    ∀ i, G i → i + 1 < n → ¬ (c i = 1 ∧ c (i + 1) = -1) ∧ ¬ (c i = -1 ∧ c (i + 1) = 1)

/-- Necessity: the difference of two rows obeys the rule (no isolation needed). -/
theorem digitOK_of_rows {G : ℕ → Prop} {n : ℕ} {F F' c : ℕ → ℤ}
    (hF : Row G n F) (hF' : Row G n F') (hc : ∀ i < n, c i = F' i - F i) :
    DigitOK G n c := by
  refine ⟨fun i hi => ?_, fun i hg hi => ?_⟩
  · rw [hc i hi]
    rcases hF.1 i hi with h | h <;> rcases hF'.1 i hi with h' | h' <;> rw [h, h'] <;> omega
  · have hi0 : i < n := by omega
    have a := hF.2 i hg hi
    have b := hF'.2 i hg hi
    rw [hc i hi0, hc (i + 1) hi]
    rcases hF.1 i hi0 with h1 | h1 <;> rcases hF'.1 i hi0 with h2 | h2 <;>
      rcases hF.1 (i + 1) hi with h3 | h3 <;> rcases hF'.1 (i + 1) hi with h4 | h4 <;>
      omega

/-- The explicit pair of rows realizing a digit word. -/
def lowRow (G : ℕ → Prop) [DecidablePred G] (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  if c i = 1 then 1 else if c i = -1 then 2 else
    if i ≠ 0 ∧ G (i - 1) then 2 else 1

def highRow (G : ℕ → Prop) [DecidablePred G] (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  if c i = 1 then 2 else if c i = -1 then 1 else
    if i ≠ 0 ∧ G (i - 1) then 2 else 1

/-- Sufficiency: with isolated gap-1 dates every word obeying the rule is a digit word. -/
theorem rows_of_digitOK {G : ℕ → Prop} [DecidablePred G] {n : ℕ} {c : ℕ → ℤ}
    (hiso : ∀ i, G i → ¬ G (i + 1)) (hc : DigitOK G n c) :
    Row G n (lowRow G c) ∧ Row G n (highRow G c) ∧
      ∀ i < n, c i = highRow G c i - lowRow G c i := by
  obtain ⟨hval, hpair⟩ := hc
  refine ⟨⟨fun i _ => ?_, fun i hg hi => ?_⟩, ⟨fun i _ => ?_, fun i hg hi => ?_⟩, fun i hi => ?_⟩
  · unfold lowRow; split_ifs; all_goals simp
  · have hp := hpair i hg hi
    have hnot : ¬ (i ≠ 0 ∧ G (i - 1)) := by
      rintro ⟨h0, h1⟩
      have := hiso (i - 1) h1
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at this
      exact this hg
    have hnext : (i + 1 ≠ 0 ∧ G (i + 1 - 1)) := ⟨by omega, by simpa using hg⟩
    unfold lowRow
    rcases hval i (by omega) with h | h | h <;> rcases hval (i + 1) hi with h' | h' | h' <;>
      simp only [h, h', hnot, hnext] <;> norm_num <;> simp_all
  · unfold highRow; split_ifs; all_goals simp
  · have hp := hpair i hg hi
    have hnot : ¬ (i ≠ 0 ∧ G (i - 1)) := by
      rintro ⟨h0, h1⟩
      have := hiso (i - 1) h1
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at this
      exact this hg
    have hnext : (i + 1 ≠ 0 ∧ G (i + 1 - 1)) := ⟨by omega, by simpa using hg⟩
    unfold highRow
    rcases hval i (by omega) with h | h | h <;> rcases hval (i + 1) hi with h' | h' | h' <;>
      simp only [h, h', hnot, hnext] <;> norm_num <;> simp_all
  · unfold highRow lowRow
    rcases hval i hi with h | h | h <;> simp [h]

/-- **Lemma 1 (n-d1d914da98).** With isolated gap-1 dates, a word is the difference of two
admissible rows iff it lies in `{-1,0,1}` and avoids `(1,-1)`, `(-1,1)` at gap-1 dates. -/
theorem digit_language {G : ℕ → Prop} [DecidablePred G] {n : ℕ} {c : ℕ → ℤ}
    (hiso : ∀ i, G i → ¬ G (i + 1)) :
    DigitOK G n c ↔ ∃ F F', Row G n F ∧ Row G n F' ∧ ∀ i < n, c i = F' i - F i := by
  constructor
  · intro h
    obtain ⟨a, b, e⟩ := rows_of_digitOK hiso h
    exact ⟨_, _, a, b, e⟩
  · rintro ⟨F, F', a, b, e⟩
    exact digitOK_of_rows a b e

end CollatzConjecture.TwoLevelDigitLanguage
