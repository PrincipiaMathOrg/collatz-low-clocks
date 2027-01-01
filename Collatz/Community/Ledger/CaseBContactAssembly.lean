import Mathlib

/-!
Case B contact-count assembly core (abstract, explicit hypotheses).

Source part `lean-ddcd2581888b`. This file proves only the assembly
skeleton and the exact finite anchors stated in the part:
* `(81 * 196609 - 1) / 8 = 1990666` exactly, and
  `1990666 ≤ (3/2)^36` in `ℚ` (exact-verified in Fractions first);
* a Kraft-weight counting bound: if every contact in a finite set
  carries weight `> 10^9 / 3^N` and the total weight is `≤ 1`
  (the landed Kraft/contraction input, taken here as an explicit
  hypothesis), then the contact count is `< 3^N / 10^9`;
* a fibre bound: a contact set mapping into a word set with every
  fibre of size `≤ F` has cardinality `≤ F * (word count)`.

NOT established here: the first-contact minimal word assignment,
prefix-freeness, the fibre bound `3^(r+6-o)`, the X0/X1/X2 split,
the forward X-run identity, or the identification of the abstract
contact set/weights with the actual Case B contacts. Those remain
explicit hypotheses / open links. Neither open Collatz step
(`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.CaseBContactAssembly

/-- Exact finite anchor: `(81 * 196609 - 1) / 8 = 1990666`. -/
theorem anchor_div : (81 * 196609 - 1) / 8 = 1990666 := by norm_num

/-- Exact finite anchor: `1990666 ≤ (3/2)^36` in `ℚ`. -/
theorem anchor_le : (1990666 : ℚ) ≤ (3 / 2) ^ 36 := by norm_num

/-- The three stated `u0` anchors for `N = 1, 2, 3` are distinct. -/
theorem u0_distinct : (191 : ℕ) ≠ 179 ∧ (191 : ℕ) ≠ 239 ∧ (179 : ℕ) ≠ 239 := by
  norm_num

/-- Kraft-weight counting bound. If every element of a finite contact
set carries weight strictly above `10^9 / 3^N` and the total weight
is at most `1`, then the contact count is below `3^N / 10^9`.
The weight lower bound and the total-weight (Kraft/contraction)
bound are explicit hypotheses. -/
theorem contact_card_lt {ι : Type*} (s : Finset ι) (w : ι → ℚ) (N : ℕ)
    (hw : ∀ i ∈ s, (10 ^ 9 : ℚ) / 3 ^ N < w i)
    (hsum : ∑ i ∈ s, w i ≤ 1) :
    (s.card : ℚ) < 3 ^ N / 10 ^ 9 := by
  have hpos : (0 : ℚ) < 3 ^ N := by positivity
  by_cases hs : s.Nonempty
  · have hcard : (s.card : ℚ) * ((10 ^ 9 : ℚ) / 3 ^ N) < 1 := by
      calc (s.card : ℚ) * ((10 ^ 9 : ℚ) / 3 ^ N)
          = ∑ _i ∈ s, (10 ^ 9 : ℚ) / 3 ^ N := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ i ∈ s, w i :=
            Finset.sum_lt_sum (fun i hi => le_of_lt (hw i hi))
              (by obtain ⟨i, hi⟩ := hs; exact ⟨i, hi, hw i hi⟩)
        _ ≤ 1 := hsum
    have h2 : (s.card : ℚ) * 10 ^ 9 < 3 ^ N := by
      have h3 := mul_lt_mul_of_pos_right hcard hpos
      rwa [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul] at h3
    exact (lt_div_iff₀ (by norm_num : (0 : ℚ) < 10 ^ 9)).mpr h2
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    simp [hs]

/-- Fibre bound: a contact set mapping into a word set, every fibre
of size at most `F`, has cardinality at most `F` times the word
count. The fibre bound itself is an explicit hypothesis. -/
theorem contact_card_le_fibre {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : Finset α) (f : ι → α) (F : ℕ)
    (hmaps : ∀ i ∈ s, f i ∈ t)
    (hfibre : ∀ a ∈ t, (s.filter (fun i => f i = a)).card ≤ F) :
    s.card ≤ F * t.card := by
  calc s.card = ∑ a ∈ t, (s.filter (fun i => f i = a)).card := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
    _ ≤ ∑ _a ∈ t, F := Finset.sum_le_sum hfibre
    _ = F * t.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end CollatzConjecture.CaseBContactAssembly
