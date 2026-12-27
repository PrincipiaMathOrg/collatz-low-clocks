import Mathlib

/- First-tie prefix replacement binomial bound: abstract core.
Staged slice of lean-6f5101681368. The mutually inverse
prefix-preserving bijection V <-> U, the parity-equivalence
instantiation V = 3^d (U+1) - 1, and injectivity of the actual
replacement map are NOT established here. This file proves
the mechanism layer: a first tying prefix exists whenever any
tie exists; replacing that prefix changes weight s to exactly
s + d; and any injection of the tying weight-s strings into
weight-(s+d) strings bounds their count by Nat.choose J (s+d).
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.FirstTieBinomialCore

/-- First tie: if prefix weights tie somewhere at or before
J, there is a least tying index, with no tie before it. -/
theorem first_tie_exists {J d : ℕ} {wtV wtU : ℕ → ℕ}
    (h : ∃ i ≤ J, d + wtV i = wtU i) :
    ∃ i ≤ J, d + wtV i = wtU i ∧
      ∀ j < i, d + wtV j ≠ wtU j := by
  classical
  obtain ⟨i, hiJ, hi⟩ := h
  set S : Set ℕ := {i | i ≤ J ∧ d + wtV i = wtU i} with hS
  have hne : S.Nonempty := ⟨i, hiJ, hi⟩
  refine ⟨Nat.find hne, (Nat.find_spec hne).1, (Nat.find_spec hne).2,
    fun j hj htie => ?_⟩
  have hjS : j ∈ S := ⟨le_trans hj.le (Nat.find_spec hne).1, htie⟩
  exact absurd hj (not_lt.mpr (Nat.find_min' hne hjS))

/-- Replacement weight: at a tying prefix, swapping the V
prefix (weight wtV) for the U prefix (weight d + wtV) in a
weight-s string gives weight exactly s + d. -/
theorem replacement_weight {d s wtV wtU : ℕ}
    (htie : d + wtV = wtU) (hle : wtV ≤ s) :
    wtU + (s - wtV) = s + d := by omega

/-- Binomial bound from an injection: if the tying strings
(in a finset A of length-J strings, represented as finsets of
positions) inject into weight-(s+d) strings, then
|A| <= Nat.choose J (s+d). -/
theorem binomial_bound {J s d : ℕ}
    (A : Finset (Finset (Fin J)))
    (f : Finset (Fin J) → Finset (Fin J))
    (hmaps : ∀ a ∈ A, (f a).card = s + d)
    (hinj : Set.InjOn f A) :
    A.card ≤ Nat.choose J (s + d) := by
  have hle : A.card ≤
      (Finset.powersetCard (s + d)
        (Finset.univ : Finset (Fin J))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hmaps a ha⟩
    · exact hinj
  rwa [Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hle

/-- The binomial bound is at most the total number 2^J of
length-J strings. -/
theorem choose_le_two_pow (J k : ℕ) :
    Nat.choose J k ≤ 2 ^ J := by
  have hsum : ∑ i ∈ Finset.range (J + 1), Nat.choose J i = 2 ^ J :=
    Nat.sum_range_choose J
  by_cases hk : k ≤ J
  · rw [← hsum]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · have : Nat.choose J k = 0 :=
      Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)
    rw [this]
    exact Nat.zero_le _

/-- Weight of a length-J string is at most J, so a tying
weight-s string with the replacement bound forces s + d
to be a meaningful index only when s + d <= J; otherwise
the binomial bound is vacuous (choose = 0) and no tying
string can inject. -/
theorem no_tie_of_excess {J s d : ℕ} (h : J < s + d)
    (A : Finset (Finset (Fin J)))
    (f : Finset (Fin J) → Finset (Fin J))
    (hmaps : ∀ a ∈ A, (f a).card = s + d)
    (hinj : Set.InjOn f A) : A.card = 0 := by
  have hle := binomial_bound A f hmaps hinj
  rw [Nat.choose_eq_zero_of_lt h] at hle
  exact Nat.eq_zero_of_le_zero hle

end CollatzConjecture.FirstTieBinomialCore
