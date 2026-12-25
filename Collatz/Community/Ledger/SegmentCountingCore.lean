import Collatz.Community.Ledger.GuardedB15MaskCore

namespace SegmentCounting

/-- Counting step of the segment-replacement bound (Lemma D,
n-4b1ba8f822): if the splice map sends a family `A` of
weight-`s` subsets of a `J`-element set injectively into the
weight-`(s+k)` subsets, then `A.card ≤ Nat.choose J (s+k)`.
Constructing the splice map from a triangular bijection and
proving its injectivity (least `j2` recovery) is the explicit
unproved identification input. -/
theorem card_le_choose_of_injOn {J s k : ℕ}
    (A : Finset (Finset (Fin J)))
    (f : Finset (Fin J) → Finset (Fin J))
    (hmaps : ∀ V ∈ A, f V ∈ Finset.powersetCard (s + k) Finset.univ)
    (hinj : Set.InjOn f A) :
    A.card ≤ Nat.choose J (s + k) := by
  have h := Finset.card_le_card_of_injOn f hmaps hinj
  rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h

/-- Degenerate range: if `s + k > J` the bound forces `A` empty,
since `Nat.choose J (s+k) = 0`. -/
theorem eq_empty_of_gt {J s k : ℕ} (h : J < s + k)
    (A : Finset (Finset (Fin J)))
    (f : Finset (Fin J) → Finset (Fin J))
    (hmaps : ∀ V ∈ A, f V ∈ Finset.powersetCard (s + k) Finset.univ)
    (hinj : Set.InjOn f A) :
    A = ∅ := by
  have hle := card_le_choose_of_injOn A f hmaps hinj
  rw [Nat.choose_eq_zero_of_lt h] at hle
  exact Finset.card_eq_zero.mp (Nat.le_zero.mp hle)

/-- The binomial bound is at most the total number `2^J` of
binary strings, so the segment bound is never vacuous in the
wrong direction. -/
theorem choose_le_two_pow (J m : ℕ) : Nat.choose J m ≤ 2 ^ J := by
  by_cases hm : m ≤ J
  · calc Nat.choose J m ≤ ∑ i ∈ Finset.range (J + 1), Nat.choose J i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ J := Nat.sum_range_choose J
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- Splice weight arithmetic: if the three segment weights of
`V` are `a, b, c` with `a + b + c = s` and the middle segment of
`U` has weight `b + k`, the spliced string (V on `[0,j1)`, U on
`[j1,j2)`, V on `[j2,J)`) has weight `s + k`. -/
theorem splice_weight {a b c s k : ℕ} (h : a + b + c = s) :
    a + (b + k) + c = s + k := by omega

/-- Conditional package: counting bound plus splice weight,
under the explicit splice-map hypotheses. -/
theorem package {J s k a b c : ℕ}
    (A : Finset (Finset (Fin J)))
    (f : Finset (Fin J) → Finset (Fin J))
    (hmaps : ∀ V ∈ A, f V ∈ Finset.powersetCard (s + k) Finset.univ)
    (hinj : Set.InjOn f A) (hwt : a + b + c = s) :
    A.card ≤ Nat.choose J (s + k) ∧ a + (b + k) + c = s + k :=
  ⟨card_le_choose_of_injOn A f hmaps hinj, splice_weight hwt⟩

end SegmentCounting
