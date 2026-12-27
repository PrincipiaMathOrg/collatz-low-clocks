import Mathlib

namespace SegmentReplacement

/-- Weight of a binary string `W` on positions `[a, b)`. -/
def wt (W : ℕ → Bool) (a b : ℕ) : ℕ :=
  ∑ p ∈ Finset.Ico a b, if W p then 1 else 0

/-- Splice: `V` on `[0, j1)`, `U` on `[j1, j2)`, `V` on `[j2, ∞)`. -/
def splice (V U : ℕ → Bool) (j1 j2 : ℕ) : ℕ → Bool :=
  fun p => if p < j1 then V p else if p < j2 then U p else V p

theorem wt_split {W : ℕ → Bool} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    wt W a c = wt W a b + wt W b c :=
  (Finset.sum_Ico_consecutive _ hab hbc).symm

theorem wt_congr {W W' : ℕ → Bool} {a b : ℕ}
    (h : ∀ p ∈ Finset.Ico a b, W p = W' p) :
    wt W a b = wt W' a b :=
  Finset.sum_congr rfl fun p hp => by rw [h p hp]

/-- Splice weight: replacing the `[j1, j2)` segment of `V` by that of
`U` changes the total weight on `[0, J)` by exactly the segment
weight difference. In particular if `wt V 0 J = s` and
`wt U j1 j2 = wt V j1 j2 + k`, the splice has weight `s + k`.
This is the weight computation in Lemma D; triangularity of the
bijection and injectivity of the least-`j2` splice map are explicit
unproved inputs for the counting step below. -/
theorem splice_weight {V U : ℕ → Bool} {j1 j2 J s k : ℕ}
    (hj1 : j1 ≤ j2) (hj2 : j2 ≤ J)
    (hV : wt V 0 J = s) (hseg : wt U j1 j2 = wt V j1 j2 + k) :
    wt (splice V U j1 j2) 0 J = s + k := by
  have hpre : wt (splice V U j1 j2) 0 j1 = wt V 0 j1 := by
    apply wt_congr
    intro p hp
    simp only [Finset.mem_Ico] at hp
    simp [splice, hp.2]
  have hmid : wt (splice V U j1 j2) j1 j2 = wt U j1 j2 := by
    apply wt_congr
    intro p hp
    simp only [Finset.mem_Ico] at hp
    simp [splice, not_lt.mpr hp.1, hp.2]
  have hsuf : wt (splice V U j1 j2) j2 J = wt V j2 J := by
    apply wt_congr
    intro p hp
    simp only [Finset.mem_Ico] at hp
    simp [splice, not_lt.mpr (le_trans hj1 hp.1), not_lt.mpr hp.1]
  have hsplitV : wt V 0 J = wt V 0 j1 + wt V j1 j2 + wt V j2 J := by
    rw [wt_split (Nat.zero_le j1) (le_trans hj1 hj2),
      wt_split hj1 hj2]
    ring
  have hsplitS : wt (splice V U j1 j2) 0 J
      = wt (splice V U j1 j2) 0 j1 + wt (splice V U j1 j2) j1 j2
        + wt (splice V U j1 j2) j2 J := by
    rw [wt_split (Nat.zero_le j1) (le_trans hj1 hj2),
      wt_split hj1 hj2]
    ring
  omega

/-- Counting interface: an injective map from a finite set `A` of
strings into weight-`(s+k)` strings on `[0, J)` bounds `A.card` by
the number of such strings. The identification of that number with
`Nat.choose J (s + k)`, and injectivity of the least-`j2` splice map
under two-sided triangularity, are explicit unproved inputs. -/
theorem card_le_of_injective_into_weight {J s k : ℕ}
    {A : Finset (ℕ → Bool)} {f : (ℕ → Bool) → (ℕ → Bool)}
    {T : Finset (ℕ → Bool)}
    (hT : ∀ W ∈ T, wt W 0 J = s + k)
    (hcard : T.card = Nat.choose J (s + k))
    (hmaps : ∀ V ∈ A, f V ∈ T)
    (hinj : Set.InjOn f A) :
    A.card ≤ Nat.choose J (s + k) := by
  rw [← hcard]
  exact Finset.card_le_card_of_injOn f hmaps hinj

/-- Package: splice weight `s + k` for every member of `A`, plus
injectivity and the weight-class count, gives the binomial bound
shape of Lemma D. -/
theorem binomial_bound_of_splice_injective {J s k : ℕ}
    {A : Finset (ℕ → Bool)} {f : (ℕ → Bool) → (ℕ → Bool)}
    {T : Finset (ℕ → Bool)}
    (hT : ∀ W ∈ T, wt W 0 J = s + k)
    (hcard : T.card = Nat.choose J (s + k))
    (hmaps : ∀ V ∈ A, f V ∈ T)
    (hinj : Set.InjOn f A) :
    A.card ≤ Nat.choose J (s + k) :=
  card_le_of_injective_into_weight hT hcard hmaps hinj

end SegmentReplacement
