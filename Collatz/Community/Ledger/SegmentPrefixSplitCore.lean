import Collatz.Community.Ledger.SegmentWeightClassCore

/- Segment replacement, prefix-split arithmetic slice
   (lean-6f7d1ee658ad, Lemma D of n-4b1ba8f822).
   Three-way weight split arithmetic only.  Triangular
   splice injectivity and parity instantiation remain
   explicit unproved inputs; remainder released open. -/

namespace SegmentPrefixSplitCore

/-- Three-way split: weights on [0,j1), [j1,j2), [j2,J)
    sum to the total weight s; replacing the middle V
    segment by the U segment of weight segV + k gives
    total s + k. -/
theorem three_way_split {pre segV segU post s k : Nat}
    (htotal : pre + segV + post = s)
    (hseg : segU = segV + k) :
    pre + segU + post = s + k := by omega

/-- Prefix lengths: j1 < j2 ≤ J gives segment length
    j2 - j1 ≥ 1, suffix length J - j2, and
    j1 + (j2 - j1) + (J - j2) = J. -/
theorem prefix_lengths {j1 j2 J : Nat}
    (h1 : j1 < j2) (h2 : j2 ≤ J) :
    1 ≤ j2 - j1 ∧ j1 + (j2 - j1) + (J - j2) = J := by omega

/-- Weight bounds per piece: each piece weight is at most
    its length, so s ≤ J when all three pieces obey it. -/
theorem weight_le_length {pre segV post j1 j2 J s : Nat}
    (h1 : j1 < j2) (h2 : j2 ≤ J)
    (hpre : pre ≤ j1) (hseg : segV ≤ j2 - j1)
    (hpost : post ≤ J - j2)
    (htotal : pre + segV + post = s) :
    s ≤ J := by omega

/-- Assembly with triangular injectivity explicit. -/
theorem package
    (triangularInjectivity parityInstance : Prop)
    (ht : triangularInjectivity) (hp : parityInstance)
    {pre segV segU post s k : Nat}
    (htotal : pre + segV + post = s)
    (hseg : segU = segV + k) :
    triangularInjectivity ∧ parityInstance ∧
      pre + segU + post = s + k :=
  ⟨ht, hp, three_way_split htotal hseg⟩

end SegmentPrefixSplitCore
