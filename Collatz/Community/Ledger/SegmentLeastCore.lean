import Collatz.Community.Ledger.SegmentReplacementCore

/- Segment replacement, least-j2 arithmetic slice
   (lean-6f7d1ee658ad, Lemma D of n-4b1ba8f822).
   Least segment endpoint and segment-weight arithmetic
   only.  Triangular-bijection injectivity of the splice
   map and the parity instantiation remain explicit
   unproved inputs; remainder released open. -/

namespace SegmentLeastCore

/-- Least segment endpoint: if some j2 in (j1, J] has the
    segment property P, there is a least such j2, and no
    smaller endpoint above j1 has P. -/
theorem least_segment {P : Nat → Prop} [DecidablePred P]
    {j1 J : Nat} (hex : ∃ j2, j1 < j2 ∧ j2 ≤ J ∧ P j2) :
    ∃ j2, j1 < j2 ∧ j2 ≤ J ∧ P j2 ∧
      ∀ j, j1 < j → j < j2 → ¬ P j := by
  classical
  have hex' : ∃ j, j1 < j ∧ j ≤ J ∧ P j := hex
  refine ⟨Nat.find hex', (Nat.find_spec hex').1,
    (Nat.find_spec hex').2.1, (Nat.find_spec hex').2.2, ?_⟩
  intro j hj1 hj2 hP
  exact Nat.find_min hex' hj2 ⟨hj1, le_trans (le_of_lt hj2)
    (Nat.find_spec hex').2.1, hP⟩

/-- Segment weight arithmetic: if the U segment weight is
    the V segment weight plus k, and the splice replaces
    the V segment by the U segment in a word of total
    weight s, the spliced weight is s + k. -/
theorem splice_weight {s segV segU k rest : Nat}
    (htotal : s = rest + segV) (hseg : segU = segV + k) :
    rest + segU = s + k := by omega

/-- Segment bounds: j1 < j2 ≤ J and k ≥ 1 give a nonempty
    segment inside the word and s + k > s. -/
theorem segment_bounds {j1 j2 J s k : Nat}
    (h1 : j1 < j2) (h2 : j2 ≤ J) (hk : 1 ≤ k) :
    1 ≤ j2 - j1 ∧ j1 < J ∧ s < s + k := by omega

/-- Binomial target is at least 1 when s + k ≤ J, so the
    counting bound is non-vacuous in that range. -/
theorem choose_pos {J s k : Nat} (h : s + k ≤ J) :
    1 ≤ Nat.choose J (s + k) :=
  Nat.choose_pos h

/-- Assembly with triangular injectivity and parity
    instantiation explicit. -/
theorem package
    (triangularInjectivity parityInstance : Prop)
    (ht : triangularInjectivity) (hp : parityInstance)
    {P : Nat → Prop} [DecidablePred P] {j1 J : Nat}
    (hex : ∃ j2, j1 < j2 ∧ j2 ≤ J ∧ P j2) :
    triangularInjectivity ∧ parityInstance ∧
      ∃ j2, j1 < j2 ∧ j2 ≤ J ∧ P j2 ∧
        ∀ j, j1 < j → j < j2 → ¬ P j :=
  ⟨ht, hp, least_segment hex⟩

end SegmentLeastCore
