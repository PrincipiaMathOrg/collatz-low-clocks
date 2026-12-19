namespace CollatzConjecture
namespace BridgeAdmissibleCleanSegment

/-- The comparison statement for a buyer/helper index `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- Iteration of an abstract shortcut step map. -/
def iter (T : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | a + 1, x => T (iter T a x)

/-- Forward reachability under an abstract shortcut step map. -/
def Reach (T : Nat → Nat) (x y : Nat) : Prop :=
  ∃ a : Nat, iter T a x = y

/-- Shortcut-invariance of the attached proposition. -/
def Invariant (P : Nat → Prop) (T : Nat → Nat) : Prop :=
  ∀ x, P x ↔ P (T x)

/-- Admissible helper indices in tcejvan19's bridge outline
(n-15fa4c5503): positive and `1 mod 9`. -/
def Admissible (c : Nat) : Prop :=
  0 < c ∧ c % 9 = 1

/-- Below-`W` induction hypothesis restricted to admissible helpers:
every admissible helper of strictly smaller rank already satisfies its
comparison.  This is the form in which a Unified `V(J)` or Guarded
Below hypothesis supplies a helper comparison; the concrete rank `W`
and the proof that a given purchase is admissible with `W c < W B`
remain explicit inputs, exactly the gap named in n-15fa4c5503. -/
def Below (W : Nat → Nat) (P : Nat → Prop) (B : Nat) : Prop :=
  ∀ c : Nat, Admissible c → W c < W B → Q P c

/-- A clean merger segment pair: both buyer arms reach a common
`y < B`, and no intermediate value on either segment is an `S`-form
at or above `B`, except `B` itself.  `S` is abstract here; identifying
it with the project's sparse set is a separate input. -/
def CleanMerger (S : Nat → Prop) (T : Nat → Nat) (B : Nat) : Prop :=
  ∃ s t y : Nat,
    y < B ∧
    iter T s B = y ∧
    iter T t (9 * B - 1) = y ∧
    (∀ i : Nat, i ≤ s → S (iter T i B) →
      iter T i B < B ∨ iter T i B = B) ∧
    (∀ i : Nat, i ≤ t → S (iter T i (9 * B - 1)) →
      iter T i (9 * B - 1) < B ∨ iter T i (9 * B - 1) = B)

theorem invariant_iterate {P : Nat → Prop} {T : Nat → Nat}
    (hP : Invariant P T) (a x : Nat) :
    P x ↔ P (iter T a x) := by
  induction a with
  | zero => exact Iff.rfl
  | succ a ih => exact ih.trans (hP _)

theorem invariant_reach {P : Nat → Prop} {T : Nat → Nat}
    (hP : Invariant P T) {x y : Nat} (h : Reach T x y) :
    P x ↔ P y := by
  rcases h with ⟨a, rfl⟩
  exact invariant_iterate hP a x

/-- Every `S`-form residue `10 mod 144` is admissible, since
`10 = 1 mod 9` (the observation recorded in audit n-4ec5370f8a). -/
theorem admissible_of_mod144_eq_ten {c : Nat} (hc : c % 144 = 10) :
    Admissible c := by
  constructor <;> omega

/-- Clean merger alone gives the comparison: both arms reach the same
`y`, and shortcut-invariance transports `P` along each segment.  The
cleanliness and `y < B` conditions are the segment hypotheses of the
outline; they are not needed for this transport step itself. -/
theorem q_of_clean_merger {S : Nat → Prop} {P : Nat → Prop}
    {T : Nat → Nat} {B : Nat}
    (hP : Invariant P T) (h : CleanMerger S T B) :
    Q P B := by
  rcases h with ⟨s, t, y, _hy, hs, ht, _hcleanB, _hcleanA⟩
  exact (invariant_iterate hP s B).trans
    (by rw [hs, ← ht]; exact (invariant_iterate hP t (9 * B - 1)).symm)

/-- Admissible purchase, straight pairing: Below `W` supplies `Q c`
for an admissible helper `c` with `W c < W B`, and the buyer arms
reach the helper arms `c` and `9c - 1`. -/
theorem q_of_admissible_purchase {W : Nat → Nat} {P : Nat → Prop}
    {T : Nat → Nat} {B c : Nat}
    (hP : Invariant P T) (hBelow : Below W P B)
    (hc : Admissible c) (hW : W c < W B)
    (hB : Reach T B c) (hA : Reach T (9 * B - 1) (9 * c - 1)) :
    Q P B :=
  (invariant_reach hP hB).trans
    ((hBelow c hc hW).trans (invariant_reach hP hA).symm)

/-- Admissible purchase, crossed pairing. -/
theorem q_of_admissible_purchase_crossed {W : Nat → Nat}
    {P : Nat → Prop} {T : Nat → Nat} {B c : Nat}
    (hP : Invariant P T) (hBelow : Below W P B)
    (hc : Admissible c) (hW : W c < W B)
    (hB : Reach T B (9 * c - 1)) (hA : Reach T (9 * B - 1) c) :
    Q P B :=
  (invariant_reach hP hB).trans
    ((hBelow c hc hW).symm.trans (invariant_reach hP hA).symm)

/-- The bridge statement as delegated (lean-7de9c6c96742, from
tcejvan19 n-15fa4c5503): Below `W`, an admissible helper `c` with
`W c < W B`, clean merger segments to `y < B`, and shortcut-invariant
`P` imply `P B ↔ P (9B - 1)`.  Mathematically the clean merger already
forces the comparison; the Below/admissible hypotheses are retained
because they are the outline's purchase-side inputs, and the purchase
variants above show where they are actually consumed.  What remains
open in the project is proving, for every invoked purchase, that it
is admissible with `W c < W B`, and instantiating `S`, `W`, `P`, `T`
with the project's definitions. -/
theorem bridge_admissible_clean_segment {S : Nat → Prop}
    {W : Nat → Nat} {P : Nat → Prop} {T : Nat → Nat} {B c : Nat}
    (hP : Invariant P T) (_hBelow : Below W P B)
    (_hc : Admissible c) (_hW : W c < W B)
    (hclean : CleanMerger S T B) :
    Q P B :=
  q_of_clean_merger hP hclean

/-- Combined bridge: either a clean merger, or an admissible
Below-`W` purchase in either pairing, gives `Q B`.  This is the
assembly form: segment analysis may terminate in a merger or in a
purchase, and both exits close the comparison. -/
theorem q_of_clean_merger_or_purchase {S : Nat → Prop}
    {W : Nat → Nat} {P : Nat → Prop} {T : Nat → Nat} {B : Nat}
    (hP : Invariant P T) (hBelow : Below W P B)
    (h : CleanMerger S T B ∨
      ∃ c : Nat, Admissible c ∧ W c < W B ∧
        ((Reach T B c ∧ Reach T (9 * B - 1) (9 * c - 1)) ∨
          (Reach T B (9 * c - 1) ∧ Reach T (9 * B - 1) c))) :
    Q P B := by
  rcases h with hclean | ⟨c, hc, hW, hpair⟩
  · exact q_of_clean_merger hP hclean
  · rcases hpair with ⟨hB, hA⟩ | ⟨hB, hA⟩
    · exact q_of_admissible_purchase hP hBelow hc hW hB hA
    · exact q_of_admissible_purchase_crossed hP hBelow hc hW hB hA

end BridgeAdmissibleCleanSegment
end CollatzConjecture
