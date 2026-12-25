import Mathlib

/-
QTrans pair equality (abstract classes) for the part
"QTrans pair equality formalize" (lean-bc2ec68138c5).

Goal text: "Formalize QTrans(c,b) iff direct b or pair equality, and
Close(h) iff capped Close^{<RB}(h') under bridge, abstract classes.
Why: This serves noDivergentOrbit and noNontrivialCycle through
residual transfer logic."

Honest scope: the concrete QTrans/Close/RB definitions from the
source part are not attached.  This file formalizes the abstract
class logic exactly as stated: QTrans is the direct-or-pair-equality
disjunction, with its iff characterization, reflexivity, symmetry and
transitivity properties, and the Close/capped-Close equivalence
under an explicit bridge hypothesis.  Identification with the
residual classes remains unproved; no callback is discharged.
-/

namespace CollatzConjecture.QTransPairEquality

variable {α : Type*}

/-- Abstract transfer relation: `QTrans direct c b` holds when `b` is
reached directly from `c` (predicate `direct`) or by pair equality
`c = b`. -/
def QTrans (direct : α → α → Prop) (c b : α) : Prop :=
  direct c b ∨ c = b

/-- The stated characterization, as an iff. -/
theorem qtrans_iff {direct : α → α → Prop} {c b : α} :
    QTrans direct c b ↔ direct c b ∨ c = b :=
  Iff.rfl

/-- Pair equality always transfers. -/
theorem qtrans_of_eq {direct : α → α → Prop} {c b : α}
    (h : c = b) : QTrans direct c b :=
  Or.inr h

/-- Direct reach always transfers. -/
theorem qtrans_of_direct {direct : α → α → Prop} {c b : α}
    (h : direct c b) : QTrans direct c b :=
  Or.inl h

/-- Reflexivity: every class transfers to itself by pair equality. -/
theorem qtrans_refl {direct : α → α → Prop} (c : α) :
    QTrans direct c c :=
  Or.inr rfl

/-- If transfer holds with no direct edge, it must be pair equality. -/
theorem eq_of_qtrans_of_not_direct {direct : α → α → Prop} {c b : α}
    (h : QTrans direct c b) (hnd : ¬ direct c b) : c = b :=
  h.resolve_left hnd

/-- Transitivity when the direct relation is transitive: pair
equality steps can be absorbed on either side. -/
theorem qtrans_trans {direct : α → α → Prop}
    (htrans : ∀ x y z, direct x y → direct y z → direct x z)
    {c b d : α} (h₁ : QTrans direct c b) (h₂ : QTrans direct b d) :
    QTrans direct c d := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact Or.inl (htrans c b d h₁ h₂)
    · exact Or.inl h₁
  · exact h₂

/-- Symmetry when the direct relation is symmetric. -/
theorem qtrans_symm {direct : α → α → Prop}
    (hsymm : ∀ x y, direct x y → direct y x)
    {c b : α} (h : QTrans direct c b) : QTrans direct b c := by
  rcases h with h | rfl
  · exact Or.inl (hsymm c b h)
  · exact Or.inr rfl

/-- Monotonicity in the direct relation. -/
theorem qtrans_mono {direct direct' : α → α → Prop}
    (hmono : ∀ x y, direct x y → direct' x y)
    {c b : α} (h : QTrans direct c b) : QTrans direct' c b := by
  rcases h with h | h
  · exact Or.inl (hmono c b h)
  · exact Or.inr h

/-- Close bridge: under the bridge hypothesis that capped closure at
the bridged representative `h'` is equivalent to closure at `h`
whenever the bridge relation holds, `Close h ↔ CloseCap h'`.
The bridge itself is an explicit hypothesis, not proved here. -/
theorem close_iff_capped_of_bridge
    {Close CloseCap : α → Prop} {bridge : α → α → Prop}
    {h h' : α} (hb : bridge h h')
    (hbridge : ∀ x y, bridge x y → (Close x ↔ CloseCap y)) :
    Close h ↔ CloseCap h' :=
  hbridge h h' hb

/-- Combined transfer: if `QTrans` moves `c` to `b`, the bridge
relates `b` to `b'`, and closure is invariant under both steps, then
`Close c ↔ CloseCap b'`. -/
theorem close_transfer
    {direct bridge : α → α → Prop} {Close CloseCap : α → Prop}
    {c b b' : α} (hq : QTrans direct c b) (hb : bridge b b')
    (hinv : ∀ x y, QTrans direct x y → (Close x ↔ Close y))
    (hbridge : ∀ x y, bridge x y → (Close x ↔ CloseCap y)) :
    Close c ↔ CloseCap b' :=
  (hinv c b hq).trans (hbridge b b' hb)

end CollatzConjecture.QTransPairEquality
