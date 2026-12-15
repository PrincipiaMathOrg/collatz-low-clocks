/-
External sign iff previous comparison, phase-82 (abstract core).

Verification/formalization of tcejvan19's statement in findings note
n-7352cad37b (s=18 phase-82 classes): both phase-82 protected points
satisfy `External.rank x = 2 * previous x + 1`, hence
`External.rank c < External.rank B` iff `previous c < previous B`;
and for a surviving Live buyer `B'`, the rank test is stated as
`previous c < previous B'` or
`(¬ Live c ∧ Supports (previous c) (previous B'))`.

This file formalizes only that comparison arithmetic.  It does not
identify `previous`, `rank`, `Live` or `Supports` with the landed
Row314 definitions, does not prove the phase-82 rank formula at any
actual buyer/helper, does not prove meetings/Mark/Shield membership,
and discharges no callback.  Those identifications are explicit
remaining links, as is the interface implication
`¬ Live c → Supports (previous c) (previous B') →
  previous c < previous B'`
needed to read the disjunctive test as a pure rank comparison: the
countermodel at the end shows the rank formula alone does not imply
the disjunctive iff for an arbitrary `Supports` predicate.

The s=18 class formulas from the note are included only as residue
arithmetic: both arms are `82 mod 576` (and `1 mod 9`) for every `w`.
-/

namespace ExternalSignPrevious

variable {Point : Type}
variable (previous rank : Point → Nat)
variable (Phase82 Live : Point → Prop)
variable (Supports : Nat → Nat → Prop)

/-- The phase-82 rank formula, as an explicit hypothesis: every
phase-82 point has external rank twice its previous budget plus one. -/
def RankFormula : Prop :=
  ∀ x : Point, Phase82 x → rank x = 2 * previous x + 1

/-- Main comparison: for phase-82 `c` and `B`, external rank order is
exactly previous-budget order. -/
theorem rank_lt_iff_previous_lt (hF : RankFormula previous rank Phase82)
    {c B : Point} (hc : Phase82 c) (hB : Phase82 B) :
    rank c < rank B ↔ previous c < previous B := by
  rw [hF c hc, hF B hB]
  omega

/-- Equality form: phase-82 external ranks agree iff previous budgets
agree. -/
theorem rank_eq_iff_previous_eq (hF : RankFormula previous rank Phase82)
    {c B : Point} (hc : Phase82 c) (hB : Phase82 B) :
    rank c = rank B ↔ previous c = previous B := by
  rw [hF c hc, hF B hB]
  omega

/-- Non-strict form, for completeness. -/
theorem rank_le_iff_previous_le (hF : RankFormula previous rank Phase82)
    {c B : Point} (hc : Phase82 c) (hB : Phase82 B) :
    rank c ≤ rank B ↔ previous c ≤ previous B := by
  rw [hF c hc, hF B hB]
  omega

/-- Phase-82 external rank is odd, and the previous budget is recovered
as `(rank x - 1) / 2`. -/
theorem previous_eq_rank_sub_one_div_two
    (hF : RankFormula previous rank Phase82)
    {x : Point} (hx : Phase82 x) :
    rank x % 2 = 1 ∧ (rank x - 1) / 2 = previous x := by
  rw [hF x hx]
  omega

/-- Disjunctive rank test for a surviving buyer `B'`: assuming the
rank formula at `c` and `B'`, and the interface implication that a
non-Live supported helper is already strictly cheaper in previous
budget, the rank comparison is equivalent to
`previous c < previous B'` or the non-Live Supports disjunct.
In fact under that implication the disjunct is redundant: both sides
are equivalent to the pure previous comparison. -/
theorem rank_lt_iff_previous_or_supports
    (hF : RankFormula previous rank Phase82)
    {c B' : Point} (hc : Phase82 c) (hB' : Phase82 B')
    (hSupp : ¬ Live c → Supports (previous c) (previous B') →
      previous c < previous B') :
    rank c < rank B' ↔
      previous c < previous B' ∨
        (¬ Live c ∧ Supports (previous c) (previous B')) := by
  rw [rank_lt_iff_previous_lt previous rank Phase82 hF hc hB']
  constructor
  · intro h
    exact Or.inl h
  · intro h
    cases h with
    | inl h => exact h
    | inr h => exact hSupp h.1 h.2

/-- Consumer form: a non-Live supported helper passes the external
rank test against a phase-82 surviving buyer, given the same interface
implication. -/
theorem rank_lt_of_not_live_supports
    (hF : RankFormula previous rank Phase82)
    {c B' : Point} (hc : Phase82 c) (hB' : Phase82 B')
    (hSupp : ¬ Live c → Supports (previous c) (previous B') →
      previous c < previous B')
    (hLive : ¬ Live c) (hS : Supports (previous c) (previous B')) :
    rank c < rank B' :=
  (rank_lt_iff_previous_lt previous rank Phase82 hF hc hB').2
    (hSupp hLive hS)

/-! ### s=18 class residues (note n-7352cad37b)

`c_R(w) = 257499315475717126546 + 2^6 * 3^41 * w` and
`c_L(w) = 11836945893723029390098 + 2^6 * 3^43 * w`.
Both are `82 mod 576` and `1 mod 9` for every `w`, since the slopes
are divisible by `576` resp. `9` and the intercepts have those
residues.  This is residue arithmetic only; it does not prove
Shield/Mark/Live status on either class. -/

def cR (w : Nat) : Nat :=
  257499315475717126546 + 2 ^ 6 * 3 ^ 41 * w

def cL (w : Nat) : Nat :=
  11836945893723029390098 + 2 ^ 6 * 3 ^ 43 * w

theorem mod_add_mul (C m k r : Nat) (h : C % m = r) :
    (C + m * k) % m = r := by
  rw [Nat.add_mul_mod_self_left]
  exact h

theorem cR_mod576 (w : Nat) : cR w % 576 = 82 := by
  have h : cR w = 257499315475717126546 + 576 * (3 ^ 39 * w) := by
    unfold cR
    have hpow : 3 ^ 41 = 9 * 3 ^ 39 := by
      rfl
    rw [hpow]
    omega
  rw [h]
  exact mod_add_mul _ _ _ _ rfl

theorem cL_mod576 (w : Nat) : cL w % 576 = 82 := by
  have h : cL w = 11836945893723029390098 + 576 * (3 ^ 41 * w) := by
    unfold cL
    have hpow : 3 ^ 43 = 9 * 3 ^ 41 := by
      rfl
    rw [hpow]
    omega
  rw [h]
  exact mod_add_mul _ _ _ _ rfl

theorem cR_mod9 (w : Nat) : cR w % 9 = 1 := by
  have h : cR w = 257499315475717126546 + 9 * (2 ^ 6 * 3 ^ 39 * w) := by
    unfold cR
    have hpow : 3 ^ 41 = 9 * 3 ^ 39 := by
      rfl
    rw [hpow]
    omega
  rw [h]
  exact mod_add_mul _ _ _ _ rfl

theorem cL_mod9 (w : Nat) : cL w % 9 = 1 := by
  have h : cL w = 11836945893723029390098 + 9 * (2 ^ 6 * 3 ^ 41 * w) := by
    unfold cL
    have hpow : 3 ^ 43 = 9 * 3 ^ 41 := by
      rfl
    rw [hpow]
    omega
  rw [h]
  exact mod_add_mul _ _ _ _ rfl

/-! ### Countermodel: the Supports interface implication is essential

With `previous c = 5`, `previous B' = 3`, ranks given by the formula
(`11` and `7`), `Live c` false and `Supports 5 3` true, the
disjunctive right-hand side holds while `rank c < rank B'` fails.
So the rank formula alone does not imply the disjunctive iff for an
arbitrary `Supports`; the implication
`¬ Live c → Supports (previous c) (previous B') →
  previous c < previous B'`
(or an equivalent landed Supports/rank identification) is a genuine
remaining link. -/

def cmPrevious : Bool → Nat := fun b => if b then 3 else 5
def cmRank : Bool → Nat := fun b => 2 * cmPrevious b + 1
def cmPhase82 : Bool → Prop := fun _ => True
def cmLive : Bool → Prop := fun _ => False
def cmSupports : Nat → Nat → Prop := fun _ _ => True

theorem cm_rank_formula :
    RankFormula cmPrevious cmRank cmPhase82 := by
  intro x _
  rfl

theorem cm_disjunctive_iff_fails :
    ¬ (cmRank false < cmRank true ↔
        cmPrevious false < cmPrevious true ∨
          (¬ cmLive false ∧
            cmSupports (cmPrevious false) (cmPrevious true))) := by
  intro h
  have hlt := h.2 (Or.inr ⟨fun hLive => hLive, trivial⟩)
  unfold cmRank cmPrevious at hlt
  simp at hlt

end ExternalSignPrevious

#print axioms ExternalSignPrevious.rank_lt_iff_previous_lt
#print axioms ExternalSignPrevious.rank_lt_iff_previous_or_supports
#print axioms ExternalSignPrevious.cR_mod576
#print axioms ExternalSignPrevious.cm_disjunctive_iff_fails
