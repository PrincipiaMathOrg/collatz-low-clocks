/-!
H = Live ∪ not-Live: Q(H) equivalence packaging (standalone).

Formalizes think-0c121a3e063d / critique n-c4434a2d9a, building on
n-34c233974a: the class-discount helper class `H = {c | c % 576 = 82}`
splits into `Live` (the ray-40 remaining parents, `Q` unproved and
equivalent to the open steps modulo guards) and not-`Live` (already
priced at the current rank).  Hence `Q` on all of `H`, with `Below`
transfer, implies the Remaining-form statement, and conversely
Remaining plus the not-Live priced input gives `Q` on `H`: `Q(H)` is
equivalent/enlarged, not a smaller input, and a phi discount on the
not-Live part is redundant.

Catalogue facts (`Live ⊆ H`, parent form `82 + 288h` with `Source`
giving residue 82 mod 576, not-Live pricing `off_source`/`menu`, and
the `open_steps_iff` link) are explicit hypotheses; no callback is
discharged here.
-/

namespace HLiveNotLiveQEquivalence

/-- The class-discount helper class. -/
def H (c : Nat) : Prop := c % 576 = 82

/-- Every `c` in `H` is `1 mod 9` (82 = 9*9 + 1, 576 = 64*9). -/
theorem h_mod_nine {c : Nat} (hc : H c) : c % 9 = 1 := by
  unfold H at hc
  omega

/-- Parent form: `82 + 288h` is in `H` exactly when `h` is even
(the `Source` guard in the catalogue forces this parity). -/
theorem parent_mem_H_iff (h : Nat) :
    H (82 + 288 * h) ↔ h % 2 = 0 := by
  unfold H
  omega

/-- The split of `H` into Live and not-Live parts. -/
theorem split (Live : Nat → Prop) {c : Nat} (hc : H c) :
    (H c ∧ Live c) ∨ (H c ∧ ¬ Live c) := by
  by_cases hl : Live c
  · exact Or.inl ⟨hc, hl⟩
  · exact Or.inr ⟨hc, hl⟩

/-- Remaining-form statement: every Source parent that is not
Purchased and has `Below` satisfies `Q`.  (Catalogue:
`Row314ResidualBuyerRank.Remaining` / ray-40 `Remaining` with the
extra not-Funded guard folded into `Purchased` here.) -/
def RemainingForm (parent : Nat → Nat) (Source Purchased Below Q : Nat → Prop) :
    Prop :=
  ∀ h : Nat, Source h → ¬ Purchased (parent h) → Below (parent h) →
    Q (parent h)

/-- `Q` on all of `H` (with `Below` transfer to parents) implies the
Remaining-form statement, given Source parents lie in `H`. -/
theorem remaining_of_QallH
    (parent : Nat → Nat) (Source Purchased Below Q : Nat → Prop)
    (hparentH : ∀ h : Nat, Source h → H (parent h))
    (hQallH : ∀ c : Nat, H c → Below c → Q c) :
    RemainingForm parent Source Purchased Below Q := by
  intro h hs _ hb
  exact hQallH (parent h) (hparentH h hs) hb

/-- Conversely, Remaining plus `Q` on the not-Live part of `H` gives
`Q` on all of `H`, provided Live points are Source parents passing
the Purchased guard (catalogue: Live = Source ray-40 parents, not
Purchased, not Funded).  So `Q(H)` is equivalent to Remaining modulo
the already-priced not-Live input: not a smaller obligation. -/
theorem QallH_of_remaining
    (parent : Nat → Nat) (Source Purchased Below Q Live : Nat → Prop)
    (hlive : ∀ c : Nat, Live c →
      ∃ h : Nat, parent h = c ∧ Source h ∧ ¬ Purchased c)
    (hrem : RemainingForm parent Source Purchased Below Q)
    (hnotlive : ∀ c : Nat, H c → ¬ Live c → Below c → Q c) :
    ∀ c : Nat, H c → Below c → Q c := by
  intro c hc hb
  by_cases hl : Live c
  · obtain ⟨h, rfl, hs, hp⟩ := hlive c hl
    exact hrem h hs hp hb
  · exact hnotlive c hc hl hb

/-- The equivalence packaging: under the catalogue hypotheses,
`Q` on all of `H` (with `Below`) iff Remaining plus not-Live `Q`.
The forward direction needs no not-Live input; the backward
direction shows the only unpaid content of `Q(H)` is Remaining. -/
theorem QallH_iff
    (parent : Nat → Nat) (Source Purchased Below Q Live : Nat → Prop)
    (hparentH : ∀ h : Nat, Source h → H (parent h))
    (hlive : ∀ c : Nat, Live c →
      ∃ h : Nat, parent h = c ∧ Source h ∧ ¬ Purchased c)
    (hnotlive : ∀ c : Nat, H c → ¬ Live c → Below c → Q c) :
    (∀ c : Nat, H c → Below c → Q c) ↔
      RemainingForm parent Source Purchased Below Q := by
  constructor
  · intro hQ
    exact remaining_of_QallH parent Source Purchased Below Q hparentH hQ
  · intro hrem
    exact QallH_of_remaining parent Source Purchased Below Q Live
      hlive hrem hnotlive

/-- Not-Live gain helpers are redundant: if the current rank already
prices a not-Live helper `c` strictly below buyer `B`
(catalogue `off_source`/`menu`), then `c` is affordable at the old
rank with no phi discount, whatever `phi` does on `H`. -/
theorem gain_helper_redundant
    (rank : Nat → Nat) (Live : Nat → Prop)
    (hpriced : ∀ B c : Nat, H c → ¬ Live c → rank c < rank B)
    {B c : Nat} (hc : H c) (hnl : ¬ Live c) :
    rank c < rank B :=
  hpriced B c hc hnl

/-- Hence a class discount can only add affordable helpers from the
Live part of `H` — exactly the unpaid remaining parents.  Any
genuinely new gain helper `c ∈ H` (not already priced below `B`)
must be Live. -/
theorem new_gain_helper_live
    (rank : Nat → Nat) (Live : Nat → Prop)
    (hpriced : ∀ B c : Nat, H c → ¬ Live c → rank c < rank B)
    {B c : Nat} (hc : H c) (hnew : ¬ rank c < rank B) :
    Live c := by
  exact Classical.byContradiction (fun hnl => hnew (hpriced B c hc hnl))

/-- Exact gain example from n-34c233974a: buyer `B = 3892313962`,
gain helper `c = 3892314322 ∈ H`, `c - B = 360`.  By
`new_gain_helper_live`, if this helper is not already priced below
`B` at the current rank then it is Live, i.e. part of the remaining
obligation itself. -/
theorem example_gain_helper :
    H 3892314322 ∧ 3892314322 - 3892313962 = 360 ∧
      3892313962 % 576 = 298 := by
  refine ⟨?_, by decide, by decide⟩
  unfold H
  decide

/-- Catalogue packaging: if `Q(H)` with `Below` transfer is
equivalent to the open steps (catalogue `open_steps_iff`), then
proving `Q(H)` is exactly proving the open steps — no false
progress.  The equivalence itself is the explicit hypothesis. -/
theorem open_steps_of_catalogue
    (parent : Nat → Nat) (Source Purchased Below Q Live : Nat → Prop)
    (OpenSteps : Prop)
    (hparentH : ∀ h : Nat, Source h → H (parent h))
    (hlive : ∀ c : Nat, Live c →
      ∃ h : Nat, parent h = c ∧ Source h ∧ ¬ Purchased c)
    (hnotlive : ∀ c : Nat, H c → ¬ Live c → Below c → Q c)
    (hcat : RemainingForm parent Source Purchased Below Q ↔ OpenSteps) :
    (∀ c : Nat, H c → Below c → Q c) ↔ OpenSteps :=
  (QallH_iff parent Source Purchased Below Q Live
    hparentH hlive hnotlive).trans hcat

end HLiveNotLiveQEquivalence

#print axioms HLiveNotLiveQEquivalence.h_mod_nine
#print axioms HLiveNotLiveQEquivalence.parent_mem_H_iff
#print axioms HLiveNotLiveQEquivalence.split
#print axioms HLiveNotLiveQEquivalence.remaining_of_QallH
#print axioms HLiveNotLiveQEquivalence.QallH_of_remaining
#print axioms HLiveNotLiveQEquivalence.QallH_iff
#print axioms HLiveNotLiveQEquivalence.gain_helper_redundant
#print axioms HLiveNotLiveQEquivalence.new_gain_helper_live
#print axioms HLiveNotLiveQEquivalence.example_gain_helper
#print axioms HLiveNotLiveQEquivalence.open_steps_of_catalogue
