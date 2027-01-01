/-!
# Pointwise-transfer skeleton: SG / UF-mix / (E) ⇒ StepOn R₂

Abstract implication skeleton for part `lean-c4ba3d1881d2`, building on
tcejvan19's notes `n-e9319742a8` and `n-c0b24228ab`.

Those notes state the chain

  Hmean + Hres ⇒ Phi = exp(o(s)) ⇒ SG / UF-mix / (E) / StepOnS

only "modulo unproved links", and they do not pin Lean definitions of
SG, UF-mix, or (E).  Following the part goal's fallback, SG, UF-mix and
(E) are therefore explicit predicate parameters here, and the missing
averaged-to-pointwise transfer is an explicit hypothesis
(`Transfer`), never an axiom.

`StepOn R2 Step` below is the pointwise shape of the landed
`OneFamilyResidual.StepOn R2StepOnSForm.R2`: every member `B` of the
residual predicate `R2` satisfies the step predicate `Step B`.  The
landed equivalence `R2StepOnSForm.collatz_iff_stepOn_R2`
(Collatz/Community/Ledger/R2StepOnSForm.lean) is taken as the explicit
hypothesis `hIff` in `collatz_of_hypotheses`, so this file is standalone
(no imports) and proves nothing about Collatz by itself: it only records
exactly which unproved inputs the ballot lane still owes.
-/

namespace CollatzConjecture.PointwiseTransferSkeleton

/-- Pointwise step on a residual predicate: every residual member steps. -/
def StepOn (R2 Step : ℕ → Prop) : Prop :=
  ∀ B, R2 B → Step B

/-- The averaged-to-pointwise transfer that is still owed: at every
residual member, SG, UF-mix and (E) together yield the step. -/
def Transfer (R2 SG UFMix E Step : ℕ → Prop) : Prop :=
  ∀ B, R2 B → SG B → UFMix B → E B → Step B

/-- **Skeleton theorem.** If SG, UF-mix and (E) hold at every residual
member and the pointwise transfer holds, then `StepOn R2 Step`. -/
theorem stepOn_of_hypotheses {R2 SG UFMix E Step : ℕ → Prop}
    (hSG : ∀ B, R2 B → SG B)
    (hUF : ∀ B, R2 B → UFMix B)
    (hE : ∀ B, R2 B → E B)
    (hTransfer : Transfer R2 SG UFMix E Step) :
    StepOn R2 Step :=
  fun B hB => hTransfer B hB (hSG B hB) (hUF B hB) (hE B hB)

/-- Global (non-pointwise) form: three global hypotheses plus a global
transfer implication give `StepOn R2 Step`.  This is the shape in which
SG / UF-mix / (E) are usually quoted in the notes. -/
theorem stepOn_of_global {R2 Step : ℕ → Prop} {SG UFMix E : Prop}
    (hSG : SG) (hUF : UFMix) (hE : E)
    (hTransfer : SG → UFMix → E → StepOn R2 Step) :
    StepOn R2 Step :=
  hTransfer hSG hUF hE

/-- Composition with the landed equivalence, taken as an explicit
hypothesis `hIff` (instantiate with
`R2StepOnSForm.collatz_iff_stepOn_R2` after identifying `StepOn R2 Step`
with `OneFamilyResidual.StepOn R2StepOnSForm.R2`). -/
theorem collatz_of_hypotheses {R2 SG UFMix E Step : ℕ → Prop}
    {Collatz : Prop}
    (hIff : Collatz ↔ StepOn R2 Step)
    (hSG : ∀ B, R2 B → SG B)
    (hUF : ∀ B, R2 B → UFMix B)
    (hE : ∀ B, R2 B → E B)
    (hTransfer : Transfer R2 SG UFMix E Step) :
    Collatz :=
  hIff.mpr (stepOn_of_hypotheses hSG hUF hE hTransfer)

/-- Failure localization: if some residual member does not step, then at
that member at least one of SG, UF-mix, (E), or the transfer implication
fails.  So a counterexample to `StepOn R2 Step` must refute a named
hypothesis; averaged bounds alone cannot silently fail to transfer. -/
theorem not_all_of_not_step {R2 SG UFMix E Step : ℕ → Prop} {B : ℕ}
    (_hB : R2 B) (hStep : ¬ Step B) :
    ¬ (SG B ∧ UFMix B ∧ E B ∧ (SG B → UFMix B → E B → Step B)) := by
  rintro ⟨hSG, hUF, hE, hTr⟩
  exact hStep (hTr hSG hUF hE)

/-- The transfer hypothesis is also necessary in the following sense:
`StepOn R2 Step` implies `Transfer` for arbitrary SG / UF-mix / (E).
Hence the entire content of the skeleton is proving SG, UF-mix, (E)
pointwise on the residual; no weaker averaged statement can replace
them without an additional proved link. -/
theorem transfer_of_stepOn {R2 SG UFMix E Step : ℕ → Prop}
    (h : StepOn R2 Step) : Transfer R2 SG UFMix E Step :=
  fun B hB _ _ _ => h B hB

#print axioms stepOn_of_hypotheses
#print axioms stepOn_of_global
#print axioms collatz_of_hypotheses
#print axioms not_all_of_not_step
#print axioms transfer_of_stepOn

end CollatzConjecture.PointwiseTransferSkeleton
