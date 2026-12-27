import Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors

/-! # The ordinary meeting needed to join two smaller original comparisons

Each paid comparison identifies two ordinary orbit components for an
invariant label. With two such comparisons, their union is connected
exactly when one endpoint of the first meets one endpoint of the second.
For two scalar donors the four candidates can be read at their actual
forward endpoints, including the two mixed comparisons.
-/
namespace CollatzConjecture.OriginalTwoDonorBridges

open Function
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (Invariant Q upper)
open OriginalPositiveCenterTwoDonors (Donors)
open private component refl sym trans of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
open private clock from Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors

def Bridge (a b c d : ℕ) : Prop :=
  Meet a c ∨ Meet a d ∨ Meet b c ∨ Meet b d

/-- An invariant can distinguish two disjoint unions of ordinary components.
Thus one of the four proposed ordinary meetings is also necessary. -/
theorem two_comparisons (a b c d : ℕ) :
    (∀ P : ℕ → Prop, Invariant P → (P a ↔ P b) → (P c ↔ P d) → (P a ↔ P c)) ↔
    Bridge a b c d := by
  constructor
  · intro use
    by_contra missing
    have h : ¬Meet a c ∧ ¬Meet a d ∧ ¬Meet b c ∧ ¬Meet b d := by
      simpa only [Bridge, not_or] using missing
    let P := fun x => Meet a x ∨ Meet b x
    have inv : Invariant P := fun x => or_congr (component a x) (component b x)
    have pa : P a := Or.inl (refl a)
    have pb : P b := Or.inr (refl b)
    have pc : ¬P c := fun hit => hit.elim h.1 h.2.2.1
    have pd : ¬P d := fun hit => hit.elim h.2.1 h.2.2.2
    exact pc ((use P inv (iff_of_true pa pb) (iff_of_false pc pd)).mp pa)
  · rintro (ac|ad|bc|bd) P inv ab cd
    · exact of_meet inv ac
    · exact (of_meet inv ad).trans cd.symm
    · exact ab.trans (of_meet inv bc)
    · exact ab.trans ((of_meet inv bd).trans cd.symm)

private theorem switch {P : ℕ → Prop} (inv : Invariant P) {k m l n Y A D C E : ℕ}
    (h : Donors k m l n Y A D C E) :
    (Q P A ↔ (P Y ↔ P (upper D))) ∧ (Q P C ↔ (P (upper Y) ↔ P (upper E))) := by
  constructor
  · exact iff_congr (of_meet inv ⟨3*k+m,0,clock h.lower⟩)
      (of_meet inv ⟨3*k,0,h.lower.upper_arm⟩)
  · exact iff_congr (of_meet inv ⟨3*l+n,0,clock h.upper_donor⟩)
      (of_meet inv ⟨3*l,0,h.upper_donor.upper_arm⟩)

/-- At a genuine parent with two scalar donors, the alternatives are the
original meeting, either mixed meeting, or the residual upper-arm meeting.
The two smaller agreement hypotheses are the only induction calls. -/
theorem original_iff {d k₀ w B C₀ Z r k m l n Y A D C E : ℕ}
    (start : OriginalSignedWallIteration.ExactChain d k₀ w B C₀ Z)
    (terminal : OriginalSignedWallExitIteration.TerminalRun r Z Y)
    (h : Donors k m l n Y A D C E) :
    (∀ P : ℕ → Prop, Invariant P → Q P A → Q P C → Q P B) ↔
    Bridge Y (upper D) (upper Y) (upper E) := by
  rw [←two_comparisons]
  constructor
  · intro use P inv left right
    obtain ⟨a,c⟩ := switch inv h
    exact ((terminal.original start).1.agreement inv).mp (use P inv (a.mpr left) (c.mpr right))
  · intro use P inv left right
    obtain ⟨a,c⟩ := switch inv h
    exact ((terminal.original start).1.agreement inv).mpr (use P inv (a.mp left) (c.mp right))

#print axioms two_comparisons
#print axioms original_iff
end CollatzConjecture.OriginalTwoDonorBridges
