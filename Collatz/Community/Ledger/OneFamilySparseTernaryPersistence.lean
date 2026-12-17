import Collatz.Community.Ledger.OneFamilySparseTernaryRefinement

namespace CollatzConjecture.OneFamilySparseTernaryPersistence
open TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)

def Bad (v : ℕ) : Prop :=
  let B := 10+144*v
  TriplingMersenneSupport.S B ∧ Residual4 B ∧
    ∃ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) ∧
      TriplingAgreementBelowWith V P B ∧ ¬Q P B

/-- This asks for some entire arithmetic progression of original failures
from any one. Each of its witnesses must satisfy its own original Below. -/
def Persistent : Prop :=
  ∀ v, Bad v → ∃ a d : ℕ, 0<d ∧ ∀ k, Bad (a+d*k)

private theorem obstruction (a d : ℕ) (pd : 0<d) (line : ∀ k, Bad (a+d*k)) : False := by
  obtain ⟨h,r,_,l,u,all⟩ := OneFamilySparseTernaryRefinement.every_progression a d pd
  obtain ⟨_,_,P,inv,below,bad⟩ := line r
  have first : ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P (10+144*(a+d*r)) → Q P (10+144*(a+d*r)) := by
    simpa using (all 0).2.2
  exact bad (first P inv below)

/-- Local persistence of the actual Below-qualified failure is equivalent to
the original full StepOn obligation on the retained fourth residual. -/
theorem original_iff : StepOn Residual4 ↔ Persistent := by
  constructor
  · intro yes v no
    obtain ⟨source,area,P,inv,below,fail⟩ := no
    exact False.elim (fail (yes P inv _ (by omega) source area below))
  · intro lift P inv B pos source area below
    by_contra fail
    have eqB : B=10+144*(B/144) := by
      obtain ⟨_,_,_,_,_,hm,_⟩ := TriplingOneFamilySparseRequests.sparse_iff.mp source
      omega
    have edge : Bad (B/144) := by
      change TriplingMersenneSupport.S (10+144*(B/144)) ∧ Residual4 (10+144*(B/144)) ∧ _
      rw [←eqB]
      exact ⟨source,area,P,inv,below,fail⟩
    obtain ⟨a,d,pd,line⟩ := lift (B/144) edge
    exact obstruction a d pd line

/-- An exact finite modular classification of the guarded failures would settle
the original criterion regardless of which of its residues it selects. -/
theorem of_periodic_classifier (m : ℕ) (pm : 0 < m) (flag : ℕ → Prop)
    (accurate : ∀ v, Bad v ↔ flag (v%m)) : StepOn Residual4 := by
  apply original_iff.mpr
  intro v bad
  refine ⟨v,m,pm,?_⟩
  intro k
  apply (accurate _).mpr
  simpa [Nat.add_mod] using (accurate v).mp bad

#print axioms original_iff
#print axioms of_periodic_classifier
end CollatzConjecture.OneFamilySparseTernaryPersistence
