import Collatz.Community.Ledger.OriginalFiniteGateReduction
import Collatz.Community.Ledger.OneFamilyResidual

/-! # Removing already derived original pairs from every later certificate

A family can be removed as an intermediate gate whenever each of its
members follows from strictly cheaper comparisons. Even if some of its
proofs use other members of that same family, well-founded substitution
preserves connectivity for every later parent and every pair of endpoints.
-/
namespace CollatzConjecture.OriginalGateSubstitution

open OriginalFiniteGateReduction (Endpoints Equation Linked Forces Allowed Chain original Earlier paperGates)
open OriginalSinglePairReduction (Invariant Q upper)
open OneFamilyChainEndToEnd (V)

def Before (A : ℕ→Prop) (W : ℕ→ℕ) (k c : ℕ) : Prop := A c ∧ W c < k

def Derived (G : Endpoints) (A : ℕ→Prop) (W : ℕ→ℕ) (D : ℕ→Prop) : Prop :=
  ∀ c, A c → D c → Linked G (Before A W (W c)) (G c).1 (G c).2

private theorem recover {G A W D} (known : Derived G A W D) {K : ℕ} {P : ℕ→Prop}
    (inv : Invariant P) (available : ∀ c, Before A W K c ∧ ¬D c → Equation G P c) :
    ∀ c, Before A W K c → Equation G P c := by
  classical
  have level (k : ℕ) : ∀ c, W c=k → A c → k<K → Equation G P c := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro c eqn ac cheaper
      by_cases solved : D c
      · have link:=known c ac solved
        apply (OriginalFiniteGateReduction.forces_iff ..).mpr link P inv
        intro e lower
        have price : W e<k := lower.2.trans_eq eqn
        exact ih (W e) price e rfl lower.1 (price.trans cheaper)
      · exact available c ⟨⟨ac,eqn ▸ cheaper⟩,solved⟩
  exact fun c h=>level (W c) c rfl h.1 h.2

/-- The same remaining gate set works for all ordinary endpoints, even
if the original derivations used arbitrarily many intermediate gates. -/
theorem substitute {G A W D} (known : Derived G A W D) (K x y : ℕ) :
    Linked G (Before A W K) x y ↔ Linked G (fun c=>Before A W K c ∧ ¬D c) x y := by
  rw [←OriginalFiniteGateReduction.forces_iff,←OriginalFiniteGateReduction.forces_iff]
  exact ⟨fun all P inv available=>all P inv (recover known inv available),
    fun rest P inv all=>rest P inv (fun c h=>all c h.1)⟩

/-- A gate is essential if its two ordinary components have not already
been connected at a smaller rank. -/
def Essential (G : Endpoints) (A : ℕ→Prop) (W : ℕ→ℕ) (c : ℕ) : Prop :=
  ¬Linked G (Before A W (W c)) (G c).1 (G c).2

theorem essential_only (G A W) (K x y : ℕ) :
    Linked G (Before A W K) x y ↔ Linked G (fun c=>Before A W K c ∧ Essential G A W c) x y := by
  classical
  let D:=fun c=>Linked G (Before A W (W c)) (G c).1 (G c).2
  have known : Derived G A W D := fun _ _ h=>h
  exact substitute known K x y

abbrev Admitted (c : ℕ) : Prop := 0<c ∧ c%9=1

noncomputable def remainingGates (D : ℕ→Prop) (B : ℕ) : List ℕ := by
  classical
  exact (paperGates B).filter (fun c=>decide (¬D c))

private theorem mem_remainingGates {D B c} : c∈remainingGates D B ↔ Before Admitted V (V B) c ∧ ¬D c := by
  classical
  simp only [remainingGates,List.mem_filter,decide_eq_true_eq,OriginalFiniteGateReduction.mem_paperGates]
  unfold Earlier Before Admitted
  tauto

private theorem before_eq (B : ℕ) : Earlier V B=Before Admitted V (V B) := by
  funext c
  apply propext
  unfold Earlier Before Admitted
  tauto

private theorem derived_original {D : ℕ→Prop} (solved : ∀ c, Admitted c → D c →
    ∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith V P c → Q P c) : Derived original Admitted V D := by
  intro c pos done
  change Linked original (Before Admitted V (V c)) c (upper c)
  rw [←before_eq]
  exact (OriginalFiniteGateReduction.ranked_iff V c).mp (solved c pos done)

/-- An original callback proof that has been established on a whole
family suffices to delete that family from every later gate list. -/
theorem paper_finite {D : ℕ→Prop} (solved : ∀ c, Admitted c → D c →
    ∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith V P c → Q P c) (B : ℕ) :
    (∀ P, Invariant P → TriplingAgreementBelowWith V P B → Q P B) ↔
      ∃ l, Allowed (·∈remainingGates D B) l ∧ Chain original l B (upper B) ∧ l.Nodup ∧
        l.length ≤ (remainingGates D B).toFinset.card := by
  classical
  have known:=derived_original solved
  have same : (fun c=>Before Admitted V (V B) c ∧ ¬D c)=(·∈remainingGates D B) :=
    funext fun c=>propext mem_remainingGates.symm
  rw [OriginalFiniteGateReduction.ranked_iff,before_eq,substitute known, same,
    ←OriginalFiniteGateReduction.forces_iff,OriginalFiniteGateReduction.finite_iff]

/-- After proving a family, the remaining induction may drop it both
from its targets and from the hypotheses offered to every future target. -/
theorem reduced_step_iff {D : ℕ→Prop} (solved : ∀ c, D c →
    ∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith V P c → Q P c) (R : ℕ→Prop) :
    OneFamilyResidual.StepOn R ↔ ∀ P : ℕ→Prop, Invariant P → ∀ B : ℕ, 0<B → TriplingMersenneSupport.S B →
      R B ∧ ¬D B → (∀ c∈remainingGates D B, Q P c) → Q P B := by
  classical
  have known:=derived_original (fun c _ done=>solved c done)
  constructor
  · intro full P inv B pos sparse state reduced
    apply full P inv B pos sparse state.1
    have available : ∀ c, Before Admitted V (V B) c ∧ ¬D c → Equation original P c :=
      fun c h=>reduced c (mem_remainingGates.mpr h)
    intro c cp phase small
    exact recover known inv available c ⟨⟨cp,phase⟩,small⟩
  · intro rest P inv B pos sparse state below
    by_cases old : D B
    · exact solved B old P inv below
    · apply rest P inv B pos sparse ⟨state,old⟩
      intro c mem
      have h:=(mem_remainingGates.mp mem).1
      exact below c h.1.1 h.1.2 h.2

#print axioms substitute
#print axioms essential_only
#print axioms paper_finite
#print axioms reduced_step_iff
end CollatzConjecture.OriginalGateSubstitution
