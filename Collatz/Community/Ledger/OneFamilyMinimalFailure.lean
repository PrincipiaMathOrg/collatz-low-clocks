import Collatz.Community.Ledger.OneFamilyChainEndToEnd

/-! # The minimal failure at the one-family rank is unique; Below-conditioned cell equivalence

`TriplingAgreementBelowWith` is defined in `Collatz/Ledger/TriplingRevisedRank.lean`:
`∀ c, 0 < c → c % 9 = 1 → W c < W b → (P c ↔ P (9*c - 1))`.

The one-family rank `V = OneFamilyChainEndToEnd.V` (`c` on S, `9·196609·c` off S) is injective on
the admitted parents `c ≡ 1 (mod 9)`. Hence for ANY label `P` at most one admitted `B` satisfies
both `Below(V,P,B)` and `¬ Q P B` (`unique_failure`). Consequences:

* `stepOn_or`: for disjoint cells `C₁ C₂` of admitted parents, Step holds on one of them.
* `complement_of_cellEquiv` (no Root): if `StepOn C P` implies `Q P` at every admitted parent, then
  Step holds on `S \ C` for this `P`.
* `cellEquiv_of_complement` (Root): conversely.
* `cellEquiv_iff_complement`: given Root, the P-wise statement "the cell C under strict Below is
  equivalent to the conjecture" is exactly Step on the complement `S \ C`.

So a Below-conditioned cell equivalence is never a reduction of StepOnS: with two disjoint cells
each so equivalent, StepOnS follows outright (`stepOnS_of_two_cellEquiv`). -/

namespace CollatzConjecture.OneFamilyMinimalFailure

open OneFamilyChainEndToEnd TriplingOneFamilySparseRequests

/-- The one-family rank is injective on admitted parents. -/
theorem V_inj {a b : ℕ} (ha : a % 9 = 1) (hb : b % 9 = 1) (h : V a = V b) : a = b := by
  simp only [V, rank] at h
  split_ifs at h <;> omega

/-- **Uniqueness of the minimal failure**, for any label `P` (no invariance needed). -/
theorem unique_failure {P : ℕ → Prop} {B₁ B₂ : ℕ} (h₁ : B₁ % 9 = 1) (h₂ : B₂ % 9 = 1)
    (p₁ : 0 < B₁) (p₂ : 0 < B₂)
    (b₁ : TriplingAgreementBelowWith V P B₁) (b₂ : TriplingAgreementBelowWith V P B₂)
    (f₁ : ¬ Q P B₁) (f₂ : ¬ Q P B₂) : B₁ = B₂ := by
  rcases lt_trichotomy (V B₁) (V B₂) with lt | eq | gt
  · exact absurd (b₂ B₁ p₁ h₁ lt) f₁
  · exact V_inj h₁ h₂ eq
  · exact absurd (b₁ B₂ p₂ h₂ gt) f₂

/-- Step at the one-family rank on a cell `C`, for one label. -/
def StepOn (C : ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ B, 0 < B → C B → TriplingAgreementBelowWith V P B → Q P B

/-- Two disjoint cells of admitted parents: Step holds on at least one of them. -/
theorem stepOn_or {C₁ C₂ : ℕ → Prop} (s₁ : ∀ b, C₁ b → b % 9 = 1)
    (s₂ : ∀ b, C₂ b → b % 9 = 1) (disj : ∀ b, C₁ b → C₂ b → False) (P : ℕ → Prop) :
    StepOn C₁ P ∨ StepOn C₂ P := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.mp h
  simp only [StepOn, not_forall] at h1 h2
  obtain ⟨B₁, p₁, c₁, b₁, f₁⟩ := h1
  obtain ⟨B₂, p₂, c₂, b₂, f₂⟩ := h2
  have e := unique_failure (s₁ _ c₁) (s₂ _ c₂) p₁ p₂ b₁ b₂ f₁ f₂
  subst e
  exact disj _ c₁ c₂

/-- The complement of a cell inside S. -/
def Rest (C : ℕ → Prop) : ℕ → Prop := fun b => TriplingMersenneSupport.S b ∧ ¬ C b

/-- A P-wise cell equivalence already proves Step on the rest of S (no Root used). -/
theorem complement_of_cellEquiv {C : ℕ → Prop} (hC : ∀ b, C b → b % 9 = 1) (P : ℕ → Prop)
    (equiv : StepOn C P → ∀ b, 0 < b → b % 9 = 1 → Q P b) : StepOn (Rest C) P := by
  intro B pB hB below
  by_contra f
  apply f
  apply equiv _ B pB (S_mod_nine hB.1)
  intro B' pB' cB' below'
  by_contra f'
  have e := unique_failure (hC _ cB') (S_mod_nine hB.1) pB' pB below' below f' f
  subst e
  exact hB.2 cB'

/-- Conversely, with Root, Step on the rest of S makes the cell equivalent. -/
theorem cellEquiv_of_complement (root : Root) {C : ℕ → Prop} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (rest : StepOn (Rest C) P) :
    StepOn C P → ∀ b, 0 < b → b % 9 = 1 → Q P b := by
  intro sc b pb hb
  exact OneFamilyPaperSourceAdapter.agreement_of_paper_root root hp
    (fun B pB hB below => by
      by_cases hc : C B
      · exact sc B pB hc below
      · exact rest B pB ⟨hB, hc⟩ below) pb hb

/-- **Below-conditioned cell equivalence is exactly Step on the complement.** -/
theorem cellEquiv_iff_complement (root : Root) {C : ℕ → Prop} (hC : ∀ b, C b → b % 9 = 1) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        StepOn C P → ∀ b, 0 < b → b % 9 = 1 → Q P b) ↔
      (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → StepOn (Rest C) P) :=
  ⟨fun h P hp => complement_of_cellEquiv hC P (h P hp),
   fun h P hp => cellEquiv_of_complement root hp (h P hp)⟩

/-- Two disjoint cells, each P-wise equivalent to agreement everywhere: then StepOnS holds outright
(no Root used). Hence asking each of two disjoint uncovered cells to be Below-equivalent to the
conjecture asks for the whole open link. -/
theorem stepOnS_of_two_cellEquiv {C₁ C₂ : ℕ → Prop} (s₁ : ∀ b, C₁ b → b % 9 = 1)
    (s₂ : ∀ b, C₂ b → b % 9 = 1) (disj : ∀ b, C₁ b → C₂ b → False)
    (e₁ : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        StepOn C₁ P → ∀ b, 0 < b → b % 9 = 1 → Q P b)
    (e₂ : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        StepOn C₂ P → ∀ b, 0 < b → b % 9 = 1 → Q P b) : StepOnS := by
  intro P hp B pB hB _
  rcases stepOn_or s₁ s₂ disj P with h | h
  · exact e₁ P hp h B pB (S_mod_nine hB)
  · exact e₂ P hp h B pB (S_mod_nine hB)

#print axioms V_inj
#print axioms unique_failure
#print axioms stepOn_or
#print axioms complement_of_cellEquiv
#print axioms cellEquiv_of_complement
#print axioms cellEquiv_iff_complement
#print axioms stepOnS_of_two_cellEquiv

end CollatzConjecture.OneFamilyMinimalFailure
