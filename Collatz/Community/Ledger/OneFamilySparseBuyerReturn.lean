import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OriginalSparseFirstFailure

namespace CollatzConjecture.OneFamilySparseBuyerReturn
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

def Defect (P : ℕ → Prop) (b : ℕ) : Prop := 0<b ∧ S b ∧ ¬ Q P b

theorem bounded {P : ℕ → Prop} (U K : ℕ)
    (gaps : ∀ A, ∃ L, A<L ∧ ∀ c, L≤c → c≤L+K → ¬ S c)
    (move : ∀ b, Defect P b → U<b → ∃ c, Defect P c ∧ b<c ∧ c≤b+K) :
    ∀ b, Defect P b → b≤U := by
  intro b bad
  by_contra badle
  have far : U<b := Nat.lt_of_not_ge badle
  obtain ⟨L,above,clear⟩ := gaps b
  have stop : ∀ d c, L-c=d → U<c → c<L → Defect P c → False := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro c distance high inside failure
      obtain ⟨e,de,inc,short⟩ := move c failure high
      by_cases hit : L≤e
      · exact clear e hit (by omega) de.2.1
      · exact ih (L-e) (by omega) e rfl (by omega) (by omega) de
  exact stop _ b rfl far above bad

theorem periodic_gaps (a d K : ℕ) (pos : 0<d)
    (off : ∀ j r, r≤K → ¬ S (a+d*j+r)) :
    ∀ A, ∃ L, A<L ∧ ∀ c, L≤c → c≤L+K → ¬ S c := by
  intro A
  let L := a+d*(A+1)
  have large : A<L := by
    have h : 1≤d := pos
    have bound := Nat.mul_le_mul_right (A+1) h
    simp only [Nat.one_mul] at bound
    dsimp [L]
    omega
  refine ⟨L,large,?_⟩
  intro c lo hi
  have ok := off (A+1) (c-L) (by omega)
  have eqn : a+d*(A+1)+(c-L)=c := by change L+(c-L)=c; omega
  rwa [eqn] at ok

theorem original (U K : ℕ)
    (gaps : ∀ A, ∃ L, A<L ∧ ∀ c, L≤c → c≤L+K → ¬ S c)
    (move : ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
       ∀ b, Defect P b → U<b → ∃ c, Defect P c ∧ b<c ∧ c≤b+K)
    (small : ∀ b, 0<b → S b → Residual4 b → b≤U → OriginalSparseFirstFailure.Callback b) :
    StepOn Residual4 ∧ ∀ n, 0<n → ReachesOne n := by
  have step : StepOn Residual4 := by
    intro P inv b bp sb res below
    by_contra fail
    have limit := bounded U K gaps (move P inv) b ⟨bp,sb,fail⟩
    exact fail ((small b bp sb res limit) P inv below)
  exact ⟨step, TriplingFullHorizonResidual.r4_iff_collatz.mpr step⟩

#print axioms bounded
#print axioms periodic_gaps
#print axioms original
end CollatzConjecture.OneFamilySparseBuyerReturn
