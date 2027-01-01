import Collatz.Community.Ledger.TwoHelperRankReplay
import Collatz.Community.Ledger.TriplingRankWall
namespace CollatzConjecture.RepricingEquivalence
open TwoHelperRankReplay (Q)
open TriplingRankWall (Uniform)

/-- A nonmonotone change of rank can be compared through the pointwise maximum. -/
theorem off_budget {S P : ℕ→Prop} {W V : ℕ→ℕ}
    (same : ∀ n,¬S n→V n=W n)
    (prior : ∀ n,S n→TriplingAgreementBelowWith W P n→Q P n)
    (later : ∀ n,S n→TriplingAgreementBelowWith V P n→Q P n)
    {x : ℕ} (off : ¬S x) :
    TriplingAgreementBelowWith W P x ↔ TriplingAgreementBelowWith V P x := by
  let U (n : ℕ) := max (W n) (V n)
  have old : TriplingAgreementBelowWith W P x ↔ TriplingAgreementBelowWith U P x :=
    TwoHelperRankReplay.unchanged_iff (fun n=>le_max_left _ _) (fun n h=>by
      change max (W n) (V n)=W n
      rw [same n h,max_self]) prior off
  have newer : TriplingAgreementBelowWith V P x ↔ TriplingAgreementBelowWith U P x :=
    TwoHelperRankReplay.unchanged_iff (fun n=>le_max_right _ _) (fun n h=>by
      change max (W n) (V n)=V n
      rw [same n h,max_self]) later off
  exact old.trans newer.symm

theorem callback {S P : ℕ→Prop} {W V : ℕ→ℕ}
    (same : ∀ n,¬S n→V n=W n)
    (prior : ∀ n,S n→TriplingAgreementBelowWith W P n→Q P n)
    (later : ∀ n,S n→TriplingAgreementBelowWith V P n→Q P n) (x : ℕ) :
    (TriplingAgreementBelowWith W P x→Q P x) ↔ (TriplingAgreementBelowWith V P x→Q P x) := by
  by_cases marked : S x
  · exact iff_of_true (prior x marked) (later x marked)
  · have eq:=off_budget same prior later marked
    exact ⟨fun old fresh=>old (eq.mpr fresh),fun fresh old=>fresh (eq.mp old)⟩

theorem uniform {S : ℕ→Prop} {W V : ℕ→ℕ} (same : ∀ n,¬S n→V n=W n)
    (prior : ∀ n,S n→Uniform W n) (later : ∀ n,S n→Uniform V n) (x : ℕ) :
    Uniform W x ↔ Uniform V x := by
  constructor
  · intro old P inv
    exact (callback same (fun n h=>prior n h P inv) (fun n h=>later n h P inv) x).mp (old P inv)
  · intro fresh P inv
    exact (callback same (fun n h=>prior n h P inv) (fun n h=>later n h P inv) x).mpr (fresh P inv)

theorem upward_uniform {S : ℕ→Prop} {W V : ℕ→ℕ} (grows : ∀ n,W n≤V n)
    (same : ∀ n,¬S n→V n=W n) (prior : ∀ n,S n→Uniform W n) (x : ℕ) :
    Uniform W x ↔ Uniform V x := by
  apply uniform same prior _ x
  intro n mark P inv below
  exact prior n mark P inv (TwoHelperRankReplay.old_below grows same (fun y h=>prior y h P inv) n below)

#print axioms off_budget
#print axioms callback
#print axioms uniform
#print axioms upward_uniform
end CollatzConjecture.RepricingEquivalence
