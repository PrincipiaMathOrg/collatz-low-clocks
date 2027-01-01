import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparseBallotPorts
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseDeadCylinder HeightOneSparseJacobiOriginal

def both (b H : ℕ) : Bool :=
  drops (b/196609+1) H b && drops (b/196609+1) H (9*b-1)

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (b H : ℕ)
    (ok : both b H = true) (below : TriplingAgreementBelowWith V P b) : Q P b := by
  have bv : b ≤ V b := by unfold V rank; split <;> omega
  have finish (x : ℕ) (dd : drops (b/196609+1) H x = true) : P x ↔ P 1 := by
    obtain ⟨y,pos,small,lab⟩ := drops_sound inv _ _ _ dd
    have cost : 196609*y ≤ b := by omega
    exact lab.trans (interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (cost.trans bv))
  simp only [both,Bool.and_eq_true] at ok
  obtain ⟨lo,hi⟩ := ok
  exact (finish b lo).trans (finish _ hi).symm

/-- The original step reduces to the physically unfunded two-port cases. -/
theorem original_iff (H : ℕ) : OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ both b H = false) := by
  constructor
  · intro all P inv b pB sp hr below
    exact all P inv b pB sp hr.1 below
  · intro rest P inv b pB sp hr below
    cases h : both b H with
    | false => exact rest P inv b pB sp ⟨hr,h⟩ below
    | true => exact paid inv b H h below

def affine (a d H x z : ℕ) : Bool :=
  contracts (a/196609+1) (d/196609) H x z

private theorem arm {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (a d H x z u : ℕ) (ok : affine a d H x z = true)
    (below : TriplingAgreementBelowWith V P (a+d*u)) : P (x+z*u) ↔ P 1 := by
  have dd := contracts_sound _ _ _ _ _ ok u
  obtain ⟨y,pos,small,lab⟩ := drops_sound inv _ _ _ dd
  have cmp : y ≤ a/196609 + d/196609*u := by omega
  have pa : 196609*(a/196609) ≤ a := by omega
  have pd : 196609*(d/196609) ≤ d := by omega
  have cost := Nat.mul_le_mul_left 196609 cmp
  rw [Nat.mul_add, ← Nat.mul_assoc] at cost
  have afford := cost.trans (Nat.add_le_add pa (Nat.mul_le_mul_right u pd))
  have bv : a+d*u ≤ V (a+d*u) := by unfold V rank; split <;> omega
  exact lab.trans (interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (afford.trans bv))

/-- The physical Jacobi coefficient at degree b selects a full original-price
progression certified by the two executable forward-path checks. -/
theorem selected {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (a h j H : ℕ) (ha : 0 < a) {b : ℕ} (hit : Accepts b a (2^h*3^j))
    (lo : affine a (2^h*3^j) H a (2^h*3^j) = true)
    (hi : affine a (2^h*3^j) H (9*a-1) (9*(2^h*3^j)) = true)
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨u,eqn⟩ := (actual_membership _ _ h j).mp hit
  rw [eqn] at below ⊢
  have h₁ := arm inv a _ H _ _ u lo below
  have h₂ := arm inv a _ H _ _ u hi below
  change P _ ↔ P (9*(a+(2^h*3^j)*u)-1)
  have eq : 9*(a+(2^h*3^j)*u)-1 = 9*a-1+(9*(2^h*3^j))*u := by
    simp only [Nat.mul_add, Nat.mul_assoc]
    omega
  rw [eq]
  exact h₁.trans h₂.symm

#print axioms paid
#print axioms original_iff
#print axioms selected
end CollatzConjecture.OneFamilySparseBallotPorts
