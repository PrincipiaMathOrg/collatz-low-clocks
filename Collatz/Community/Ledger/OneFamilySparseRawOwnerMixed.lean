import Collatz.Community.Ledger.HeightOneE4DyadicPort
import Collatz.Community.Ledger.HeightOneE4PortfolioCount
import Collatz.Community.Ledger.OneFamilySparseRawOwnerCensus

namespace CollatzConjecture.OneFamilySparseRawOwnerMixed
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseRawOwnerCensus

inductive Entry where
  | first | second | third | fourth | fifth
  deriving DecidableEq
structure Data where
  buyer : ℕ
  stride : ℕ
  shift : ℕ
  dyadic : ℕ
  ternary : ℕ

def data : Entry → Data
  | .first => ⟨1706698,7077888,5371190,18,3⟩
  | .second => ⟨16803658,21233664,4430006,18,4⟩
  | .third => ⟨3938554,3981312,42758,14,5⟩
  | .fourth => ⟨1726714,3981312,2254598,14,5⟩
  | .fifth => ⟨3496186,3981312,485126,14,5⟩

def portfolio : List Entry := [.first,.second,.third,.fourth,.fifth]
def degree (v : ℕ) (x : Entry) := 10+144*v+(data x).shift
noncomputable def dyadicCharge (v : ℕ) (x : Entry) :=
  HeightOneE4DyadicPort.charge (degree v x) (data x).dyadic
noncomputable def binarySupport (v : ℕ) :=
  portfolio.filter fun x => decide (padicValRat 2 (dyadicCharge v x) ≤ 0)
noncomputable def joint (v : ℕ) :=
  HeightOneE4PortfolioCount.product (degree v) (fun x => (data x).ternary) (binarySupport v)

private theorem paid (x : Entry) (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P ((data x).buyer+(data x).stride*j)) :
    Q P ((data x).buyer+(data x).stride*j) := by
  cases x with
  | first => exact buyer1706698 inv j below
  | second => exact buyer16803658 inv j below
  | third => exact buyer3938554 inv j below
  | fourth => exact buyer1726714 inv j below
  | fifth => exact buyer3496186 inv j below

private theorem physical (x : Entry) (v : ℕ)
    (dy : 2^(data x).dyadic ∣ degree v x) (tr : 3^(data x).ternary ∣ degree v x) :
    ∃ j, 10+144*v = (data x).buyer+(data x).stride*j := by
  have cop : Nat.Coprime (2^(data x).dyadic) (3^(data x).ternary) := by cases x <;> decide
  have stride : 2^(data x).dyadic*3^(data x).ternary=(data x).stride := by cases x <;> decide
  have base : (data x).buyer+(data x).shift=(data x).stride := by cases x <;> decide
  obtain ⟨j,hj⟩ := cop.mul_dvd_of_dvd_of_dvd dy tr
  rw [stride] at hj
  change 10+144*v+(data x).shift=(data x).stride*j at hj
  cases j with
  | zero => simp at hj
  | succ j =>
    refine ⟨j,?_⟩
    rw [Nat.mul_succ] at hj
    omega

/-- One mixed E4 reading locates an original path at the same Sparse buyer. -/
theorem original (v : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (10+144*v)) (hit : 0 < padicValRat 3 (joint v)) :
    Q P (10+144*v) := by
  have pos (x : Entry) : 0 < degree v x := by dsimp [degree];omega
  apply HeightOneE4PortfolioCount.funded (degree v) (fun x => (data x).ternary)
    (binarySupport v) (fun x _ => pos x) _ hit
  intro x mem tr
  have cls := (List.mem_filter.mp mem).2
  have gate : padicValRat 2 (dyadicCharge v x) ≤ 0 := of_decide_eq_true cls
  have rail := (HeightOneE4DyadicPort.charge_selects _ _ (pos x)).mp gate
  obtain ⟨j,id⟩ := physical x v rail tr
  rw [id] at below ⊢
  exact paid x j inv below

#print axioms original
end CollatzConjecture.OneFamilySparseRawOwnerMixed
