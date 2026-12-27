import Collatz.Community.Ledger.HeightOneJacobiChargeSeries
import Collatz.Community.Ledger.HeightOneSparseBuyerReadout
import Mathlib.NumberTheory.SumFourSquares

namespace CollatzConjecture.HeightOneSparseJacobiOriginal
open HeightOneJacobiChargeSeries (atCharge observed)
open OneFamilySparseChargePacket (b0 bs)
open OneFamilySparseTranslatedPorts (base period)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)
open OneFamilyChainEndToEnd (V)

/-- A literal integral charge of the even-coordinate-sum sublattice of E8. -/
def OnShell (w : Fin 8 → ℤ) (r : ℕ) : Prop :=
  Even (∑ i, w i) ∧ ∑ i, (w i)^2 = 2*(r:ℤ)

theorem lattice_charge (r : ℕ) : ∃ w : Fin 8 → ℤ, OnShell w r := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares r
  refine ⟨![(a:ℤ),a,b,b,c,c,d,d], ?_⟩
  simp [OnShell, Fin.sum_univ_succ]
  constructor
  · exact ⟨(a:ℤ)+b+c+d,by ring⟩
  · have squares : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2 = r := by exact_mod_cast h
    linarith

/-- Read the actual fixed-charge power-series coefficient at the physical buyer degree. -/
def Accepts (b r D : ℕ) : Prop :=
  observed (PowerSeries.coeff b (atCharge r)) D

theorem actual_membership (b r a e : ℕ) : Accepts b r (2^a*3^e) ↔
    ∃ j, b = r + 2^a*3^e*j :=
  (HeightOneJacobiChargeSeries.observed_iff _ _ _).trans
    (HeightOneBuyerCoefficient.selected_iff _ _ _ _)

def Hits (b : ℕ) : Prop :=
  (∃ c ∈ OneFamilySparseChargeRoster.entries, Accepts b (b0 c) (bs c)) ∨
  (∃ r ∈ OneFamilySparseTranslatedPorts.rows, Accepts b (base r) (period r))

theorem hits_iff (b : ℕ) : Hits b ↔ HeightOneSparseBuyerReadout.SelectedFamily b := by
  unfold Hits Accepts HeightOneSparseBuyerReadout.SelectedFamily
  simp only [HeightOneJacobiChargeSeries.observed_iff]

theorem original_payment {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (hit : Hits b) (below : TriplingAgreementBelowWith V P b) :
    (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) :=
  HeightOneSparseBuyerReadout.pay_selected inv ((hits_iff _).mp hit) below

theorem original_remaining : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬Hits b) := by
  simp only [hits_iff, HeightOneSparseBuyerReadout.remaining_iff.symm]

end CollatzConjecture.HeightOneSparseJacobiOriginal

#print axioms CollatzConjecture.HeightOneSparseJacobiOriginal.lattice_charge
#print axioms CollatzConjecture.HeightOneSparseJacobiOriginal.original_remaining
