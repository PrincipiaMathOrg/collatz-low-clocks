import Collatz.Community.Ledger.OneFamilySparse14310FrontPorts
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries
import Collatz.Community.Ledger.OneFamilyResidual
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilySparse14310FrontCharge
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open HeightOneJacobiChargeSeries (atCharge observed)
open OneFamilySparse14310Earlier (buyer)
open OneFamilySparse14310FrontPorts (Ticket Valid ports)

def period (t : Ticket) := 12824703626379264*t.stride

def reading (t : Ticket) (B : ℕ) : Prop :=
  ∃ a e : ℕ, period t=2^a*3^e ∧ observed (PowerSeries.coeff B (atCharge (buyer t.r))) (2^a*3^e)

theorem reading_iff (t : Ticket) (B : ℕ) :
    reading t B ↔ (∃ a e : ℕ, period t=2^a*3^e) ∧ ∃ j,B=buyer (t.r+t.stride*j) := by
  have reindex (j : ℕ) : buyer t.r+period t*j=buyer (t.r+t.stride*j) := by unfold period buyer;ring
  constructor
  · rintro ⟨a,e,eq,raw⟩
    obtain ⟨j,h⟩ := (HeightOneBuyerCoefficient.selected_iff B (buyer t.r) a e).mp
      ((HeightOneJacobiChargeSeries.observed_iff _ _ _).mp raw)
    refine ⟨⟨a,e,eq⟩,j,?_⟩
    rw [←eq] at h
    exact h.trans (reindex j)
  · rintro ⟨⟨a,e,eq⟩,j,h⟩
    refine ⟨a,e,eq,(HeightOneJacobiChargeSeries.observed_iff _ _ _).mpr
      ((HeightOneBuyerCoefficient.selected_iff B (buyer t.r) a e).mpr ⟨j,?_⟩)⟩
    rw [←eq]
    exact h.trans (reindex j).symm

def periods : List (ℕ × ℕ) := [(44,19), (44,20), (44,22), (44,24), (44,25), (53,6)]

private theorem smooth_portfolio :
    ports.all (fun t => periods.any (fun p => decide (period t=2^p.1 * 3^p.2))) = true := by decide +kernel

theorem actual_iff (t : Ticket) (mem : t∈ports) (B : ℕ) :
    reading t B ↔ ∃ j,B=buyer (t.r+t.stride*j) := by
  obtain ⟨p,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp smooth_portfolio t mem)
  rw [reading_iff]
  exact ⟨And.right,fun h => ⟨⟨p.1,p.2,of_decide_eq_true ok⟩,h⟩⟩

theorem original {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {B : ℕ}
    (t : Ticket) (valid : Valid t) (hit : reading t B)
    (below : TriplingAgreementBelowWith V P B) : Q P B := by
  obtain ⟨j,rfl⟩ := ((reading_iff t B).mp hit).2
  exact OneFamilySparse14310FrontPorts.original_of_valid t valid j inv below

def accepted (B : ℕ) : Prop := ∃ t∈ports,reading t B

theorem residual : OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun B => TriplingFullHorizonResidual.Residual4 B ∧ ¬accepted B) := by
  constructor
  · intro done P inv B pos live res below
    exact done P inv B pos live res.1 below
  · intro openPort P inv B pos live res below
    by_cases h : accepted B
    · obtain ⟨t,mem,hit⟩ := h
      exact original inv t (of_decide_eq_true (List.all_eq_true.mp OneFamilySparse14310FrontPorts.validated t mem)) hit below
    · exact openPort P inv B pos live ⟨res,h⟩ below

#print axioms reading_iff
#print axioms actual_iff
#print axioms original
#print axioms residual
end CollatzConjecture.OneFamilySparse14310FrontCharge
