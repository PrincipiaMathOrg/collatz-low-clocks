import Collatz.Community.Ledger.OneFamilySparseCharacterTariff
import Collatz.Community.Ledger.OneFamilySparseCharacterPath
namespace CollatzConjecture.OneFamilySparseCharacterTower

open Function
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)
open TriplingOneFamilySparseRequests (Q)

private theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1,n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (labels inv h (shortcutStep n))

theorem paid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {k t u s : ℕ} (hk : 67≤k) (phase : Phase k t u s)
    (below : TriplingAgreementBelowWith V P (buyer t)) :
    Q P (donor s) ∧ Q P (buyer t) := by
  obtain ⟨cost,ad⟩ := tariff hk phase
  have lo : buyer t≤V (buyer t) := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have cash : V (donor s)<V (buyer t) := by
    apply Nat.lt_of_lt_of_le _ lo
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have dp : 0<donor s := by unfold donor;omega
  have gate := below _ dp ad cash
  obtain ⟨d0,d1⟩ := raw phase
  obtain ⟨c0,c1⟩ := receiver t
  have h0 := labels inv (50+k) (donor s)
  have h1 := labels inv (50+k) (9*donor s-1)
  have g0 := labels inv 8 (degree t)
  have g1 := labels inv 11 (9*degree t-1)
  rw [d0] at h0
  rw [d1] at h1
  rw [c0] at g0
  rw [c1] at g1
  exact ⟨gate,(h0.trans g0).symm.trans (gate.trans ((h1.trans g1).trans (labels inv 3 _).symm))⟩

theorem residual_iff : StepOn Residual4 ↔
    StepOn (fun b => Residual4 b ∧ ∀ t, b=buyer t → ¬Admitted t) := by
  constructor
  · intro all P inv c pos guard req below
    exact all P inv c pos guard req.1 below
  · intro outside P inv c pos guard req below
    by_cases found : ∃ t, c=buyer t ∧ Admitted t
    · obtain ⟨t,rfl,k,u,s,hk,hp⟩ := found
      exact (paid inv hk hp below).2
    · exact outside P inv c pos guard ⟨req,fun t eq ht => found ⟨t,eq,ht⟩⟩ below

end CollatzConjecture.OneFamilySparseCharacterTower
