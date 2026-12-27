import Collatz.Community.Ledger.TriplingLowClockFifthsTree
import Collatz.Community.Ledger.TriplingLowClockFifthClassification
import Collatz.Community.Ledger.TriplingLowClockNinthReduction

namespace CollatzConjecture.TriplingLowClockFifthsReduction
open TriplingLowClockFifthsTree (rank Free)
open private iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private parameters from Collatz.Community.Ledger.TriplingLowClockNinthReduction
open private finiteUpper_phase_cases from Collatz.Ledger.TriplingFiniteUpperComplement

/-- Eight clock-two profiles and twelve profiles at each of clocks three and four. -/
def Profile (g d D : ℕ) : Prop := TriplingLowClockFreeProfiles.Profile g d D ∧ (g=2 → d≤4)

def Remaining (P : ℕ→Prop) : Prop :=
  ∀ d D g u v : ℕ, Profile g d D → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u↔P v)

private theorem coordinates {d D g u v : ℕ} (free : Free (2^d*u)) (adm : (2^d*u)%9=1)
    (ou : Odd u) (ov : Odd v) (hg : 2≤g) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) : Profile g d D := by
  obtain ⟨before,c,e⟩ := TriplingLowClockFifthsTree.free_iff.mp free
  obtain ⟨earlier,b⟩ := TriplingLowClockEighthTree.free_iff.mp before
  obtain ⟨original,a⟩ := TriplingLowClockNinthRank.free_iff.mp earlier
  exact TriplingLowClockFifthClassification.of_free original a b c e ou ov hg adm phase shape

/-- Clock two is completely settled at every depth at least five. -/
theorem clock_two_deep {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {d D u v : ℕ} (hd : 5≤d) (ou : Odd u) (ov : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+4*v)
    (below : TriplingAgreementBelowWith rank P (2^d*u)) :
    P (2^d*u)↔P (9*(2^d*u)-1) := by
  have outside : ¬Free (2^d*u) := by
    intro free
    have small := (coordinates (g:=2) free adm ou ov (by decide) phase shape).2 rfl
    omega
  have fee : 152*(2^d*u)≤rank (2^d*u) := by simp [rank,TriplingLowClockListRank.rank,outside]
  exact TriplingLowClockRank.charged hp (Nat.mul_pos (pow_pos (by decide) _) ou.pos) fee
    (fun _ pos cost => TriplingLowClockFifthsTree.interval hp (TriplingLowClockListRank.prices _) below pos cost)

/-- On both depth-five progressions one signed target suffices. The induction
hypothesis is at the actual parent 32u; the target is the native seventh
grade on its upper arm. -/
theorem common_native {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {u : ℕ}
    (row : u%72=29 ∨ u%72=47) (below : TriplingAgreementBelowWith rank P (32*u)) :
    P u↔P (3^7*u-1) := by
  have pu : 0<u := by omega
  have outside : ¬Free (32*u) := by
    intro free
    obtain ⟨_,off7,off8⟩ := TriplingLowClockFifthsTree.free_iff.mp free
    omega
  have fee : 152*(32*u)≤rank (32*u) := by simp [rank,TriplingLowClockListRank.rank,outside]
  have paid := TriplingLowClockRank.charged hp (Nat.mul_pos (by decide : 0<32) pu) fee
    (fun _ pos cost => TriplingLowClockFifthsTree.interval hp (TriplingLowClockListRank.prices _) below pos cost)
  have left : P (32*u)↔P u := iter_label hp (shortcutFork_halvings 5 u)
  have right := iter_label hp (adaptive_odd_shift 5 (9*u) (by omega))
  have target : P (9*(32*u)-1)↔P (3^7*u-1) := by
    simpa only [show (2:ℕ)^5=32 by decide,show (3:ℕ)^5=243 by decide,
      show (3:ℕ)^7=2187 by decide,← Nat.mul_assoc] using right
  exact left.symm.trans (paid.trans target)

theorem collatz (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingLowClockFifthsTree.collatz _ n pos
  intro b pb adm free below
  have before := (TriplingLowClockFifthsTree.free_iff.mp free).1
  have original := (TriplingLowClockEighthTree.free_iff.mp before).1
  obtain ⟨d,u,g,v,pr⟩ := parameters pb original
  have hp (x : ℕ) : ReachesOne x↔ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at adm free below
  have which := coordinates free adm pr.odd_u pr.odd_v pr.halving_ge (finiteUpper_phase_cases d u) pr.upper
  exact low d _ g u v which free adm pr.odd_u pr.odd_v pr.upper below

#print axioms clock_two_deep
#print axioms common_native
#print axioms collatz
end CollatzConjecture.TriplingLowClockFifthsReduction
