import Collatz.Community.Ledger.TriplingLowClockEighthTree
import Collatz.Community.Ledger.TriplingLowClockEighthClassification
import Collatz.Community.Ledger.TriplingLowClockNinthReduction

namespace CollatzConjecture.TriplingLowClockEighthReduction
open TriplingLowClockEighthTree (rank Free)
open private parameters from Collatz.Community.Ledger.TriplingLowClockNinthReduction
open private finiteUpper_phase_cases from Collatz.Ledger.TriplingFiniteUpperComplement

open private replacement from Collatz.Community.Ledger.TriplingLowClockEighthTree
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open TriplingAffineRoute (Form value)

private def commonWord : List ℕ := match replacement with
  | .word w => w
  | _ => []

private def twoGates (x : Form) : Bool := decide
  (x=(437707,4718592) ∨ x=(246214,2654208))

/-- The single word underlying all four repairs. Each of its two comparison
premises refers to the same original cofactor k. -/
theorem common_descent {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (k : ℕ)
    (first : P (437707+4718592*k)↔P (9*(437707+4718592*k)-1))
    (second : P (246214+2654208*k)↔P (9*(246214+2654208*k)-1)) :
    P (15387+165888*k)↔P (203+2187*k) := by
  have exactWord : follow twoGates (15387,165888) commonWord=some (203,2187) := by decide +kernel
  apply walk_label (k:=k) hp (afford:=twoGates) _ commonWord (15387,165888) (203,2187) exactWord
  intro g _ _ h
  obtain rfl|rfl := of_decide_eq_true h
  · exact first
  · exact second

theorem common_at_price {P : ℕ→Prop} {V : ℕ→ℕ} {B : ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (k : ℕ) (below : TriplingAgreementBelowWith V P B)
    (first : V (437707+4718592*k)<V B) (second : V (246214+2654208*k)<V B) :
    P (15387+165888*k)↔P (203+2187*k) :=
  common_descent hp k (below _ (by omega) (by omega) first) (below _ (by omega) (by omega) second)

/-- Ten clock-two profiles and twelve profiles in each of clocks three and four. -/
def Profile (g d D : ℕ) : Prop := TriplingLowClockFreeProfiles.Profile g d D ∧ (g=2 → d≤5)

def Remaining (P : ℕ→Prop) : Prop :=
  ∀ d D g u v : ℕ, Profile g d D → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u↔P v)

/-- Both phases at depth six and clock two are discharged outright at the
29-class rank, with the hypothesis of strict descent at the original parent. -/
theorem depth_six {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {D u v : ℕ}
    (ou : Odd u) (ov : Odd v) (adm : (64*u)%9=1) (phase : D=8 ∨ D=9)
    (shape : 3^D*u=1+4*v) (below : TriplingAgreementBelowWith rank P (64*u)) :
    P (64*u)↔P (9*(64*u)-1) := by
  have outside : ¬Free (64*u) := by
    intro free
    obtain ⟨prior,b⟩ := TriplingLowClockEighthTree.free_iff.mp free
    obtain ⟨original,a⟩ := TriplingLowClockNinthRank.free_iff.mp prior
    have impossible := (TriplingLowClockEighthClassification.of_free
      (d:=6) (g:=2) original a b ou ov (by decide) adm phase shape).2 rfl
    omega
  have positive : 0<64*u := Nat.mul_pos (by decide) ou.pos
  have fee : 152*(64*u)≤rank (64*u) := by simp [rank,TriplingLowClockListRank.rank,outside]
  exact TriplingLowClockRank.charged hp positive fee (fun _ p c =>
    TriplingLowClockEighthTree.interval hp (TriplingLowClockListRank.prices _) below p c)

theorem collatz (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingLowClockEighthTree.collatz _ n pos
  intro b pb adm free below
  have original := (TriplingLowClockEighthTree.free_iff.mp free).1
  obtain ⟨d,u,g,v,pr⟩ := parameters pb original
  have hp (x : ℕ) : ReachesOne x↔ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at adm free below
  obtain ⟨before,offEighth⟩ := TriplingLowClockEighthTree.free_iff.mp free
  obtain ⟨old,offNinth⟩ := TriplingLowClockNinthRank.free_iff.mp before
  have coordinates := TriplingLowClockEighthClassification.of_free old offNinth offEighth
    pr.odd_u pr.odd_v pr.halving_ge adm (finiteUpper_phase_cases d u) pr.upper
  exact low d _ g u v coordinates free adm pr.odd_u pr.odd_v pr.upper below

#print axioms common_descent
#print axioms common_at_price
#print axioms depth_six
#print axioms collatz
end CollatzConjecture.TriplingLowClockEighthReduction
