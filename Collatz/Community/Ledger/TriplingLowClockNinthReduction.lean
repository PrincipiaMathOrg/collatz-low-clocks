import Collatz.Community.Ledger.TriplingLowClockNinthTree
import Collatz.Community.Ledger.TriplingLowClockNinthClassification
import Collatz.Ledger.TriplingFiniteUpperComplement

/-! The physical cofactor formulation of the 28-class reduction. Sven's free
parent classification supplies 36 possible triples. Removing (2,6,9) leaves
eleven triples at clock two and twelve at each of clocks three and four. -/
namespace CollatzConjecture.TriplingLowClockNinthReduction

open TriplingLowClockNinthRank (rank Free)
open private finiteUpper_phase_cases finiteUpper_phase_mod from Collatz.Ledger.TriplingFiniteUpperComplement

def Profile (g d D : ℕ) : Prop :=
  TriplingLowClockFreeProfiles.Profile g d D ∧ ¬(g=2 ∧ d=6 ∧ D=9)

/-- The required comparison holds at the two odd cofactors, under induction
at their original admitted parent and its actual 28-class rank. -/
def Remaining (P : ℕ→Prop) : Prop :=
  ∀ d D g u v : ℕ, Profile g d D → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u↔P v)

private theorem parameters {b : ℕ} (pb : 0<b) (free : Free b) :
    ∃ d u g v, TriplingFiniteUpperParameters b d u g v := by
  obtain ⟨d,u,eqb,ou⟩ := adaptive_exists_odd_part b pb
  have hd : d≤6 := by
    by_contra! high
    have off := (TriplingLowClockNinthRank.free_iff.mp free).1 (128,0) (by decide)
    have hmul : 128∣b := eqb ▸ ((Nat.pow_dvd_pow 2 (show 7≤d by omega)).trans (dvd_mul_right _ _))
    exact off (Nat.mod_eq_zero_of_dvd hmul)
  let D := triplingFiniteUpperPhase d u
  have phase : D=d+2 ∨ D=d+3 := finiteUpper_phase_cases d u
  have sz : 9≤3^D*u :=
    (Nat.pow_le_pow_right (by decide : 0<3) (show 2≤D by omega)).trans
      ((Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ ou.pos))
  obtain ⟨g,v,eqv,ov⟩ := adaptive_exists_odd_part (3^D*u-1) (by omega)
  have m4 : 3^D*u%4=1 := finiteUpper_phase_mod ou
  have div : (2:ℕ)^2∣3^D*u-1 := by omega
  have hg : 2≤g := by
    by_contra! short
    exact (adaptive_not_dvd_of_short short ov) (eqv ▸ div)
  exact ⟨d,u,g,v,by exact ⟨by omega,eqb,ou,hg,ov,by change 3^D*u=1+2^g*v; omega⟩⟩

theorem agreement {P : ℕ→Prop} (hp : ∀ x,P x↔P (shortcutStep x)) (low : Remaining P)
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b↔P (9*b-1) := by
  refine TriplingLowClockNinthTree.agreement hp ?_ pos adm
  intro B pb ab fb below
  obtain ⟨d,u,g,v,pr⟩ := parameters pb fb
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at ab fb below
  obtain ⟨old,off⟩ := TriplingLowClockNinthRank.free_iff.mp fb
  have coords := TriplingLowClockNinthClassification.of_free old off pr.odd_u pr.odd_v
    pr.halving_ge ab (finiteUpper_phase_cases d u) pr.upper
  exact low _ _ _ _ _ coords fb ab pr.odd_u pr.odd_v pr.upper below

/-- All positive inputs reach one if the 35 remaining physical cofactor
comparisons hold under original-parent strict induction at this same rank. -/
theorem collatz (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x↔ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact collatz_of_shallow_weighted_tripling (fun b pb ab _ _ => agreement hp low pb ab) n pos

#print axioms agreement
#print axioms collatz
end CollatzConjecture.TriplingLowClockNinthReduction
