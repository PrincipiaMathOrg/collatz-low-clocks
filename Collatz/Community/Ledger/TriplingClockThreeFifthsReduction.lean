import Collatz.Community.Ledger.TriplingClockThreeFifthsTree
import Collatz.Community.Ledger.TriplingClockThreeFifthsClassification
import Collatz.Ledger.TriplingFiniteUpperComplement

namespace CollatzConjecture.TriplingClockThreeFifthsReduction
open TriplingClockThreeFifthsTree (rank Free)
open private iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private finiteUpper_phase_cases finiteUpper_phase_mod from Collatz.Ledger.TriplingFiniteUpperComplement

/-- Eight clock-two profiles, two for each depth from one through four, and the
eleven clock-three profiles at depths zero through five. -/
def Profile (g d D : ℕ) : Prop := TriplingLowClockFreeProfiles.Profile g d D ∧ g≤3 ∧ d≤5 ∧ (g=2 → d≤4)

def Remaining (P : ℕ→Prop) : Prop :=
  ∀ d D g u v : ℕ, Profile g d D → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u↔P v)

private theorem parameters {b : ℕ} (pb : 0<b) (free : Free b) :
    ∃ d u g v, TriplingFiniteUpperParameters b d u g v := by
  obtain ⟨d,u,eqb,ou⟩ := adaptive_exists_odd_part b pb
  have hd : d≤6 := by
    by_contra! high
    have off := free (128,0) (by decide +kernel)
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


private theorem coordinates {d D g u v : ℕ} (free : Free (2^d*u)) (adm : (2^d*u)%9=1)
    (ou : Odd u) (ov : Odd v) (hg : 2≤g) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) : Profile g d D := by
  obtain ⟨prior,offSeventh,offFifthEighth⟩ := TriplingClockThreeFifthsTree.free_iff.mp free
  obtain ⟨base,offNinth,offEighth,offThird⟩ := TriplingClockThreeDepthSixTree.free_iff.mp prior
  exact TriplingClockThreeFifthsClassification.of_free base offNinth offEighth offThird offSeventh offFifthEighth ou ov hg adm phase shape

/-- Every admitted multiple of 64 compares under strict induction at its own rank. -/
theorem multiple {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {B : ℕ}
    (adm : B%9=1) (div : 64∣B) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (9*B-1) := by
  have pos : 0<B := by omega
  have charged : ¬Free B := by
    intro free
    obtain ⟨d,u,g,v,pr⟩ := parameters pos free
    rw [pr.base] at adm free div
    have sd := (coordinates free adm pr.odd_u pr.odd_v pr.halving_ge
      (finiteUpper_phase_cases d u) pr.upper).2.2.1
    exact (adaptive_not_dvd_of_short (show d<6 by omega) pr.odd_u)
      (show (2:ℕ)^6∣2^d*u from div)
  exact TriplingLowClockRank.charged hp pos (TriplingChargedClassRank.rank_charged charged).symm.le
    (fun _ pn fee => TriplingClockThreeFifthsTree.interval hp (TriplingChargedClassRank.prices _) below pn fee)

/-- Halving the lower arm and taking the native odd steps on the upper arm gives
one signed target for every admitted parent of depth at least six. -/
theorem common_native {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {d u : ℕ}
    (hd : 6≤d) (adm : (2^d*u)%9=1) (below : TriplingAgreementBelowWith rank P (2^d*u)) :
    P u ↔ P (3^(d+2)*u-1) := by
  have pos : 0<u := by by_contra! h; simp [show u=0 by omega] at adm
  have div : 64∣2^d*u := (Nat.pow_dvd_pow 2 hd).trans (dvd_mul_right _ _)
  have paid := multiple hp adm div below
  have left := iter_label hp (shortcutFork_halvings d u)
  have right := iter_label hp (adaptive_odd_shift d (9*u) (by omega))
  have m : 9*(2^d*u)=2^d*(9*u) := by ring
  have e : 3^(d+2)*u=3^d*(9*u) := by rw [pow_add]; ring
  rw [m] at paid
  rw [e]
  exact left.symm.trans (paid.trans right)

/-- All physical parents at depth six or higher, at their original induction wallet. -/
theorem depth_six {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {d D g u v : ℕ} (hd : 6≤d) (hg : 2≤g) (ou : Odd u) (ov : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith rank P (2^d*u)) :
    P (2^d*u)↔P (9*(2^d*u)-1) := by
  have charged : ¬Free (2^d*u) := by
    intro free
    have h := (coordinates free adm ou ov hg phase shape).2.2.1
    omega
  have floor := TriplingChargedClassRank.rank_charged charged
  exact TriplingLowClockRank.charged hp (Nat.mul_pos (pow_pos (by decide) _) ou.pos) floor.symm.le
    (fun _ pos fee => TriplingClockThreeFifthsTree.interval hp (TriplingChargedClassRank.prices _) below pos fee)

/-- Either depth-five clock-two phase at the rank of its own physical parent. -/
theorem depth_five {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {u v D : ℕ} (ou : Odd u) (ov : Odd v) (adm : (2^5*u)%9=1)
    (phase : D=7 ∨ D=8) (shape : 3^D*u=1+2^2*v)
    (below : TriplingAgreementBelowWith rank P (2^5*u)) :
    P (2^5*u)↔P (9*(2^5*u)-1) := by
  have charged : ¬Free (2^5*u) := by
    intro free
    exact (by decide : ¬(5:ℕ)≤4)
      ((coordinates free adm ou ov (by decide : 2≤2) phase shape).2.2.2 rfl)
  exact TriplingLowClockRank.charged hp (Nat.mul_pos (pow_pos (by decide) _) ou.pos)
    (TriplingChargedClassRank.rank_charged charged).symm.le
    (fun _ pos fee => TriplingClockThreeFifthsTree.interval hp (TriplingChargedClassRank.prices _) below pos fee)

theorem collatz (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingClockThreeFifthsTree.collatz _ n pos
  intro b pb adm free below
  obtain ⟨d,u,g,v,pr⟩ := parameters pb free
  have hp (x : ℕ) : ReachesOne x↔ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at adm free below
  have which := coordinates free adm pr.odd_u pr.odd_v pr.halving_ge (finiteUpper_phase_cases d u) pr.upper
  exact low d _ g u v which free adm pr.odd_u pr.odd_v pr.upper below

#print axioms multiple
#print axioms common_native
#print axioms depth_six
#print axioms depth_five
#print axioms collatz
end CollatzConjecture.TriplingClockThreeFifthsReduction
