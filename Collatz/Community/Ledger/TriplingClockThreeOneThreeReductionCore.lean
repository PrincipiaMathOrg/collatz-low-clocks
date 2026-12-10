import Collatz.Community.Ledger.TriplingClockThreeJointFourthTree
import Collatz.Community.Ledger.TriplingClockThreeFourteenClassification
import Collatz.Ledger.TriplingFiniteUpperComplement

/-! With a checked 38-interval at the 37-class rank, the (2;1,3) parents
close at their own rank and the callback has thirteen rows. -/
namespace CollatzConjecture.TriplingClockThreeOneThreeReductionCore
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
open private finiteUpper_phase_cases finiteUpper_phase_mod finiteUpper_phase_forced
  from Collatz.Ledger.TriplingFiniteUpperComplement

abbrev extra : List (ℕ × ℕ) := [(144,46)]
abbrev banned := extra ++ TriplingClockThreeJointFourthTree.banned
abbrev Free := TriplingChargedClassRank.Free banned
abbrev rank := TriplingChargedClassRank.rank banned

/-- The fourteen rows of the 36-class rank without (2;1,3). -/
def Profile (g d D : ℕ) : Prop :=
  TriplingLowClockFreeProfiles.Profile g d D ∧ g≤3 ∧ (g=2 → d≤4) ∧ (g=3 → d≤2 ∨ (d=3 ∧ D=5)) ∧
    ¬(g=2 ∧ d=1 ∧ D=3)

def Remaining (P : ℕ→Prop) : Prop :=
  ∀ d D g u v : ℕ, Profile g d D → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u↔P v)

/-- The (2;1,3) parents are exactly the class 46 mod 144. -/
theorem one_three_class {u v : ℕ} (adm : (2^1*u)%9=1) (ov : Odd v) (shape : 3^3*u=1+2^2*v) :
    (2^1*u)%144=46 := by
  obtain ⟨w,rfl⟩ := ov
  norm_num at adm shape ⊢
  omega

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
  have free36 : TriplingClockThreeJointFourthTree.Free (2^d*u) :=
    fun c hc => free c (List.mem_append.mpr (Or.inr hc))
  obtain ⟨base,offThree,off3520,off2368,off1504,off928⟩ :=
    TriplingClockThreeJointFourthTree.free_iff.mp free36
  have h := TriplingClockThreeFourteenClassification.of_free base offThree off3520 off2368 off1504 off928
    ou ov hg adm phase shape
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact free (144,46) (by decide) (one_three_class adm ov shape)

private theorem charged {t : NCover} (cert : gSafe banned 38 38 t 2 1 = true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (pb : 0 < b) (paid : ¬Free b) (below : TriplingAgreementBelowWith rank P b) :
    P b ↔ P (9*b-1) :=
  TriplingLowClockRank.charged hp pb (TriplingChargedClassRank.rank_charged paid).ge
    (fun _ pn fee => TriplingChargedClassRank.interval_of cert hp
      (TriplingChargedClassRank.prices banned) below pn fee)

/-- The complete (2;1,3) row, subject to the 37-class interval certificate. -/
theorem row {t : NCover} (cert : gSafe banned 38 38 t 2 1 = true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (adm : (2^1*u)%9=1) (ou : Odd u) (ov : Odd v) (shape : 3^3*u=1+2^2*v)
    (below : TriplingAgreementBelowWith rank P (2^1*u)) : P u ↔ P v := by
  have phase : triplingFiniteUpperPhase 1 u = 3 :=
    finiteUpper_phase_forced (Or.inl rfl) (by rw [shape]; omega)
  have pr : TriplingFiniteUpperParameters (2^1*u) 1 u 2 v :=
    ⟨by decide, rfl, ou, by decide, ov, by rw [phase]; exact shape⟩
  have paid : ¬Free (2^1*u) :=
    fun free => free (144,46) (by decide) (one_three_class adm ov shape)
  exact (triplingFiniteUpper_comparison hp pr).mp
    (charged cert hp (Nat.mul_pos (by decide) ou.pos) paid below)

theorem free_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : ℕ} (pb : 0 < b) (adm : b%9=1) (free : Free b)
    (below : TriplingAgreementBelowWith rank P b) : P b ↔ P (9*b-1) := by
  obtain ⟨d,u,g,v,pr⟩ := parameters pb free
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at adm free below
  have which := coordinates free adm pr.odd_u pr.odd_v pr.halving_ge (finiteUpper_phase_cases d u) pr.upper
  exact low d _ g u v which free adm pr.odd_u pr.odd_v pr.upper below

theorem collatz {t : NCover} (cert : gSafe banned 38 38 t 2 1 = true)
    (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x↔ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact TriplingChargedClassRank.collatz_of cert (fun _ => free_step hp low) n pos

#print axioms one_three_class
#print axioms row
#print axioms collatz
end CollatzConjecture.TriplingClockThreeOneThreeReductionCore
