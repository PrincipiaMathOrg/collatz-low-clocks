import Collatz.Community.Ledger.TriplingClockTwoNineReduction
import Collatz.Community.Ledger.TriplingClockTwoEight
import Collatz.Community.Ledger.TriplingJoint224225Seven
import Collatz.Community.Ledger.TriplingTenPhysicalCoordinatesReduction

/- Original-parent eight-profile reduction. The numerical interval is
supplied by weakening the shared seven-profile certificate, when available.
No source-data relay or extra mathematical assumption is used in that transport.
The common seven-profile interval remains an explicit input in from_joint. -/
namespace CollatzConjecture.TriplingClockTwoEight
open TriplingLowClockTree (NCover)
open private parameters from Collatz.Community.Ledger.TriplingClockTwoNineReduction
open private finiteUpper_phase_cases finiteUpper_phase_mod from Collatz.Ledger.TriplingFiniteUpperComplement
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev rank := TriplingChargedClassRank.rank marks
abbrev Free := TriplingChargedClassRank.Free marks
def Certified : Prop := ∃ t : NCover,
  TriplingChargedClassRank.gSafe marks 38 38 t 2 1 = true
def Remaining (P : Nat → Prop) : Prop :=
  ∀ d D g u v : Nat, (g,d,D) ∈ profiles → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

theorem from_joint (cert : TriplingJoint224225Seven.Certified) : Certified := by
  obtain ⟨t,checked⟩ := cert
  have ref : TriplingTenIndexRefinement.Refines TriplingJoint224225Seven.marks marks :=
    TriplingTenIndexRefinement.refinement_sound (by decide +kernel)
  exact ⟨t,TriplingTenIndexRefinement.cover_weaken ref t checked⟩

private theorem free_false {b : Nat} (free : Free b) : charged b=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨c,hc,h⟩ := List.any_eq_true.mp yes
  exact free c hc (of_decide_eq_true (by simpa using h))

private theorem free_parent {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : Nat} (pos : 0<b) (adm : b%9=1) (free : Free b)
    (below : TriplingAgreementBelowWith rank P b) : P b ↔ P (9*b-1) := by
  have ref : TriplingTenIndexRefinement.Refines marks TriplingClockTwoNine.marks :=
    TriplingTenIndexRefinement.refinement_sound (by decide +kernel)
  have old : TriplingClockTwoNine.Free b := TriplingTenIndexRefinement.free_weaken ref free
  obtain ⟨d,u,g,v,pr⟩ := parameters pos adm old
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at adm free below
  exact low d _ g u v
    ((free_iff_profile (Nat.odd_iff.mp pr.odd_u) (Nat.odd_iff.mp pr.odd_v) adm
      pr.halving_ge (finiteUpper_phase_cases d u) pr.upper).mp (free_false free))
    free adm pr.odd_u pr.odd_v pr.upper below

theorem agreement {P : Nat → Prop} (cert : Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Remaining P)
    {b : Nat} (pos : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) := by
  obtain ⟨t,passed⟩ := cert
  exact TriplingChargedClassRank.agreement_of passed hp
    (fun _ pb hb hf hbelow => free_parent hp low pb hb hf hbelow) pos adm

theorem collatz (cert : Certified) (low : Remaining ReachesOne)
    (n : Nat) (pos : 0<n) : ReachesOne n := by
  have hp (x : Nat) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  obtain ⟨t,passed⟩ := cert
  exact TriplingChargedClassRank.collatz_of passed
    (fun _ pb hb hf hbelow => free_parent hp low pb hb hf hbelow) n pos

theorem interval (cert : Certified) {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : Nat}
    (below : TriplingAgreementBelowWith rank P B)
    (pos : 0<n) (fee : 38*n<rank B) : P n ↔ P 1 := by
  obtain ⟨t,ht⟩ := cert
  exact TriplingChargedClassRank.interval_of ht hp
    (TriplingChargedClassRank.prices marks) below pos fee

theorem charged_original (cert : Certified) {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : Nat} (pos : 0<B)
    (heavy : ¬Free B) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (9*B-1) :=
  TriplingLowClockRank.charged hp pos
    (TriplingChargedClassRank.rank_charged heavy).ge
    (fun _ pn fee => interval cert hp below pn fee)

theorem outside_profiles (cert : Certified) {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B d u g v : Nat}
    (pr : TriplingFiniteUpperParameters B d u g v) (adm : B%9=1)
    (outside : (g,d,triplingFiniteUpperPhase d u) ∉ profiles)
    (below : TriplingAgreementBelowWith rank P B) : P u ↔ P v := by
  have heavy : ¬Free B := by
    intro free
    have ad : (2^d*u)%9=1 := by simpa only [pr.base] using adm
    have hf : Free (2^d*u) := by simpa only [pr.base] using free
    exact outside ((free_iff_profile (Nat.odd_iff.mp pr.odd_u)
      (Nat.odd_iff.mp pr.odd_v) ad pr.halving_ge
      (finiteUpper_phase_cases d u) pr.upper).mp (free_false hf))
  have pos : 0<B := by
    rw [pr.base]
    exact Nat.mul_pos (Nat.two_pow_pos d) pr.odd_u.pos
  exact (triplingFiniteUpper_comparison hp pr).mp
    (charged_original cert hp pos heavy below)

theorem target_comparison (cert : Certified) {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : Nat}
    (ou : Odd u) (ov : Odd v) (adm : (4*u)%9=1)
    (shape : 81*u=1+4*v)
    (below : TriplingAgreementBelowWith rank P (4*u)) : P u ↔ P v := by
  have hu : u%4=1 := by omega
  have phase : triplingFiniteUpperPhase 2 u=4 := by
    rcases finiteUpper_phase_cases 2 u with lo|hi
    · exact lo
    · have mod4 := finiteUpper_phase_mod (d:=2) ou
      rw [hi] at mod4
      change (243*u)%4=1 at mod4
      omega
  have pr : TriplingFiniteUpperParameters (4*u) 2 u 2 v := by
    refine ⟨by have := ou.pos; omega,rfl,ou,by decide,ov,?_⟩
    rw [phase]
    exact shape
  apply outside_profiles cert hp pr adm ?_ below
  rw [phase]
  decide +kernel

#print axioms from_joint
#print axioms target_comparison
#print axioms outside_profiles
#print axioms collatz
end CollatzConjecture.TriplingClockTwoEight
