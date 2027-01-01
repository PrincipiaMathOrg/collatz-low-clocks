import Collatz.Community.Ledger.TriplingClockThree313Classes
import Collatz.Community.Ledger.TriplingClockTwoNineReduction

/-! Original-parent physical client for M9 plus (288,118).
The global interval certificate remains an explicit, currently open input. -/
namespace CollatzConjecture.TriplingClockThree313Retained
open TriplingLowClockTree (NCover)
open private parameters from Collatz.Community.Ledger.TriplingClockTwoNineReduction
open private finiteUpper_phase_cases finiteUpper_phase_mod from Collatz.Ledger.TriplingFiniteUpperComplement

abbrev marks := TriplingClockThree313Classes.marks
abbrev profiles := TriplingClockThree313Classes.profiles
abbrev rank := TriplingChargedClassRank.rank marks
abbrev Free := TriplingChargedClassRank.Free marks

def Certified : Prop :=
  ∃ t : NCover, TriplingChargedClassRank.gSafe marks 38 38 t 2 1 = true

def Remaining (P : Nat → Prop) : Prop :=
  ∀ d D g u v : Nat, (g,d,D) ∈ profiles → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

theorem free_old {b : Nat} (free : Free b) : TriplingClockTwoNine.Free b := by
  intro c hc
  exact free c (List.mem_append_left _ hc)

private theorem free_false {b : Nat} (free : Free b) :
    TriplingClockThree313Classes.charged b=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨c,hc,h⟩ := List.any_eq_true.mp yes
  exact free c hc (of_decide_eq_true (by simpa using h))

theorem interval {P : Nat → Prop} {V : Nat → Nat} (cert : Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (price : TriplingChargedClassRank.Prices marks V) {B n : Nat}
    (below : TriplingAgreementBelowWith V P B) (pos : 0<n) (fee : 38*n<V B) :
    P n ↔ P 1 := by
  obtain ⟨t,passed⟩ := cert
  exact TriplingChargedClassRank.interval_of passed hp price below pos fee

theorem charged_original {P : Nat → Prop} (cert : Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : Nat} (pos : 0<B)
    (charged : ¬Free B) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (9*B-1) :=
  TriplingLowClockRank.charged hp pos (TriplingChargedClassRank.rank_charged charged).ge
    (fun _ pn fee => interval cert hp (TriplingChargedClassRank.prices marks) below pn fee)

/-- All physical exclusions at this rank, with the same original parent Below. -/
theorem excluded_physical {P : Nat → Prop} (cert : Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B d u g v : Nat}
    (pr : TriplingFiniteUpperParameters B d u g v) (admit : B%9=1)
    (excluded : (g,d,triplingFiniteUpperPhase d u) ∉ profiles)
    (below : TriplingAgreementBelowWith rank P B) : P u ↔ P v := by
  have nc : ¬Free B := by
    intro hf
    rw [pr.base] at hf admit
    apply excluded
    exact (TriplingClockThree313Classes.free_iff_profile
      (Nat.odd_iff.mp pr.odd_u) (Nat.odd_iff.mp pr.odd_v) admit pr.halving_ge
      (finiteUpper_phase_cases d u) pr.upper).mp (free_false hf)
  have positive : 0<B := pr.base ▸ Nat.mul_pos (Nat.pow_pos (by decide)) pr.odd_u.pos
  exact (triplingFiniteUpper_comparison hp pr).mp
    (charged_original cert hp positive nc below)

/-- Every M9-closed physical row, including all higher clocks, is retained.
This proof uses the successor rank's own interval and its own original Below. -/
theorem retains_m9 {P : Nat → Prop} (cert : Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B d u g v : Nat}
    (pr : TriplingFiniteUpperParameters B d u g v) (admit : B%9=1)
    (excluded : (g,d,triplingFiniteUpperPhase d u) ∉ TriplingClockTwoNine.profiles)
    (below : TriplingAgreementBelowWith rank P B) : P u ↔ P v := by
  apply excluded_physical cert hp pr admit _ below
  intro index
  exact excluded ((TriplingClockThree313Classes.mem_profiles _ _ _).mp index).1

/-- The whole (3;1,3) comparison, conditional on the actual global interval. -/
theorem profile_313_closed {P : Nat → Prop} (cert : Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : Nat}
    (oddU : Odd u) (oddV : Odd v) (admit : (2*u)%9=1)
    (shape : 27*u=1+8*v)
    (below : TriplingAgreementBelowWith rank P (2*u)) : P u ↔ P v := by
  have phase : triplingFiniteUpperPhase 1 u=3 := by
    clear * - u v oddU shape
    rcases finiteUpper_phase_cases 1 u with h|h
    · simpa using h
    · have key : (3^(triplingFiniteUpperPhase 1 u)*u)%4=1 :=
        finiteUpper_phase_mod oddU
      rw [h] at key
      norm_num at key
      omega
  have pr : TriplingFiniteUpperParameters (2*u) 1 u 3 v := by
    refine ⟨by decide,by norm_num,oddU,by decide,oddV,?_⟩
    rw [phase]
    simpa using shape
  apply excluded_physical cert hp pr admit _ below
  rw [phase]
  decide

private theorem free_parent {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Remaining P)
    {b : Nat} (pos : 0<b) (admit : b%9=1) (free : Free b)
    (below : TriplingAgreementBelowWith rank P b) : P b ↔ P (9*b-1) := by
  obtain ⟨d,u,g,v,pr⟩ := parameters pos admit (free_old free)
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at admit free below
  exact low d _ g u v
    ((TriplingClockThree313Classes.free_iff_profile (Nat.odd_iff.mp pr.odd_u)
      (Nat.odd_iff.mp pr.odd_v) admit pr.halving_ge
      (finiteUpper_phase_cases d u) pr.upper).mp (free_false free))
    free admit pr.odd_u pr.odd_v pr.upper below

theorem agreement {P : Nat → Prop} (cert : Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Remaining P)
    {b : Nat} (pos : 0<b) (admit : b%9=1) : P b ↔ P (9*b-1) := by
  obtain ⟨t,passed⟩ := cert
  exact TriplingChargedClassRank.agreement_of passed hp
    (fun _ pb hb hf hbelow => free_parent hp low pb hb hf hbelow) pos admit

/-- Exactly eight callback rows; Certified is still an explicit open premise. -/
theorem collatz (cert : Certified) (low : Remaining ReachesOne)
    (n : Nat) (pos : 0<n) : ReachesOne n := by
  have hp (x : Nat) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  obtain ⟨t,passed⟩ := cert
  exact TriplingChargedClassRank.collatz_of passed
    (fun _ pb hb hf hbelow => free_parent hp low pb hb hf hbelow) n pos

#print axioms retains_m9
#print axioms profile_313_closed
#print axioms collatz
end CollatzConjecture.TriplingClockThree313Retained
