import Collatz.Community.Ledger.TriplingEightCommonJoinB
import Collatz.Community.Ledger.TriplingGatesKernelBridge
import Collatz.Community.Ledger.TriplingDyadic6847Receiver
import Collatz.Community.Ledger.TriplingClockThreeTwoFivePatches
import Collatz.Ledger.TriplingFiniteUpperComplement

/-! Exact common-eight coordinates by reusing Sven's already-landed nine-row
arithmetic classifier. Only the additional424 cylinder is analyzed here.
This classification is not, by itself, a whole-profile/interval closure. -/
namespace CollatzConjecture.TriplingEightCommonCoordinates
open TriplingChargedClassRank
abbrev marks := TriplingDyadic6847Receiver.marks
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def profiles : List (Nat×Nat×Nat) :=
 [(2,1,3),(2,1,4),(2,2,4),(2,2,5),(2,3,5),(3,0,3),(3,1,3),(3,1,4)]

theorem free_split (b : Nat) : Free marks b ↔
    Free TriplingNineClockThreeTwoFiveCoordinates.marks b ∧ b%576≠424 := by
  have split : b%288≠136 ↔ b%576≠136 ∧ b%576≠424 := by omega
  change (∀ c∈[(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),
      (288,136),(576,172),(576,280),(576,460)],b%c.1≠c.2) ↔
    (∀ c∈[(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),
      (576,136),(576,172),(576,280),(576,460)],b%c.1≠c.2) ∧ b%576≠424
  simp only [List.forall_mem_cons,List.forall_mem_nil,and_true]
  rw [split]
  tauto

theorem old_free_bool (b : Nat) :
    Free TriplingNineClockThreeTwoFiveCoordinates.marks b ↔
      TriplingNineClockThreeTwoFiveCoordinates.charged b=false := by
  constructor
  · intro h
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨c,hc,eq⟩ := List.any_eq_true.mp yes
    exact h c hc (by simpa using eq)
  · intro no c hc eq
    have yes : TriplingNineClockThreeTwoFiveCoordinates.charged b=true :=
      List.any_eq_true.mpr ⟨c,hc,by simpa using eq⟩
    rw [no] at yes
    cases yes

private theorem removed_iff {d D g u v : Nat}
    (old : (g,d,D)∈TriplingNineClockThreeTwoFiveCoordinates.profiles)
    (ou : u%2=1) (ov : v%2=1) (admit : (2^d*u)%9=1)
    (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%576=424 ↔ (g,d,D)=(2,3,6) := by
  change (g,d,D)∈[(2,1,3),(2,1,4),(2,2,4),(2,2,5),(2,3,5),(2,3,6),
    (3,0,3),(3,1,3),(3,1,4)] at old
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at old
  rcases old with h|h|h|h|h|h|h|h|h
  all_goals
    rcases h with ⟨rfl,rfl,rfl⟩
    norm_num at admit shape ⊢ <;> omega

private theorem profiles_filter : profiles =
    TriplingNineClockThreeTwoFiveCoordinates.profiles.filter
      (fun t => decide (t≠(2,3,6))) := by decide +kernel

/-- Every depth, phase and cofactor at the same complete common class list. -/
theorem free_iff_profile {d D g u v : Nat} (ou : u%2=1) (ov : v%2=1)
    (admit : (2^d*u)%9=1) (hg : 2≤g) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) : Free marks (2^d*u) ↔ (g,d,D)∈profiles := by
  have prior := TriplingNineClockThreeTwoFiveCoordinates.free_iff_profile ou ov admit hg phase shape
  have old : Free TriplingNineClockThreeTwoFiveCoordinates.marks (2^d*u) ↔
      (g,d,D)∈TriplingNineClockThreeTwoFiveCoordinates.profiles :=
    (old_free_bool _).trans prior
  rw [free_split,old,profiles_filter,List.mem_filter]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨member,off⟩
    exact ⟨member,fun eq => off ((removed_iff member ou ov admit shape).mpr eq)⟩
  · rintro ⟨member,off⟩
    exact ⟨member,fun eq => off ((removed_iff member ou ov admit shape).mp eq)⟩

#print axioms free_split
#print axioms free_iff_profile
end CollatzConjecture.TriplingEightCommonCoordinates

/-! Structural reduction at the common M9+(576,460) rank. The interval
argument is supplied by TriplingEightCommonInterval in the final client.
Coordinate proof reused from Sven Ullrich; frontier patches from Erichou;
donor assembly and this reduction by GPT-6.1-Sol. -/
namespace CollatzConjecture.TriplingEightCommonReduction
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open private high_charged from Collatz.Community.Ledger.TriplingClockThreeTwoFivePatches
open private finiteUpper_phase_cases finiteUpper_phase_mod from Collatz.Ledger.TriplingFiniteUpperComplement
abbrev marks := TriplingEightCommonCoordinates.marks
abbrev profiles := TriplingEightCommonCoordinates.profiles
abbrev rank := TriplingChargedClassRank.rank marks
abbrev Free := TriplingChargedClassRank.Free marks
set_option maxHeartbeats 0

/-- Exactly eight original-parent comparisons remain at this one rank. -/
def Remaining (P : Nat → Prop) : Prop :=
  ∀ d D g u v : Nat, (g,d,D)∈profiles → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

private theorem parameters {b : Nat} (pb : 0<b) (adm : b%9=1) (free : Free b) :
    ∃ d u g v, TriplingFiniteUpperParameters b d u g v := by
  obtain ⟨d,u,eqb,ou⟩ := adaptive_exists_odd_part b pb
  have hd : d≤6 := by
    by_contra! high
    have off := TriplingEightCommonCoordinates.old_free_bool b |>.mp
      ((TriplingEightCommonCoordinates.free_split b).mp free).1
    have hmul : 128∣b := eqb ▸
      ((Nat.pow_dvd_pow 2 (show 7≤d by omega)).trans (dvd_mul_right _ _))
    have highCharge := high_charged ((by decide : 32∣128).trans hmul) adm
    simp [off] at highCharge
  let D := triplingFiniteUpperPhase d u
  have phase : D=d+2 ∨ D=d+3 := finiteUpper_phase_cases d u
  have sz : 9≤3^D*u :=
    (Nat.pow_le_pow_right (by decide : 0<3) (show 2≤D by omega)).trans
      ((Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ ou.pos))
  obtain ⟨g,v,eqv,ov⟩ := adaptive_exists_odd_part (3^D*u-1) (by omega)
  have m4 : 3^D*u%4=1 := finiteUpper_phase_mod ou
  have div : (2:Nat)^2∣3^D*u-1 := by omega
  have hg : 2≤g := by
    by_contra! short
    exact (adaptive_not_dvd_of_short short ov) (eqv ▸ div)
  exact ⟨d,u,g,v,⟨by omega,eqb,ou,hg,ov,by change 3^D*u=1+2^g*v; omega⟩⟩

theorem free_parent {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : Nat} (pb : 0<b) (adm : b%9=1) (free : Free b)
    (below : TriplingAgreementBelowWith rank P b) : P b ↔ P (9*b-1) := by
  obtain ⟨d,u,g,v,pr⟩ := parameters pb adm free
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at adm free below
  exact low d _ g u v
    ((TriplingEightCommonCoordinates.free_iff_profile
      (Nat.odd_iff.mp pr.odd_u) (Nat.odd_iff.mp pr.odd_v) adm pr.halving_ge
      (finiteUpper_phase_cases d u) pr.upper).mp free)
    free adm pr.odd_u pr.odd_v pr.upper below

/-- The charged comparison uses only Below at the caller's own original parent. -/
theorem charged_comparison_from {t : NCover}
    (checked : gSafe marks 38 38 t 2 1=true)
    {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b : Nat} (pb : 0<b) (charged : ¬Free b)
    (below : TriplingAgreementBelowWith rank P b) : P b ↔ P (9*b-1) :=
  TriplingLowClockRank.charged hp pb (rank_charged charged).ge
    (fun _ pn fee => interval_of checked hp (prices marks) below pn fee)

/-- Retains every physical index outside the eight, including every clock≥4. -/
theorem physical_closed_from {t : NCover}
    (checked : gSafe marks 38 38 t 2 1=true)
    {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D g u v : Nat} (ou : Odd u) (ov : Odd v) (adm : (2^d*u)%9=1)
    (hg : 2≤g) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (closed : (g,d,D)∉profiles)
    (below : TriplingAgreementBelowWith rank P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have off : ¬Free (2^d*u) := fun free => closed
    ((TriplingEightCommonCoordinates.free_iff_profile
      (Nat.odd_iff.mp ou) (Nat.odd_iff.mp ov) adm hg phase shape).mp free)
  exact charged_comparison_from checked hp (Nat.mul_pos (pow_pos (by decide) _) ou.pos) off below

/-- The entire (3;2,5) row, all odd cofactors, at the original parent 4u. -/
theorem whole325_from {t : NCover} (checked : gSafe marks 38 38 t 2 1=true)
    {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v : Nat} (ou : Odd u) (ov : Odd v) (adm : (4*u)%9=1)
    (shape : 243*u=1+8*v)
    (below : TriplingAgreementBelowWith rank P (4*u)) : P u ↔ P v := by
  have phase : triplingFiniteUpperPhase 2 u=5 := by
    unfold triplingFiniteUpperPhase
    split_ifs with h
    · norm_num at h
      omega
    · rfl
  have pr : TriplingFiniteUpperParameters (4*u) 2 u 3 v :=
    ⟨by decide,rfl,ou,by decide,ov,by rw [phase]; norm_num; exact shape⟩
  apply (triplingFiniteUpper_comparison hp pr).mp
  exact physical_closed_from checked hp (d:=2) (D:=5) (g:=3) ou ov adm (by decide) (Or.inr rfl)
    shape (by decide +kernel) below

theorem clock_ge_four_from {t : NCover} (checked : gSafe marks 38 38 t 2 1=true)
    {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D g u v : Nat} (ou : Odd u) (ov : Odd v) (adm : (2^d*u)%9=1)
    (hg : 4≤g) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith rank P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  apply physical_closed_from checked hp ou ov adm (by omega) phase shape ?_ below
  have small : profiles.all (fun r => decide (r.1≤3))=true := by decide +kernel
  intro member
  have := of_decide_eq_true (List.all_eq_true.mp small _ member)
  omega

theorem agreement_from {t : NCover} (checked : gSafe marks 38 38 t 2 1=true)
    {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : Nat} (pb : 0<b) (adm : b%9=1) :
    P b ↔ P (9*b-1) :=
  agreement_of checked hp
    (fun _ pos admit free below => free_parent hp low pos admit free below) pb adm

theorem collatz_from {t : NCover} (checked : gSafe marks 38 38 t 2 1=true)
    (low : Remaining ReachesOne) (n : Nat) (pos : 0<n) : ReachesOne n := by
  have hp (x : Nat) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact TriplingChargedClassRank.collatz_of checked
    (fun _ pb adm free below => free_parent hp low pb adm free below) n pos

#print axioms free_parent
#print axioms physical_closed_from
#print axioms whole325_from
#print axioms clock_ge_four_from
#print axioms agreement_from
#print axioms collatz_from
end CollatzConjecture.TriplingEightCommonReduction
namespace CollatzConjecture.TriplingEightCommonIntervalData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
theorem numerical_checked : TriplingGatesKernel.gSafe mask 38 38 t1 2 1=true := c1
noncomputable def canonicalTree : TriplingLowClockTree.NCover := TriplingGatesKernelBridge.toCanonical t1
theorem checked : TriplingChargedClassRank.gSafe TriplingDyadic6847Receiver.marks 38 38 canonicalTree 2 1=true :=
  TriplingGatesKernelBridge.canonical_accepts numerical_checked
theorem certified : ∃ t : TriplingLowClockTree.NCover,
    TriplingChargedClassRank.gSafe TriplingDyadic6847Receiver.marks 38 38 t 2 1=true :=
  ⟨canonicalTree,checked⟩
#print axioms numerical_checked
#print axioms checked
#print axioms certified
end CollatzConjecture.TriplingEightCommonIntervalData

namespace CollatzConjecture.TriplingEightCommonVerified
open TriplingChargedClassRank
abbrev marks := TriplingEightCommonCoordinates.marks
abbrev rank := TriplingChargedClassRank.rank marks
abbrev profiles := TriplingEightCommonCoordinates.profiles
abbrev Remaining := TriplingEightCommonReduction.Remaining
noncomputable def tree := TriplingEightCommonIntervalData.canonicalTree
theorem checked : gSafe marks 38 38 tree 2 1=true := TriplingEightCommonIntervalData.checked
theorem certified : ∃ t : TriplingLowClockTree.NCover, gSafe marks 38 38 t 2 1=true := ⟨tree,checked⟩

/-- Actual 38-interval, with no unproved certificate premise. -/
theorem interval {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B n : Nat} (below : TriplingAgreementBelowWith rank P B)
    (pos : 0<n) (fee : 38*n<rank B) : P n ↔ P 1 :=
  interval_of checked hp (prices marks) below pos fee

/-- Whole (3;2,5), every cofactor, at the SAME original parent. -/
theorem whole325 {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v : Nat} (ou : Odd u) (ov : Odd v) (adm : (4*u)%9=1)
    (shape : 243*u=1+8*v)
    (below : TriplingAgreementBelowWith rank P (4*u)) : P u ↔ P v :=
  TriplingEightCommonReduction.whole325_from checked hp ou ov adm shape below

theorem whole325_ray {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : Nat)
    (below : TriplingAgreementBelowWith rank P (460+576*k)) :
    P (115+144*k) ↔ P (3493+4374*k) := by
  apply whole325 hp (by rw [Nat.odd_iff]; omega) (by rw [Nat.odd_iff]; omega)
    (by omega) (by ring)
  simpa [show 4*(115+144*k)=460+576*k by ring] using below

/-- All earlier closed physical rows remain closed at the same new rank. -/
theorem original_rows {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D g u v : Nat} (ou : Odd u) (ov : Odd v) (adm : (2^d*u)%9=1)
    (hg : 2≤g) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (closed : (g,d,D)∉profiles)
    (below : TriplingAgreementBelowWith rank P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) :=
  TriplingEightCommonReduction.physical_closed_from checked hp ou ov adm hg phase shape closed below

theorem clock_ge_four {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D g u v : Nat} (ou : Odd u) (ov : Odd v) (adm : (2^d*u)%9=1)
    (hg : 4≤g) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith rank P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) :=
  TriplingEightCommonReduction.clock_ge_four_from checked hp ou ov adm hg phase shape below

theorem agreement {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : Nat} (pb : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) :=
  TriplingEightCommonReduction.agreement_from checked hp low pb adm

/-- Exactly eight remaining original-parent callbacks imply convergence.
The full interval is proved above, rather than assumed as Certified. -/
theorem collatz (low : Remaining ReachesOne) (n : Nat) (pos : 0<n) : ReachesOne n :=
  TriplingEightCommonReduction.collatz_from checked low n pos
#print axioms checked
#print axioms certified
#print axioms interval
#print axioms whole325
#print axioms whole325_ray
#print axioms original_rows
#print axioms clock_ge_four
#print axioms agreement
#print axioms collatz
end CollatzConjecture.TriplingEightCommonVerified
