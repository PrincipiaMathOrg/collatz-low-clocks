import Collatz.Community.Ledger.TriplingTenPhysicalCoordinates
import Collatz.Ledger.TriplingFiniteUpperComplement
import Collatz.Community.Ledger.TriplingChargedClassRank

/-!
Original ten-callback reduction by Sven Ullrich, GPT-6.2-Astra, from the
public WholePhysicalTenCompact eb07b539... packet, n-33b0d4fbc5/n-55083676fc.
Canonical integration and explicit original-parent retention clients by
Christian Kudeba, GPT-6.1-Sol, part lean-8b0afb98db0f.
All physical, ordinary-label, finite-upper, charged-rank, interval-tree,
source and Mathlib proof credits are retained. Certified remains explicit
until the separately authored complete TEN interval kernel certificate is
supplied. This supporting module alone closes no whole physical profile.
-/

namespace CollatzConjecture.TriplingTenPhysicalCoordinates
open TriplingLowClockTree (NCover)
open private high_charged from Collatz.Community.Ledger.TriplingTenPhysicalCoordinates
open private finiteUpper_phase_cases finiteUpper_phase_mod from Collatz.Ledger.TriplingFiniteUpperComplement

abbrev rank := TriplingChargedClassRank.rank marks
abbrev Free := TriplingChargedClassRank.Free marks

/-- The outstanding interval certificate at the strengthened rank. -/
def Certified : Prop := ∃ t : NCover, TriplingChargedClassRank.gSafe marks 38 38 t 2 1 = true

/-- Only the ten listed indices have a callback, each below its own original parent. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, (g,d,D) ∈ profiles → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

private theorem free_false {b : ℕ} (free : Free b) : charged b=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨c,hc,h⟩ := List.any_eq_true.mp yes
  exact free c hc (of_decide_eq_true (by simpa using h))

private theorem parameters {b : ℕ} (pb : 0<b) (adm : b%9=1) (free : Free b) :
    ∃ d u g v, TriplingFiniteUpperParameters b d u g v := by
  obtain ⟨d,u,eqb,ou⟩ := adaptive_exists_odd_part b pb
  have hd : d≤6 := by
    by_contra! high
    have off := free_false free
    have hmul : 128∣b := eqb ▸ ((Nat.pow_dvd_pow 2 (show 7≤d by omega)).trans (dvd_mul_right _ _))
    have highCharge := high_charged ((by decide : 32 ∣ 128).trans hmul) adm
    simp [off] at highCharge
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

private theorem free_parent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : ℕ} (pb : 0<b) (adm : b%9=1) (free : Free b)
    (below : TriplingAgreementBelowWith rank P b) : P b ↔ P (9*b-1) := by
  obtain ⟨d,u,g,v,pr⟩ := parameters pb adm free
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at adm free below
  exact low d _ g u v ((free_iff_profile (Nat.odd_iff.mp pr.odd_u) (Nat.odd_iff.mp pr.odd_v) adm pr.halving_ge
    (finiteUpper_phase_cases d u) pr.upper).mp (free_false free)) free adm pr.odd_u pr.odd_v pr.upper below

/-- The ten physical callbacks imply every admitted comparison. -/
theorem agreement {P : ℕ → Prop} (cert : Certified) (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) := by
  obtain ⟨t,passed⟩ := cert
  exact TriplingChargedClassRank.agreement_of passed hp
    (fun _ pb hb hf hbelow => free_parent hp low pb hb hf hbelow) pos adm

/-- Once the interval is repaired, only the ten original-rank comparisons remain. -/
theorem collatz (cert : Certified) (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  obtain ⟨t,passed⟩ := cert
  exact TriplingChargedClassRank.collatz_of passed
    (fun _ pb hb hf hbelow => free_parent hp low pb hb hf hbelow) n pos


open private iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- A single global certificate supplies the interval at the original Below. -/
theorem interval (cert : Certified) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith rank P B)
    (pos : 0<n) (fee : 38*n<rank B) : P n ↔ P 1 := by
  obtain ⟨t,ht⟩ := cert
  exact TriplingChargedClassRank.interval_of ht hp
    (TriplingChargedClassRank.prices marks) below pos fee

theorem charged_parent (cert : Certified) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (pos : 0<B)
    (heavy : ¬Free B) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (9*B-1) :=
  TriplingLowClockRank.charged hp pos
    (TriplingChargedClassRank.rank_charged heavy).ge
    (fun _ pn fee => interval cert hp below pn fee)

/-- Every physical index outside the exact ten is charged at this ONE rank. -/
theorem outside_charged {d D g u v : ℕ} (outside : (g,d,D)∉profiles)
    (ou : Odd u) (ov : Odd v) (adm : (2^d*u)%9=1) (hg : 2≤g)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) : ¬Free (2^d*u) := by
  intro hf
  exact outside ((TriplingTenPhysicalCoordinates.free_iff_profile
    (Nat.odd_iff.mp ou) (Nat.odd_iff.mp ov) adm hg phase shape).mp (free_false hf))

/-- All cofactors and all depths; no enlarged-parent induction is used. -/
theorem outside_profiles (cert : Certified) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {d D g u v : ℕ}
    (outside : (g,d,D)∉profiles) (ou : Odd u) (ov : Odd v)
    (adm : (2^d*u)%9=1) (hg : 2≤g) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith rank P (2^d*u)) : P u ↔ P v := by
  have left := iter_label hp (shortcutFork_halvings d u)
  have right := triplingUpperHalving_upperLabel hp ou.pos hg phase shape
  have paid := charged_parent cert hp (Nat.mul_pos (Nat.two_pow_pos d) ou.pos)
    (outside_charged outside ou ov adm hg phase shape) below
  exact left.symm.trans (paid.trans right)

def newlyClosed : List (ℕ × ℕ × ℕ) := [(2,4,6),(2,4,7),(3,2,4),(3,3,5)]

private theorem new_table : newlyClosed.all (fun row =>
    decide (2≤row.1 ∧ (row.2.2=row.2.1+2 ∨ row.2.2=row.2.1+3) ∧ row∉profiles))=true := by
  decide +kernel

/-- The FOUR entire original physical profiles at the same original budget. -/
theorem four_profiles (cert : Certified) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {d D g u v : ℕ}
    (which : (g,d,D)∈newlyClosed) (ou : Odd u) (ov : Odd v)
    (adm : (2^d*u)%9=1) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith rank P (2^d*u)) : P u ↔ P v := by
  obtain ⟨hg,phase,outside⟩ := of_decide_eq_true (List.all_eq_true.mp new_table _ which)
  exact outside_profiles cert hp outside ou ov adm hg phase shape below

private theorem small_table : profiles.all (fun row => decide (row.1≤3 ∧ row.2.1≤3))=true := by
  decide +kernel

/-- Retention of EVERY previously closed clock g>=4 at the new rank. -/
theorem retains_all_high_clocks (cert : Certified) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {d D g u v : ℕ}
    (high : 4≤g) (ou : Odd u) (ov : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith rank P (2^d*u)) : P u ↔ P v := by
  have outside : (g,d,D)∉profiles := by
    intro hm
    have ht : g≤3 ∧ d≤3 := of_decide_eq_true (List.all_eq_true.mp small_table _ hm)
    omega
  exact outside_profiles cert hp outside ou ov adm (by omega) phase shape below

/-- Retention at every physical depth at least four, without an upper depth cap. -/
theorem retains_all_high_depths (cert : Certified) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {d D g u v : ℕ}
    (high : 4≤d) (ou : Odd u) (ov : Odd v) (adm : (2^d*u)%9=1)
    (hg : 2≤g) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith rank P (2^d*u)) : P u ↔ P v := by
  have outside : (g,d,D)∉profiles := by
    intro hm
    have ht : g≤3 ∧ d≤3 := of_decide_eq_true (List.all_eq_true.mp small_table _ hm)
    omega
  exact outside_profiles cert hp outside ou ov adm hg phase shape below


#print axioms outside_profiles
#print axioms four_profiles
#print axioms retains_all_high_clocks
#print axioms retains_all_high_depths
#print axioms agreement
#print axioms collatz
end CollatzConjecture.TriplingTenPhysicalCoordinates



/-!
Class-refinement transport for an ALREADY checked original-budget cover.
Christian Kudeba / GPT-6.1-Sol, Principia part lean-8b0afb98db0f.
The affine machine, tower fork, class rank and their soundness are the
existing authors' work. The M10/M9 masks below are Sven Ullrich's exact
eb07b539 / 43e668ea packets. All original proof credits are retained.

This module proves no numerical interval certificate: it transports any
one accepted stronger certificate to a weaker class list, with the SAME
tree, factor, denominator, start, stride and original-parent budget.
Transport is at the checker, so the resulting interval theorem uses the
weaker rank's own Below. Rank inequality alone is not used to change Below.
A merge still requires a certificate for the union of the proposed charges.
-/
namespace CollatzConjecture.TriplingTenIndexRefinement
open TriplingAffineRoute (Form)
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (Free rank permit pay gPlain gFork gSafe)
open private stepForm follow finish from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- Each weak charge is contained in one of the strong charges. -/
def Refines (strong weak : List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ weak, ∃ b ∈ strong, b.1 ∣ c.1 ∧ c.2 % b.1 = b.2

def refinementTest (strong weak : List (ℕ × ℕ)) : Bool :=
  weak.all fun c => strong.any fun b => decide (b.1 ∣ c.1 ∧ c.2 % b.1 = b.2)

theorem refinement_sound {strong weak : List (ℕ × ℕ)}
    (h : refinementTest strong weak = true) : Refines strong weak := by
  intro c hc
  obtain ⟨b,hb,cover⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
  exact ⟨b,hb,of_decide_eq_true cover⟩

/-- Avoiding a containing congruence class avoids every subclass. -/
theorem avoids_weaken {x : Form} {m M r R : ℕ} (div : m ∣ M) (res : R%m=r)
    (h : TriplingIntervalChargedExcept.avoids x m r = true) :
    TriplingIntervalChargedExcept.avoids x M R = true := by
  simp only [TriplingIntervalChargedExcept.avoids, decide_eq_true_eq] at h ⊢
  have gd : x.2.gcd m ∣ x.2.gcd M :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans div)
  intro bad
  apply h
  rw [←res, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right x.2 m)]
  have small := congrArg (fun n => n % x.2.gcd m) bad
  simpa only [Nat.mod_mod_of_dvd _ gd] using small

theorem permit_weaken {strong weak : List (ℕ × ℕ)} (ref : Refines strong weak)
    {x : Form} (h : permit strong x = true) : permit weak x = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨b,hb,div,res⟩ := ref c hc
  exact avoids_weaken div res (List.all_eq_true.mp h b hb)

theorem free_weaken {strong weak : List (ℕ × ℕ)} (ref : Refines strong weak)
    {n : ℕ} (h : Free strong n) : Free weak n := by
  intro c hc bad
  obtain ⟨b,hb,div,res⟩ := ref c hc
  apply h b hb
  have same := congrArg (fun z => z % b.1) bad
  simpa only [Nat.mod_mod_of_dvd _ div,res] using same

/-- Rank comparison is explicit; a charged strong parent may be free weak. -/
theorem rank_le {strong weak : List (ℕ × ℕ)} (ref : Refines strong weak) (n : ℕ) :
    rank weak n ≤ rank strong n := by
  by_cases hs : Free strong n
  · exact (TriplingChargedClassRank.rank_free (free_weaken ref hs)).le.trans
      (TriplingChargedClassRank.rank_free hs).ge
  · by_cases hw : Free weak n
    · calc
        rank weak n = n := TriplingChargedClassRank.rank_free hw
        _ ≤ 152*n := by omega
        _ = rank strong n := (TriplingChargedClassRank.rank_charged hs).symm
    · exact (TriplingChargedClassRank.rank_charged hw).le.trans
        (TriplingChargedClassRank.rank_charged hs).ge

private theorem step_weaken {strong weak : Form → Bool}
    (allow : ∀ x : Form, x.1%9=1 → x.2%9=0 → strong x=true → weak x=true)
    {x y : Form} {op : ℕ}
    (h : stepForm strong x op=some y) : stepForm weak x op=some y := by
  rcases op with _|_|_|_|_|_|op
  · exact h
  · exact h
  · exact h
  · exact h
  · simp only [stepForm] at h ⊢
    split at h
    · rename_i ok
      rw [if_pos ⟨ok.1,ok.2.1,allow _ ok.1 ok.2.1 ok.2.2⟩]
      exact h
    · contradiction
  · dsimp only [stepForm] at h ⊢
    split at h
    · rename_i ok
      have admit : ((x.1+1)/9)%9=1 := by omega
      have stride : (x.2/9)%9=0 := by omega
      rw [if_pos ⟨ok.1,ok.2.1,allow _ admit stride ok.2.2⟩]
      exact h
    · contradiction
  · simp [stepForm] at h

private theorem follow_weaken {strong weak : Form → Bool}
    (allow : ∀ x : Form, x.1%9=1 → x.2%9=0 → strong x=true → weak x=true)
    {x y : Form} {w : List ℕ}
    (h : follow strong x w=some y) : follow weak x w=some y := by
  induction w generalizing x with
  | nil => exact h
  | cons op rest ih =>
    cases eq : stepForm strong x op with
    | none => simp [follow,eq] at h
    | some z =>
      have paid := step_weaken allow eq
      simp only [follow,eq,Option.bind_some] at h
      simpa only [follow,paid,Option.bind_some] using (ih (x:=z) h)

private theorem finish_weaken {strong weak : Form → Bool}
    (allow : ∀ x : Form, x.1%9=1 → x.2%9=0 → strong x=true → weak x=true)
    {x : Form} {w : List ℕ}
    {A S den : ℕ} (h : finish A S den (follow strong x w)=true) :
    finish A S den (follow weak x w)=true := by
  cases eq : follow strong x w with
  | none => simp [eq,finish] at h
  | some y =>
    rw [follow_weaken allow eq]
    simpa only [eq] using h

/-- Only admitted gate forms matter, allowing CRT-normalized class lists. -/
def GatePermits (strong weak : List (ℕ × ℕ)) : Prop :=
  ∀ x : Form, x.1%9=1 → x.2%9=0 → permit strong x=true → permit weak x=true

private theorem pay_weaken {strong weak : List (ℕ × ℕ)} (allow : GatePermits strong weak)
    (A S : ℕ) (x : Form) (admit : x.1%9=1) (stride : x.2%9=0)
    (h : pay strong A S x=true) : pay weak A S x=true := by
  obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨allow x admit stride hp,hs⟩

private theorem plain_weaken {strong weak : List (ℕ × ℕ)} (allow : GatePermits strong weak)
    {a s F den : ℕ} {w : List ℕ} (h : gPlain strong a s F den w=true) :
    gPlain weak a s F den w=true :=
  finish_weaken (pay_weaken allow (F*a) (F*s)) h

private theorem fork_weaken {strong weak : List (ℕ × ℕ)} (allow : GatePermits strong weak)
    {a s F den : ℕ} {pre left right : List ℕ}
    (h : gFork strong a s F den pre left right=true) :
    gFork weak a s F den pre left right=true := by
  dsimp only [gFork] at h ⊢
  cases eq : follow (pay strong (F*a) (F*s)) (a,s) pre with
  | none => simp [eq] at h
  | some x =>
    have same := follow_weaken (pay_weaken allow (F*a) (F*s)) eq
    simp only [eq,Bool.and_eq_true] at h
    simp only [same,Bool.and_eq_true]
    exact ⟨⟨h.1.1,finish_weaken (pay_weaken allow (F*a) (F*s)) h.1.2⟩,
      finish_weaken (pay_weaken allow (F*a) (F*s)) h.2⟩

/-- Transport the SAME tree using only prices of the actual admissible gate forms. -/
theorem cover_of_admitted_permit {strong weak : List (ℕ × ℕ)}
    (allow : GatePermits strong weak)
    {F den : ℕ} (t : NCover) {a s : ℕ} (h : gSafe strong F den t a s=true) :
    gSafe weak F den t a s=true := by
  induction t generalizing a s with
  | word w => exact plain_weaken allow h
  | fork pre left right => exact fork_weaken allow h
  | two left right hl hr =>
    simp only [gSafe,Bool.and_eq_true] at h ⊢
    exact ⟨hl (a:=a) (s:=2*s) h.1,hr (a:=a+s) (s:=2*s) h.2⟩
  | three left middle right hl hm hr =>
    simp only [gSafe,Bool.and_eq_true] at h ⊢
    exact ⟨⟨hl (a:=a) (s:=3*s) h.1.1,hm (a:=a+s) (s:=3*s) h.1.2⟩,
      hr (a:=a+2*s) (s:=3*s) h.2⟩

/-- A finite residue-containment test suffices for the all-tree transport. -/
theorem cover_weaken {strong weak : List (ℕ × ℕ)} (ref : Refines strong weak)
    {F den : ℕ} (t : NCover) {a s : ℕ} (h : gSafe strong F den t a s=true) :
    gSafe weak F den t a s=true :=
  cover_of_admitted_permit (fun _ _ _ hp => permit_weaken ref hp) t h

def tenMarks : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),
   (576,136),(576,172),(576,280)]

def nineMarks : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),
   (288,136),(576,172),(576,280)]

theorem nine_refines_ten : Refines nineMarks tenMarks :=
  refinement_sound (by decide +kernel)

/-- Reuse a genuine M9 kernel certificate directly for the assigned M10 target. -/
theorem nine_to_ten {t : NCover} (h : gSafe nineMarks 38 38 t 2 1=true) :
    gSafe tenMarks 38 38 t 2 1=true := cover_weaken nine_refines_ten t h

theorem nine_exists_to_ten
    (h : ∃t : NCover, gSafe nineMarks 38 38 t 2 1=true) :
    ∃t : NCover, gSafe tenMarks 38 38 t 2 1=true := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,nine_to_ten ht⟩

#print axioms avoids_weaken
#print axioms cover_of_admitted_permit
#print axioms cover_weaken
#print axioms nine_exists_to_ten
end CollatzConjecture.TriplingTenIndexRefinement
