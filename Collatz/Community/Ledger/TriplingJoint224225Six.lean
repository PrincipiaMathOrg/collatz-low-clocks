import Collatz.Community.Ledger.TriplingJoint224225Seven

/-! Exact six-profile interface extending Sven Ullrich's landed Seven classifier.
The new list's 38-interval certificate is an explicit hypothesis throughout.
This file supplies no numerical certificate and claims no unconditional closure.
All comparisons use the new ordinary rank and Below at their own parent. -/

namespace CollatzConjecture.TriplingJoint224225Six
open TriplingLowClockTree (NCover)
set_option maxHeartbeats 1000000
open private parameters from Collatz.Community.Ledger.TriplingClockTwoNineReduction
open private finiteUpper_phase_cases from Collatz.Ledger.TriplingFiniteUpperComplement

def marks : List (ℕ × ℕ) := TriplingJoint224225Seven.marks ++ [(576,460)]

def profiles : List (ℕ × ℕ × ℕ) :=
  [(2,1,3),(2,1,4),(2,3,5),(3,0,3),(3,1,3),(3,1,4)]

abbrev Free := TriplingChargedClassRank.Free marks
abbrev rank := TriplingChargedClassRank.rank marks

theorem profile_count : profiles.length=6 := by decide

theorem profiles_subset {g d D : ℕ} (h : (g,d,D)∈profiles) :
    (g,d,D)∈TriplingJoint224225Seven.profiles := by
  have checked : profiles.all (fun x => decide (x∈TriplingJoint224225Seven.profiles))=true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked _ h)

theorem free_parts {b : ℕ} : Free b ↔ TriplingJoint224225Seven.Free b ∧ b%576≠460 := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
      h (576,460) (List.mem_append_right _ (by decide))⟩
  · rintro ⟨old,added⟩ c hc
    rcases List.mem_append.mp hc with oldmem | newmem
    · exact old c oldmem
    · have eq : c=(576,460) := by simpa using newmem
      subst c
      exact added

theorem previously_charged {b : ℕ} (h : ¬TriplingJoint224225Seven.Free b) : ¬Free b :=
  fun f => h (free_parts.mp f).1

/-- Earlier charged parents retain exactly their ordinary price. This does not
transfer Below to a different rank at newly charged helpers. -/
theorem retained_parent_rank {b : ℕ} (h : ¬TriplingJoint224225Seven.Free b) :
    rank b=TriplingJoint224225Seven.rank b := by
  exact (TriplingChargedClassRank.rank_charged (previously_charged h)).trans
    (TriplingChargedClassRank.rank_charged h).symm

private theorem residue_table {g d D : ℕ} (h : (g,d,D) ∈ TriplingJoint224225Seven.profiles) :
    (g=2 ∨ g=3) ∧ (2^(g+1) ∣ 576) ∧ ∀ r : Fin 576,
    r.val%2=1 → (2^d*r.val)%9=1 → (3^D*r.val)%2^(g+1)=1+2^g →
    ((2^d*r.val)%576≠460 ↔ (g,d,D)∈profiles) := by
  simp only [TriplingJoint224225Seven.profiles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem free_iff_profile {d D g u v : ℕ} (ou : u%2=1) (ov : v%2=1)
    (admit : (2^d*u)%9=1) (hg : 2≤g) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) : Free (2^d*u) ↔ (g,d,D)∈profiles := by
  have nine := TriplingJoint224225Seven.free_iff_profile ou ov admit hg phase shape
  have test (old : (g,d,D)∈TriplingJoint224225Seven.profiles) :
      (2^d*u)%576≠460 ↔ (g,d,D)∈profiles := by
    obtain ⟨clocks,dvd,check⟩ := residue_table old
    have residue : (3^D*u)%2^(g+1)=1+2^g := by
      rcases clocks with rfl|rfl <;> norm_num at shape ⊢ <;> omega
    have sub (k m : ℕ) (hm : m∣576) : (k*(u%576))%m=(k*u)%m := by
      rw [Nat.mul_mod k (u%576), Nat.mod_mod_of_dvd _ hm, ← Nat.mul_mod]
    have hr := check ⟨u%576,Nat.mod_lt _ (by decide)⟩
      (by simpa [Nat.mod_mod_of_dvd _ (by decide : 2∣576)] using ou)
      (by simpa [sub _ _ (by decide : 9∣576)] using admit)
      (by simpa [sub _ _ dvd] using residue)
    simpa [sub _ _ (dvd_refl 576)] using hr
  rw [free_parts]
  constructor
  · rintro ⟨old,h⟩
    exact (test (nine.mp old)).mp h
  · intro mem
    have subset : profiles.all (fun i => decide (i ∈ TriplingJoint224225Seven.profiles))=true := by decide +kernel
    have old := of_decide_eq_true (List.all_eq_true.mp subset _ mem)
    exact ⟨nine.mpr old,(test old).mpr mem⟩

/-- The added class is precisely the entire physical (3;2,5) row. -/
theorem clock_three_two_five_charged {u v : ℕ} (ou : u%2=1) (ov : v%2=1)
    (admit : (4*u)%9=1) (shape : 243*u=1+8*v) : ¬Free (4*u) := by
  have classified := free_iff_profile (d:=2) (D:=5) (g:=3) ou ov admit
    (by decide) (by decide) shape
  intro h
  have impossible : (3,2,5)∈profiles := classified.mp h
  norm_num [profiles] at impossible

def Certified : Prop := ∃ t : NCover, TriplingChargedClassRank.gSafe marks 38 38 t 2 1=true

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, (g,d,D)∈profiles → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v → TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

private theorem free_parent {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : ℕ} (pb : 0<b) (adm : b%9=1) (hf : Free b)
    (below : TriplingAgreementBelowWith rank P b) : P b ↔ P (9*b-1) := by
  obtain ⟨d,u,g,v,pr⟩ := parameters pb adm (TriplingJoint224225Seven.free_parts.mp (free_parts.mp hf).1).1
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at hf adm below
  exact low d _ g u v ((free_iff_profile (Nat.odd_iff.mp pr.odd_u) (Nat.odd_iff.mp pr.odd_v)
    adm pr.halving_ge (finiteUpper_phase_cases d u) pr.upper).mp hf) hf adm pr.odd_u pr.odd_v pr.upper below

theorem excluded_physical {P : ℕ→Prop} (cert : Certified) (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B d u g v : ℕ} (pr : TriplingFiniteUpperParameters B d u g v) (adm : B%9=1)
    (out : (g,d,triplingFiniteUpperPhase d u)∉profiles)
    (below : TriplingAgreementBelowWith rank P B) : P u ↔ P v := by
  have nc : ¬Free B := by
    intro f
    rw [pr.base] at f adm
    exact out ((free_iff_profile (Nat.odd_iff.mp pr.odd_u) (Nat.odd_iff.mp pr.odd_v)
      adm pr.halving_ge (finiteUpper_phase_cases d u) pr.upper).mp f)
  obtain ⟨t,ok⟩ := cert
  apply (triplingFiniteUpper_comparison hp pr).mp
  exact TriplingLowClockRank.charged hp (pr.base ▸ Nat.mul_pos (Nat.pow_pos (by decide)) pr.odd_u.pos)
    (TriplingChargedClassRank.rank_charged nc).ge (fun _ pos fee =>
      TriplingChargedClassRank.interval_of ok hp (TriplingChargedClassRank.prices marks) below pos fee)

/-- Every profile excluded by Seven remains closed at this ordinary successor
rank, conditional on the successor's own certificate and original Below. -/
theorem retained_physical {P : ℕ→Prop} (cert : Certified) (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B d u g v : ℕ} (pr : TriplingFiniteUpperParameters B d u g v) (adm : B%9=1)
    (out : (g,d,triplingFiniteUpperPhase d u)∉TriplingJoint224225Seven.profiles)
    (below : TriplingAgreementBelowWith rank P B) : P u ↔ P v :=
  excluded_physical cert hp pr adm (fun h => out (profiles_subset h)) below

/-- Charged-parent retention uses the new interval directly, without importing
an old-rank Below hypothesis. -/
theorem retained_charged_parent {P : ℕ→Prop} (cert : Certified)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (pos : 0<B)
    (old : ¬TriplingJoint224225Seven.Free B)
    (below : TriplingAgreementBelowWith rank P B) : P B ↔ P (9*B-1) := by
  obtain ⟨t,ok⟩ := cert
  exact TriplingLowClockRank.charged hp pos
    (TriplingChargedClassRank.rank_charged (previously_charged old)).ge (fun _ positive fee =>
      TriplingChargedClassRank.interval_of ok hp (TriplingChargedClassRank.prices marks)
        below positive fee)

theorem agreement_of_certificate_and_six {P : ℕ→Prop} (cert : Certified) (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) := by
  obtain ⟨t,ok⟩ := cert
  exact TriplingChargedClassRank.agreement_of ok hp
    (fun _ pb hb hf below => free_parent hp low pb hb hf below) pos adm

theorem reachesOne_of_certificate_and_six (cert : Certified) (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  obtain ⟨t,ok⟩ := cert
  exact TriplingChargedClassRank.collatz_of ok (fun _ pb hb hf below =>
    free_parent (fun x => by rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
                             exact (shortcutReachesOne_step_iff x).symm) low pb hb hf below) n pos

#print axioms profile_count
#print axioms previously_charged
#print axioms free_iff_profile
#print axioms clock_three_two_five_charged
#print axioms retained_parent_rank
#print axioms retained_charged_parent
#print axioms retained_physical
#print axioms agreement_of_certificate_and_six
#print axioms reachesOne_of_certificate_and_six
end CollatzConjecture.TriplingJoint224225Six
