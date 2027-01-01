import Collatz.Community.Ledger.TriplingClockTwoNineReduction

namespace CollatzConjecture.TriplingJoint224225Seven
open TriplingLowClockTree (NCover)
open private parameters free_false from Collatz.Community.Ledger.TriplingClockTwoNineReduction
open private finiteUpper_phase_cases from Collatz.Ledger.TriplingFiniteUpperComplement

def marks : List (ℕ × ℕ) := TriplingClockTwoNine.marks ++ [(288,244),(288,28)]

def profiles : List (ℕ × ℕ × ℕ) :=
  [(2,1,3),(2,1,4),(2,3,5),(3,0,3),(3,1,3),(3,1,4),(3,2,5)]

abbrev Free := TriplingChargedClassRank.Free marks
abbrev rank := TriplingChargedClassRank.rank marks

theorem free_parts {b : ℕ} : Free b ↔ TriplingClockTwoNine.Free b ∧ b%288≠244 ∧ b%288≠28 := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
      h (288,244) (List.mem_append_right _ (by decide)), h (288,28) (List.mem_append_right _ (by decide))⟩
  · rintro ⟨old,h244,h28⟩ c hc
    rcases List.mem_append.mp hc with oldmem | newmem
    · exact old c oldmem
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at newmem
      rcases newmem with rfl | rfl
      · exact h244
      · exact h28

theorem previously_charged {b : ℕ} (h : ¬TriplingClockTwoNine.Free b) : ¬Free b :=
  fun f => h (free_parts.mp f).1

private theorem residue_table {g d D : ℕ} (h : (g,d,D) ∈ TriplingClockTwoNine.profiles) :
    (g=2 ∨ g=3) ∧ (2^(g+1) ∣ 288) ∧ ∀ r : Fin 288,
    r.val%2=1 → (2^d*r.val)%9=1 → (3^D*r.val)%2^(g+1)=1+2^g →
    (((2^d*r.val)%288≠244 ∧ (2^d*r.val)%288≠28) ↔ (g,d,D)∈profiles) := by
  simp only [TriplingClockTwoNine.profiles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;> decide +kernel

private theorem old_free {b : ℕ} (h : TriplingClockTwoNine.charged b=false) : TriplingClockTwoNine.Free b := by
  intro c hc eq
  have yes : TriplingClockTwoNine.charged b=true := List.any_eq_true.mpr ⟨c,hc,by simpa using eq⟩
  simp [h] at yes

theorem free_iff_profile {d D g u v : ℕ} (ou : u%2=1) (ov : v%2=1)
    (admit : (2^d*u)%9=1) (hg : 2≤g) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) : Free (2^d*u) ↔ (g,d,D)∈profiles := by
  have nine := TriplingClockTwoNine.free_iff_profile ou ov admit hg phase shape
  have test (old : (g,d,D)∈TriplingClockTwoNine.profiles) :
      ((2^d*u)%288≠244 ∧ (2^d*u)%288≠28) ↔ (g,d,D)∈profiles := by
    obtain ⟨clocks,dvd,check⟩ := residue_table old
    have residue : (3^D*u)%2^(g+1)=1+2^g := by
      rcases clocks with rfl|rfl <;> norm_num at shape ⊢ <;> omega
    have sub (k m : ℕ) (hm : m∣288) : (k*(u%288))%m=(k*u)%m := by
      rw [Nat.mul_mod k (u%288), Nat.mod_mod_of_dvd _ hm, ← Nat.mul_mod]
    have hr := check ⟨u%288,Nat.mod_lt _ (by decide)⟩
      (by simpa [Nat.mod_mod_of_dvd _ (by decide : 2∣288)] using ou)
      (by simpa [sub _ _ (by decide : 9∣288)] using admit)
      (by simpa [sub _ _ dvd] using residue)
    simpa [sub _ _ (dvd_refl 288)] using hr
  rw [free_parts]
  constructor
  · rintro ⟨old,h⟩
    exact (test (nine.mp (free_false old))).mp h
  · intro mem
    have subset : profiles.all (fun i => decide (i ∈ TriplingClockTwoNine.profiles))=true := by decide +kernel
    have old := of_decide_eq_true (List.all_eq_true.mp subset _ mem)
    exact ⟨old_free (nine.mpr old),(test old).mpr mem⟩

def Certified : Prop := ∃ t : NCover, TriplingChargedClassRank.gSafe marks 38 38 t 2 1=true

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, (g,d,D)∈profiles → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v → TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

private theorem free_parent {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : ℕ} (pb : 0<b) (adm : b%9=1) (hf : Free b)
    (below : TriplingAgreementBelowWith rank P b) : P b ↔ P (9*b-1) := by
  obtain ⟨d,u,g,v,pr⟩ := parameters pb adm (free_parts.mp hf).1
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

/-- Both depth-two clock-two phases and every physical clock at least four,
with the very same Below hypothesis at the original positive parent. -/
theorem removed_or_high {P : ℕ→Prop} (cert : Certified) (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B d u g v : ℕ} (pr : TriplingFiniteUpperParameters B d u g v) (adm : B%9=1)
    (h : (g=2 ∧ d=2) ∨ 4≤g) (below : TriplingAgreementBelowWith rank P B) : P u ↔ P v := by
  apply excluded_physical cert hp pr adm _ below
  intro mem
  have kept : profiles.all (fun x => decide (x.1<4 ∧ (x.1≠2 ∨ x.2.1≠2)))=true := by decide +kernel
  have facts : g<4 ∧ (g≠2 ∨ d≠2) := of_decide_eq_true (List.all_eq_true.mp kept _ mem)
  omega

theorem agreement {P : ℕ→Prop} (cert : Certified) (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) := by
  obtain ⟨t,ok⟩ := cert
  exact TriplingChargedClassRank.agreement_of ok hp
    (fun _ pb hb hf below => free_parent hp low pb hb hf below) pos adm

theorem collatz (cert : Certified) (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  obtain ⟨t,ok⟩ := cert
  exact TriplingChargedClassRank.collatz_of ok (fun _ pb hb hf below =>
    free_parent (fun x => by rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
                             exact (shortcutReachesOne_step_iff x).symm) low pb hb hf below) n pos

#print axioms previously_charged
#print axioms free_iff_profile
#print axioms excluded_physical
#print axioms removed_or_high
#print axioms collatz
end CollatzConjecture.TriplingJoint224225Seven
