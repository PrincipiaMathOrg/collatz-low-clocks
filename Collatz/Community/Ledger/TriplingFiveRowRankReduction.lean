import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Collatz.Community.Ledger.TriplingClockTwoNine
import Collatz.Ledger.TriplingFiniteUpperComplement
import Collatz.Community.Ledger.TriplingChargedClassRank

namespace CollatzConjecture.TriplingFiveRowRank
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0

/-- The five profiles left free by the five-row rank. -/
def profiles : List (ℕ × ℕ × ℕ) :=
  [(2,1,3),(2,1,4),(2,3,5),(3,0,3),(3,1,3)]

/-- M9 with the four further classes that charge (2;2,4), (2;2,5), (3;1,4) and (3;2,5). -/
def marks : List (ℕ × ℕ) :=
  TriplingClockTwoNine.marks ++ [(288,244),(288,28),(288,82),(576,460)]

def charged (n : ℕ) := marks.any fun c => n % c.1 == c.2

theorem period (n : ℕ) : charged (n%1152) = charged n := by
  have div : marks.all (fun c => decide (c.1 ∣ 1152)) = true := by decide +kernel
  apply Bool.eq_iff_iff.mpr
  simp only [charged, List.any_eq_true, beq_iff_eq]
  constructor <;> rintro ⟨c,hc,h⟩ <;> refine ⟨c,hc,?_⟩
  · rwa [Nat.mod_mod_of_dvd _ (of_decide_eq_true (List.all_eq_true.mp div c hc))] at h
  · rwa [Nat.mod_mod_of_dvd _ (of_decide_eq_true (List.all_eq_true.mp div c hc))]

private theorem high_table : ∀ n : Fin 1152, n.val%32=0 → n.val%9=1 → charged n.val=true := by
  decide +kernel

private def clockClass (c : Fin 3) := if c=0 then 8 else 16
private def clockResidue (c : Fin 3) := if c=0 then 5 else if c=1 then 9 else 1

private def valid (d : Fin 5) (u : Fin 1152) (s : Fin 2) (c : Fin 3) : Prop :=
    let D := d.val+2+s.val
    u.val%2=1 → (2^d.val*u.val)%9=1 → (3^D*u.val)%clockClass c=clockResidue c →
    (charged (2^d.val*u.val) = false ↔ (2+c.val,d.val,D) ∈ profiles)
private instance (d u s c) : Decidable (valid d u s c) := by unfold valid; dsimp only; infer_instance
private theorem table : ∀ d u s c, valid d u s c := by decide +kernel

private theorem high_charged {n : ℕ} (dv : 32 ∣ n) (ha : n % 9 = 1) : charged n = true := by
  rw [← period n]
  exact high_table ⟨n%1152,Nat.mod_lt _ (by decide)⟩
    (by simp [Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 1152), Nat.mod_eq_zero_of_dvd dv])
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 1152)] using ha)

private theorem tiny {g d D : ℕ} (h : (g,d,D) ∈ profiles) : d< 5 ∧ g≤ 3 := by
  have t : profiles.all (fun row => decide (row.2.1< 5 ∧ row.1≤ 3))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp t _ h)

/-- On every physical admissible parent, the exact minimum rank charges precisely
when the physical index lies outside the five. -/
theorem free_iff_profile {d D g u v : ℕ} (oddU : u%2=1) (oddV : v%2=1)
    (admit : (2^d*u)%9=1) (hg : 2≤ g) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) : charged (2^d*u)=false ↔ (g,d,D)∈profiles := by
  by_cases hd : d< 5
  · obtain ⟨s,hs⟩ : ∃ s : Fin 2, D=d+2+s.val := by
      obtain h|h := phase
      · exact ⟨0,h⟩
      · exact ⟨1,by omega⟩
    have sub (k a m : ℕ) (hm : m ∣ 1152) : (k*(a%1152))%m = (k*a)%m := by
      rw [Nat.mul_mod k (a%1152),Nat.mod_mod_of_dvd _ hm,←Nat.mul_mod]
    have tr (c : Fin 3) (key : (3^D*u)%clockClass c = clockResidue c) :
        charged (2^d*u)=false ↔ (2+c.val,d,D)∈profiles := by
      have cm : clockClass c ∣ 1152 := by unfold clockClass; split <;> decide
      have h := table ⟨d,hd⟩ ⟨u%1152,Nat.mod_lt _ (by decide)⟩ s c
      unfold valid at h
      dsimp only at h
      rw [←hs] at h
      have hz := h (by simpa [Nat.mod_mod_of_dvd _ (by decide : 2∣1152)] using oddU)
        (by simpa [sub _ _ _ (by decide : 9 ∣ 1152)] using admit)
        (by simpa [sub _ _ _ cm] using key)
      rw [← period (2^d*(u%1152)), sub _ _ _ (dvd_refl _), period] at hz
      exact hz
    rcases (show g=2 ∨ g=3 ∨ 4≤ g by omega) with rfl|rfl|high
    · apply tr 0
      change (3^D*u)%8=5
      rw [shape]
      omega
    · apply tr 1
      change (3^D*u)%16=9
      rw [shape]
      omega
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le high
      have extra := tr 2 (by
        change (3^D*u)%16=1
        rw [shape,pow_add,show (2:ℕ)^4=16 by decide, Nat.mul_assoc]
        omega)
      have no1 : (4,d,D)∉profiles := fun h => by have := (tiny h).2; omega
      have no2 : (4+e,d,D)∉profiles := fun h => by have := (tiny h).2; omega
      simpa [no1,no2] using extra
  · have m : 32 ∣ 2^d*u := (Nat.pow_dvd_pow 2 (show 5≤ d by omega)).trans (dvd_mul_right _ _)
    rw [high_charged m admit]
    simp only [Bool.true_eq_false, false_iff]
    exact fun h => hd (tiny h).1

/-- Every competing charged set which rules out all other physical indices
contains the minimum set on every physical input. -/
theorem necessary {C : ℕ → Prop} {d D g u v : ℕ}
    (safe : ¬C (2^d*u) → (g,d,D)∈profiles)
    (oddU : u%2=1) (oddV : v%2=1) (admit : (2^d*u)%9=1) (hg : 2≤ g)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (paid : charged (2^d*u)=true) : C (2^d*u) := by
  by_contra h
  have hf := (free_iff_profile oddU oddV admit hg phase shape).mpr (safe h)
  simp [paid] at hf

open TriplingLowClockTree (NCover)
open private finiteUpper_phase_cases finiteUpper_phase_mod from Collatz.Ledger.TriplingFiniteUpperComplement

abbrev rank := TriplingChargedClassRank.rank marks
abbrev Free := TriplingChargedClassRank.Free marks

/-- The outstanding interval certificate at the strengthened rank. -/
def Certified : Prop := ∃ t : NCover, TriplingChargedClassRank.gSafe marks 38 38 t 2 1 = true

/-- Only the five listed indices have a callback, each below its own original parent. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, (g,d,D) ∈ profiles → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

private theorem free_false {b : ℕ} (free : Free b) : charged b=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨c,hc,h⟩ := List.any_eq_true.mp yes
  exact free c hc (of_decide_eq_true (by simpa using h))

private theorem parameters {b : ℕ} (pb : 0< b) (adm : b%9=1) (free : Free b) :
    ∃ d u g v, TriplingFiniteUpperParameters b d u g v := by
  obtain ⟨d,u,eqb,ou⟩ := adaptive_exists_odd_part b pb
  have hd : d≤ 6 := by
    by_contra! high
    have off := free_false free
    have hmul : 128∣b := eqb ▸ ((Nat.pow_dvd_pow 2 (show 7≤ d by omega)).trans (dvd_mul_right _ _))
    have highCharge := high_charged ((by decide : 32 ∣ 128).trans hmul) adm
    simp [off] at highCharge
  let D := triplingFiniteUpperPhase d u
  have phase : D=d+2 ∨ D=d+3 := finiteUpper_phase_cases d u
  have sz : 9≤ 3^D*u :=
    (Nat.pow_le_pow_right (by decide : 0< 3) (show 2≤ D by omega)).trans
      ((Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ ou.pos))
  obtain ⟨g,v,eqv,ov⟩ := adaptive_exists_odd_part (3^D*u-1) (by omega)
  have m4 : 3^D*u%4=1 := finiteUpper_phase_mod ou
  have div : (2:ℕ)^2∣3^D*u-1 := by omega
  have hg : 2≤ g := by
    by_contra! short
    exact (adaptive_not_dvd_of_short short ov) (eqv ▸ div)
  exact ⟨d,u,g,v,by exact ⟨by omega,eqb,ou,hg,ov,by change 3^D*u=1+2^g*v; omega⟩⟩

private theorem free_parent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : ℕ} (pb : 0< b) (adm : b%9=1) (free : Free b)
    (below : TriplingAgreementBelowWith rank P b) : P b ↔ P (9*b-1) := by
  obtain ⟨d,u,g,v,pr⟩ := parameters pb adm free
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at adm free below
  exact low d _ g u v ((free_iff_profile (Nat.odd_iff.mp pr.odd_u) (Nat.odd_iff.mp pr.odd_v) adm pr.halving_ge
    (finiteUpper_phase_cases d u) pr.upper).mp (free_false free)) free adm pr.odd_u pr.odd_v pr.upper below

/-- The five physical callbacks imply every admitted comparison. -/
theorem agreement {P : ℕ → Prop} (cert : Certified) (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Remaining P) {b : ℕ} (pos : 0< b) (adm : b%9=1) : P b ↔ P (9*b-1) := by
  obtain ⟨t,passed⟩ := cert
  exact TriplingChargedClassRank.agreement_of passed hp
    (fun _ pb hb hf hbelow => free_parent hp low pb hb hf hbelow) pos adm

/-- Once the interval is repaired, only the five original-rank comparisons remain. -/
theorem collatz (cert : Certified) (low : Remaining ReachesOne) (n : ℕ) (pos : 0< n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  obtain ⟨t,passed⟩ := cert
  exact TriplingChargedClassRank.collatz_of passed
    (fun _ pb hb hf hbelow => free_parent hp low pb hb hf hbelow) n pos

#print axioms free_iff_profile
#print axioms agreement
#print axioms collatz
end CollatzConjecture.TriplingFiveRowRank
