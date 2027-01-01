import Collatz.Ledger.CatalanDimerPartner
import Collatz.Ledger.PowerSixTriple

/-!
# One directed odd-neighbour comparison at a first failure

Use the same input for the first-visit result in CatalanDimerPartner and
a failure of the implication from 24t+5 to 24t+7.  The witness also works
at an ordinary minimum.  Every call below has just one comparison, with
ordinary orbit identities on both sides.  The implication is open.

Paper and direct clocks on Principia, n-c450b99a16.
-/
namespace CollatzConjecture.CatalanNeighborWitness

open PowerPairTransfer (Inv)
open PowerSixBand (First)
open CatalanDimerPartner (price Bad Least)
open ThreeHeightSixGateCertificates (Form value endpoint)
open private label endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Function

set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

variable {P : ℕ → Prop} {m w : ℕ}

/-- The two orders pay the same endpoint on each row. -/
structure Minimum (P : ℕ → Prop) (m : ℕ) : Prop where
  high : 1 < m
  miss : ¬ P m
  early : ∀ y, 0 < y → y < m → price y < price m → P y

def Address (m w : ℕ) : Prop :=
  (m%12=3 ∧ 4*w=m+1) ∨ (m%24=7 ∧ 8*w=m+1) ∨
  (∃ t, m=192*t+91 ∧ w=27*t+13) ∨
  (∃ t, m=1536*t+763 ∧ w=243*t+121) ∨
  (∃ t, m=9216*t+3067 ∧ w=98304*t+32731) ∨
  (∃ t, m=9216*t+6139 ∧ w=196608*t+131002)

structure Loss (P : ℕ → Prop) (m w : ℕ) : Prop where
  address : Address m w
  unit : w%3=1
  lower : P (8*w-3)
  upper : ¬ P (8*w-1)

theorem prices (a : Address m w) :
    3*w ≤ 64*m+110 ∧ (4*w ≤ m+1 ∨ m%9216=3067 ∨ m%9216=6139) := by
  rcases a with h|h|⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩ <;> omega

private theorem join (inv : Inv P) (a b : Form) (i j : ℕ)
    (h : 2^i ∣ a.slope ∧ 2^j ∣ b.slope ∧ endpoint a i = endpoint b j) (t : ℕ) :
    P (value a t) ↔ P (value b t) := by
  have x := label inv i (value a t)
  have y := label inv j (value b t)
  rw [endpoint_value a i t h.1, h.2.2] at x
  rw [endpoint_value b j t h.2.1] at y
  exact x.trans y.symm

theorem minimum_shape (inv : Inv P) (h : Minimum P m) : m%12=3 ∨ m%12=7 := by
  have big := h.high
  have odd : m%2=1 := by
    by_contra q
    have a := h.early (m/2) (by omega) (by omega) (by unfold price; split_ifs <;> omega)
    apply h.miss
    rw [show m=2*(m/2) by omega]
    exact (PowerBoundaryQuartet.halves inv _).mpr a
  have k : m%4=3 := by
    by_contra q
    have a := h.early ((3*m+1)/4) (by omega) (by omega)
      (by unfold price; split_ifs <;> omega)
    exact h.miss ((PowerSixShort.turn inv (y:=2*((3*m+1)/4)) odd (by omega)).mpr
      ((PowerBoundaryQuartet.halves inv _).mpr a))
  have f : m%3 ≠ 2 := by
    intro q
    have a := h.early ((2*m-1)/3) (by omega) (by omega)
      (by unfold price; split_ifs <;> omega)
    exact h.miss ((PowerSixShort.turn inv (x:=(2*m-1)/3) (y:=m)
      (by omega) (by omega)).mp a)
  omega

private theorem multiple (inv : Inv P) (t : ℕ) (h : Minimum P (12*t+3)) :
    ∃ w, Loss P (12*t+3) w := by
  have f : First P (12*t+3) :=
    ⟨h.high, h.miss, fun y p l => h.early y p l (by unfold price; split_ifs <;> omega)⟩
  refine ⟨3*t+1, .inl ⟨by omega, by omega⟩, by omega, ?_, ?_⟩
  · have a := join inv ⟨5,24⟩ ⟨2,9⟩ 3 0 (by decide +kernel) t
    simp only [value] at a
    rw [show 8*(3*t+1)-3=5+24*t by omega]
    exact a.mpr (f.earlier _ (by omega) (by omega))
  rw [show 8*(3*t+1)-1=2*(12*t+3)+1 by omega]
  exact PowerSixTriple.double_bad inv f

private theorem row7 (t : ℕ) (h : Minimum P (24*t+7)) :
    ∃ w, Loss P (24*t+7) w := by
  have yes := h.early (5+24*t) (by omega) (by omega)
    (by unfold price; split_ifs <;> omega)
  have no : ¬P (7+24*t) := by rw [show 7+24*t=24*t+7 by omega]; exact h.miss
  refine ⟨3*t+1, Or.inr (Or.inl ⟨by omega, by omega⟩), by omega, ?_, ?_⟩
  · rw [show 8*(3*t+1)-3=5+24*t by omega]
    exact yes
  rw [show 8*(3*t+1)-1=7+24*t by omega]
  exact no

private theorem row19 (inv : Inv P) (t : ℕ) (h : Minimum P (48*t+19)) :
    ∃ w, Loss P (48*t+19) w := by
  have yes := h.early (11+27*t) (by omega) (by omega)
    (by unfold price; split_ifs <;> omega)
  have no : ¬P (19+48*t) := by rw [show 19+48*t=48*t+19 by omega]; exact h.miss
  have a := join inv ⟨19,48⟩ ⟨11,27⟩ 4 0 (by decide +kernel) t
  simp only [value] at a
  exact False.elim (no (a.mpr yes))

private theorem row43 (inv : Inv P) (t : ℕ) (h : Minimum P (96*t+43)) :
    ∃ w, Loss P (96*t+43) w := by
  have yes := h.early (37+81*t) (by omega) (by omega)
    (by unfold price; split_ifs <;> omega)
  have no : ¬P (43+96*t) := by rw [show 43+96*t=96*t+43 by omega]; exact h.miss
  have a := join inv ⟨43,96⟩ ⟨37,81⟩ 5 0 (by decide +kernel) t
  simp only [value] at a
  exact False.elim (no (a.mpr yes))

private theorem row91 (inv : Inv P) (t : ℕ) (h : Minimum P (192*t+91)) :
    ∃ w, Loss P (192*t+91) w := by
  have yes := h.early (67+144*t) (by omega) (by omega)
    (by unfold price; split_ifs <;> omega)
  have no : ¬P (91+192*t) := by rw [show 91+192*t=192*t+91 by omega]; exact h.miss
  have a := join inv ⟨91,192⟩ ⟨103,216⟩ 3 0 (by decide +kernel) t
  simp only [value] at a
  have b := join inv ⟨101,216⟩ ⟨67,144⟩ 0 1 (by decide +kernel) t
  simp only [value] at b
  refine ⟨27*t+13, Or.inr (Or.inr (Or.inl ⟨t,rfl,rfl⟩)), by omega, ?_, ?_⟩
  · rw [show 8*(27*t+13)-3=101+216*t by omega]
    exact b.mpr yes
  rw [show 8*(27*t+13)-1=103+216*t by omega]
  exact fun z => no (a.mpr z)

private theorem row187 (inv : Inv P) (t : ℕ) (h : Minimum P (384*t+187)) :
    ∃ w, Loss P (384*t+187) w := by
  have yes := h.early (119+243*t) (by omega) (by omega)
    (by unfold price; split_ifs <;> omega)
  have no : ¬P (187+384*t) := by rw [show 187+384*t=384*t+187 by omega]; exact h.miss
  have a := join inv ⟨187,384⟩ ⟨119,243⟩ 7 0 (by decide +kernel) t
  simp only [value] at a
  exact False.elim (no (a.mpr yes))

private theorem row379 (inv : Inv P) (t : ℕ) (h : Minimum P (768*t+379)) :
    ∃ w, Loss P (768*t+379) w := by
  have yes := h.early (361+729*t) (by omega) (by omega)
    (by unfold price; split_ifs <;> omega)
  have no : ¬P (379+768*t) := by rw [show 379+768*t=768*t+379 by omega]; exact h.miss
  have a := join inv ⟨379,768⟩ ⟨361,729⟩ 8 0 (by decide +kernel) t
  simp only [value] at a
  exact False.elim (no (a.mpr yes))

private theorem row763 (inv : Inv P) (t : ℕ) (h : Minimum P (1536*t+763)) :
    ∃ w, Loss P (1536*t+763) w := by
  have yes := h.early (643+1296*t) (by omega) (by omega)
    (by unfold price; split_ifs <;> omega)
  have no : ¬P (763+1536*t) := by rw [show 763+1536*t=1536*t+763 by omega]; exact h.miss
  have a := join inv ⟨763,1536⟩ ⟨967,1944⟩ 6 0 (by decide +kernel) t
  simp only [value] at a
  have b := join inv ⟨965,1944⟩ ⟨643,1296⟩ 0 1 (by decide +kernel) t
  simp only [value] at b
  refine ⟨243*t+121, Or.inr (Or.inr (Or.inr (Or.inl ⟨t,rfl,rfl⟩))), by omega, ?_, ?_⟩
  · rw [show 8*(243*t+121)-3=965+1944*t by omega]
    exact b.mpr yes
  rw [show 8*(243*t+121)-1=967+1944*t by omega]
  exact fun z => no (a.mpr z)

private theorem row1531 (inv : Inv P) (t : ℕ) (h : Minimum P (3072*t+1531)) :
    ∃ w, Loss P (3072*t+1531) w := by
  have yes := h.early (1091+2187*t) (by omega) (by omega)
    (by unfold price; split_ifs <;> omega)
  have no : ¬P (1531+3072*t) := by rw [show 1531+3072*t=3072*t+1531 by omega]; exact h.miss
  have a := join inv ⟨1531,3072⟩ ⟨1091,2187⟩ 10 0 (by decide +kernel) t
  simp only [value] at a
  exact False.elim (no (a.mpr yes))

private theorem row3067 (inv : Inv P) (t : ℕ) (h : Minimum P (9216*t+3067)) :
    ∃ w, Loss P (9216*t+3067) w := by
  have yes := h.early (2727+8192*t) (by omega) (by omega)
    (by unfold price; split_ifs <;> omega)
  have no : ¬P (3067+9216*t) := by rw [show 3067+9216*t=9216*t+3067 by omega]; exact h.miss
  have a := join inv ⟨3067,9216⟩ ⟨261847,786432⟩ 10 18 (by decide +kernel) t
  simp only [value] at a
  have b := join inv ⟨261845,786432⟩ ⟨2727,8192⟩ 7 2 (by decide +kernel) t
  simp only [value] at b
  refine ⟨98304*t+32731, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,rfl,rfl⟩)))), by omega, ?_, ?_⟩
  · rw [show 8*(98304*t+32731)-3=261845+786432*t by omega]
    exact b.mpr yes
  rw [show 8*(98304*t+32731)-1=261847+786432*t by omega]
  exact fun z => no (a.mpr z)

private theorem row6139 (inv : Inv P) (t : ℕ) (h : Minimum P (9216*t+6139)) :
    ∃ w, Loss P (9216*t+6139) w := by
  have yes := h.early (3886+5832*t) (by omega) (by omega)
    (by unfold price; split_ifs <;> omega)
  have no : ¬P (6139+9216*t) := by rw [show 6139+9216*t=9216*t+6139 by omega]; exact h.miss
  have a := join inv ⟨6139,9216⟩ ⟨1048015,1572864⟩ 10 19 (by decide +kernel) t
  simp only [value] at a
  have b := join inv ⟨1048013,1572864⟩ ⟨3886,5832⟩ 16 0 (by decide +kernel) t
  simp only [value] at b
  refine ⟨196608*t+131002, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨t,rfl,rfl⟩))))), by omega, ?_, ?_⟩
  · rw [show 8*(196608*t+131002)-3=1048013+1572864*t by omega]
    exact b.mpr yes
  rw [show 8*(196608*t+131002)-1=1048015+1572864*t by omega]
  exact fun z => no (a.mpr z)

private theorem row9211 (inv : Inv P) (t : ℕ) (h : Minimum P (9216*t+9211)) :
    ∃ w, Loss P (9216*t+9211) w := by
  have yes := h.early (8187+8192*t) (by omega) (by omega)
    (by unfold price; split_ifs <;> omega)
  have no : ¬P (9211+9216*t) := by rw [show 9211+9216*t=9216*t+9211 by omega]; exact h.miss
  have a := join inv ⟨9211,9216⟩ ⟨8187,8192⟩ 0 3 (by decide +kernel) t
  simp only [value] at a
  exact False.elim (no (a.mpr yes))

theorem witness (inv : Inv P) (h : Minimum P m) : ∃ w, Loss P m w := by
  rcases minimum_shape inv h with a|a
  · obtain ⟨t,rfl⟩ : ∃ t, m=12*t+3 := ⟨m/12,by omega⟩
    exact multiple inv t h
  by_cases e7 : m%24=7
  · obtain ⟨t,rfl⟩ : ∃ t, m=24*t+7 := ⟨m/24,by omega⟩
    exact row7 t h
  have keep24 : m%24=19 := by omega
  by_cases e19 : m%48=19
  · obtain ⟨t,rfl⟩ : ∃ t, m=48*t+19 := ⟨m/48,by omega⟩
    exact row19 inv t h
  have keep48 : m%48=43 := by omega
  by_cases e43 : m%96=43
  · obtain ⟨t,rfl⟩ : ∃ t, m=96*t+43 := ⟨m/96,by omega⟩
    exact row43 inv t h
  have keep96 : m%96=91 := by omega
  by_cases e91 : m%192=91
  · obtain ⟨t,rfl⟩ : ∃ t, m=192*t+91 := ⟨m/192,by omega⟩
    exact row91 inv t h
  have keep192 : m%192=187 := by omega
  by_cases e187 : m%384=187
  · obtain ⟨t,rfl⟩ : ∃ t, m=384*t+187 := ⟨m/384,by omega⟩
    exact row187 inv t h
  have keep384 : m%384=379 := by omega
  by_cases e379 : m%768=379
  · obtain ⟨t,rfl⟩ : ∃ t, m=768*t+379 := ⟨m/768,by omega⟩
    exact row379 inv t h
  have keep768 : m%768=763 := by omega
  by_cases e763 : m%1536=763
  · obtain ⟨t,rfl⟩ : ∃ t, m=1536*t+763 := ⟨m/1536,by omega⟩
    exact row763 inv t h
  have keep1536 : m%1536=1531 := by omega
  by_cases e1531 : m%3072=1531
  · obtain ⟨t,rfl⟩ : ∃ t, m=3072*t+1531 := ⟨m/3072,by omega⟩
    exact row1531 inv t h
  have keep3072 : m%3072=3067 := by omega
  by_cases e3067 : m%9216=3067
  · obtain ⟨t,rfl⟩ : ∃ t, m=9216*t+3067 := ⟨m/9216,by omega⟩
    exact row3067 inv t h
  by_cases e6139 : m%9216=6139
  · obtain ⟨t,rfl⟩ : ∃ t, m=9216*t+6139 := ⟨m/9216,by omega⟩
    exact row6139 inv t h
  obtain ⟨t,rfl⟩ : ∃ t, m=9216*t+9211 := ⟨m/9216,by omega⟩
  exact row9211 inv t h

theorem ordinary (inv : Inv P) (h : First P m) : ∃ w, Loss P m w :=
  witness inv ⟨h.high,h.missing,fun y p l _ => h.earlier y p l⟩

/-- On positive arguments this says that the selected type of failure is absent. -/
def Safe (K : Prop → Prop) (x : ℕ) : Prop :=
  ReachesOne x ∨ ¬ K (HasBoundedOrbit x)

theorem safe_inv (K : Prop → Prop) : Inv (Safe K) := by
  intro x
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate 1 x
  change collatzStep^[i] x = shortcutStep x at hi
  rw [←hi]
  have h : HasBoundedOrbit (collatzStep^[i] x) = HasBoundedOrbit x :=
    propext (hasBoundedOrbit_iterate_iff x i)
  unfold Safe
  rw [h,reachesOne_iff_iterate]

theorem weighted {K : Prop → Prop} (h : Least K m) : Minimum (Safe K) m := by
  have nom : ¬ Safe K m := by
    rintro (yes|no)
    · exact h.1.2.1 yes
    exact no h.1.2.2
  have p := h.1.1
  refine ⟨?_,nom,?_⟩
  · by_contra! l
    exact h.1.2.1 ⟨0,show m=1 by omega⟩
  intro y pos _ lt
  by_contra n
  have yb : Bad K y := by
    refine ⟨pos, fun r => n (.inl r), ?_⟩
    by_contra g
    exact n (.inr g)
  exact (not_le.mpr lt) (h.2 _ yb)

/-- Both obstructions are at the same weighted minimum, for the same label. -/
def Joint (K : Prop → Prop) : Prop :=
  ∃ m t w : ℕ, Least K m ∧ Loss (Safe K) m w ∧
    (collatzStep^[t] m % 8 = 5 ∨ collatzStep^[t] m % 8 = 7) ∧
    ∀ j < t, collatzStep^[j] m % 8 ≠ 5 ∧ collatzStep^[j] m % 8 ≠ 7

theorem joint_iff (K : Prop → Prop) : Joint K ↔ CatalanDimerPartner.Remaining K := by
  constructor
  · rintro ⟨m,t,w,hm,_,ht,hu⟩
    exact ⟨m,t,hm,ht,hu⟩
  rintro ⟨m,t,hm,ht,hu⟩
  obtain ⟨w,l⟩ := witness (safe_inv K) (weighted hm)
  exact ⟨m,t,w,hm,l,ht,hu⟩

theorem noDivergentOrbit_iff : NoDivergentOrbit ↔ ¬ Joint (fun b => ¬ b) := by
  rw [joint_iff, CatalanDimerPartner.noDivergentOrbit_iff]

theorem noNontrivialCycle_iff : NoNontrivialCycle ↔ ¬ Joint (fun b => b) := by
  rw [joint_iff, CatalanDimerPartner.noNontrivialCycle_iff]

#print axioms prices
#print axioms minimum_shape
#print axioms witness
#print axioms ordinary
#print axioms safe_inv
#print axioms weighted
#print axioms joint_iff
#print axioms noDivergentOrbit_iff
#print axioms noNontrivialCycle_iff
end CollatzConjecture.CatalanNeighborWitness

