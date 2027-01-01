import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Exact M9 successor for whole profile(2;2,4). Sven's full nine-profile
coordinate proof is reused with credit; the extra class and finite tables
are checked anew. The enlarged interval is still a separate obligation. -/
namespace CollatzConjecture.TriplingClockTwoEight
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0

def profiles : List (ℕ × ℕ × ℕ) :=
  [(2,1,3),(2,1,4),(2,2,5),(2,3,5),
   (3,0,3),(3,1,3),(3,1,4),(3,2,5)]

def marks : List (ℕ × ℕ) :=
  [(288,244),(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280)]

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

private theorem tiny {g d D : ℕ} (h : (g,d,D) ∈ profiles) : d<5 ∧ g≤3 := by
  have t : profiles.all (fun row => decide (row.2.1<5 ∧ row.1≤3))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp t _ h)

/-- On every physical admissible parent, the exact minimum rank charges precisely
when the physical index lies outside the ten. -/
theorem free_iff_profile {d D g u v : ℕ} (oddU : u%2=1) (oddV : v%2=1)
    (admit : (2^d*u)%9=1) (hg : 2≤g) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) : charged (2^d*u)=false ↔ (g,d,D)∈profiles := by
  by_cases hd : d<5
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
    rcases (show g=2 ∨ g=3 ∨ 4≤g by omega) with rfl|rfl|high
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
  · have m : 32 ∣ 2^d*u := (Nat.pow_dvd_pow 2 (show 5≤d by omega)).trans (dvd_mul_right _ _)
    rw [high_charged m admit]
    simp only [Bool.true_eq_false, false_iff]
    exact fun h => hd (tiny h).1

/-- Every competing charged set which rules out all other physical indices
contains the minimum set on every physical input. -/
theorem necessary {C : ℕ → Prop} {d D g u v : ℕ}
    (safe : ¬C (2^d*u) → (g,d,D)∈profiles)
    (oddU : u%2=1) (oddV : v%2=1) (admit : (2^d*u)%9=1) (hg : 2≤g)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (paid : charged (2^d*u)=true) : C (2^d*u) := by
  by_contra h
  have hf := (free_iff_profile oddU oddV admit hg phase shape).mpr (safe h)
  simp [paid] at hf

#print axioms free_iff_profile
#print axioms necessary

/-- Every actual physical cofactor is covered by the new class. -/
theorem target_residue {u v : ℕ} (ov : v%2=1)
    (adm : (4*u)%9=1) (shape : 81*u=1+4*v) : (4*u)%288=244 := by
  have hu : u%8=5 := by omega
  have h72 : u%72=61 := by omega
  omega

theorem target_charged {u v : ℕ} (ov : v%2=1)
    (adm : (4*u)%9=1) (shape : 81*u=1+4*v) : charged (4*u)=true := by
  have hr := target_residue ov adm shape
  unfold charged
  apply List.any_eq_true.mpr
  exact ⟨(288,244),by simp [marks],by simpa only [beq_iff_eq] using hr⟩

/-- The proposed charge is exactly the normalized enlargement100mod144. -/
theorem normalized_class (n : ℕ) :
    n%144=100 ↔ n%288=100 ∨ n%288=244 := by omega

#print axioms target_residue
#print axioms target_charged
end CollatzConjecture.TriplingClockTwoEight
