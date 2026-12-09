import Collatz.Ledger.MixedResiduesMore

/-! The actual pointwise input of the written P-minimal late-image proof.
The source family/census is kolpakovalexander's. This source-floor argument
is GPT-6.1-Sol's finite-cover adaptation of the absolute-source late-image
method in Weaver, Paper177/v1. It does not assert the full density theorem
or the finite census. No global Collatz obligation is closed here. -/
namespace CollatzConjecture.PMinimalSourceFloor
open Function
set_option autoImplicit false
set_option maxHeartbeats 200000

def InP (v : ℕ) : Prop := 0<v ∧ v%27=20
def PAncestor (z s : ℕ) : Prop := InP s ∧ ∃ h, shortcutStep^[h] s=z

theorem finite_cover : ∀ r : Fin 27, r.val%3≠0 →
    ∃ a : Fin 18, (2^a.val*r.val)%27=20 := by decide +kernel

theorem unit_doubling_cover (v : ℕ) (hu : v%3≠0) :
    ∃ a≤17, (2^a*v)%27=20 := by
  let r : Fin 27 := ⟨v%27,Nat.mod_lt _ (by decide)⟩
  have hr : r.val%3≠0 := by
    simpa [r,Nat.mod_mod_of_dvd _ (by decide : 3∣27)] using hu
  obtain ⟨a,ha⟩ := finite_cover r hr
  refine ⟨a.val,by omega,?_⟩
  simpa only [r,Nat.mul_mod,Nat.mod_mod] using ha

theorem shortcut_unit (v : ℕ) (hu : v%3≠0) : shortcutStep v%3≠0 := by
  unfold shortcutStep
  split_ifs with he
  · have hs : 2*(v/2)=v := Nat.mul_div_cancel' (even_iff_two_dvd.mp he)
    intro hz
    have hd : 3∣v/2 := Nat.dvd_of_mod_eq_zero hz
    have : 3∣v := hs ▸ dvd_mul_of_dvd_right hd 2
    exact hu (Nat.mod_eq_zero_of_dvd this)
  · have ho := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    have hs : 2*((3*v+1)/2)=3*v+1 := by omega
    intro hz
    have hd : 3∣(3*v+1)/2 := Nat.dvd_of_mod_eq_zero hz
    have hm : 3∣3*v+1 := hs ▸ dvd_mul_of_dvd_right hd 2
    have hh := Nat.mod_eq_zero_of_dvd hm
    omega

theorem shortcut_iterate_unit (v : ℕ) (hu : v%3≠0) (i : ℕ) :
    shortcutStep^[i] v%3≠0 := by
  induction i with
  | zero => exact hu
  | succ i ih =>
      simpa only [iterate_succ_apply'] using shortcut_unit _ ih

theorem doubling_ancestor (a v : ℕ) : shortcutStep^[a] (2^a*v)=v := by
  have hz : ∀ a, shortcutStep^[a] 0=0 := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => simp [iterate_succ_apply',ih,shortcutStep]
  have hs : ∀ a, shortcutSlope a 0=1 := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => simpa [shortcutSlope,shortcutStep] using ih
  simpa [hz,hs] using shortcutIterate_add_pow a 0 v

/-- Every actual path from a least P-ancestor stays above s/2^17.
The exact Nat form avoids any rounding convention for that quotient. -/
theorem least_source_floor (z s h : ℕ) (hs : InP s)
    (hhit : shortcutStep^[h] s=z)
    (hmin : ∀ b, PAncestor z b → s≤b) :
    ∀ i≤h, s≤2^17*shortcutStep^[i] s := by
  intro i hi
  have hu : s%3≠0 := by
    have hm : (s%27)%3=s%3 := Nat.mod_mod_of_dvd s (by decide : 3∣27)
    rw [hs.2] at hm
    omega
  let v := shortcutStep^[i] s
  have hvu : v%3≠0 := shortcut_iterate_unit s hu i
  have hv : 0<v := by
    by_contra hn
    have hz : v=0 := by omega
    exact hvu (by simp [hz])
  obtain ⟨a,ha,hap⟩ := unit_doubling_cover v hvu
  have hp : PAncestor z (2^a*v) := by
    refine ⟨⟨by positivity,hap⟩,h-i+a,?_⟩
    rw [iterate_add_apply,doubling_ancestor]
    change shortcutStep^[h-i] (shortcutStep^[i] s)=z
    rw [←iterate_add_apply,Nat.sub_add_cancel hi]
    exact hhit
  have hb := hmin _ hp
  have hpow : (2:ℕ)^a≤2^17 := pow_le_pow_right' (by decide) ha
  exact hb.trans (Nat.mul_le_mul_right v hpow)

/-- A least source exists for EVERY target with a P-ancestor: its minimality
is not an additional distribution/convergence premise. -/
theorem exists_least_source (z : ℕ) (hex : ∃ s, PAncestor z s) :
    ∃ s, PAncestor z s ∧ ∀ b, PAncestor z b → s≤b := by
  classical
  exact ⟨Nat.find hex,Nat.find_spec hex,fun b hb => Nat.find_min' hex hb⟩

#print axioms unit_doubling_cover
#print axioms doubling_ancestor
#print axioms least_source_floor
#print axioms exists_least_source
end CollatzConjecture.PMinimalSourceFloor
