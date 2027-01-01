import Collatz.Community.Ledger.Row314BatchMixedPrice

namespace CollatzConjecture.Row314BatchMixedFloorBudget

open Row314BatchRetainedShield (K stock)
open Row314BatchFloorDoubling (M)
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
set_option exponentiation.threshold 60000
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

abbrev S : ℕ := 2^128*3^32000
abbrev D : ℕ := 2^6450*3^27789
abbrev F : ℕ := 2^44117*3^4012
abbrev B (q : ℕ) := S*q-10866796334
abbrev C (q : ℕ) := D*q-258780967118
abbrev E (q : ℕ) := F*q-2722724785358

private theorem on_ray {q s a r d : ℕ} (hq : 0<q) (large : a+r ≤ s) (base : d ∣ a+r)
    (step : d ∣ s) : ∃ z, s*q-a=r+d*z := by
  have bound := large.trans (Nat.le_mul_of_pos_right _ hq)
  have div := Nat.dvd_sub (dvd_mul_of_dvd_left step q) base
  obtain ⟨z,eq⟩ := div
  exact ⟨z,by omega⟩

theorem shield (q : ℕ) (hq : 0<q) : Row314TwoFamilyIndependentFootprints.Shield (B q) := by
  obtain ⟨z,eq⟩ := on_ray (s:=S) (a:=10866796334) (r:=169400530) (d:=143327232)
    hq (by decide +kernel) (by decide) (by decide +kernel)
  apply Row314CarrySixShield.direct
  unfold B
  rw [eq]
  exact Row314RepriceLower.DirectImages.ray0 z

theorem residue (q : ℕ) (hq : 0<q) : (B q)%576=82 := by
  obtain ⟨z,eq⟩ := on_ray (s:=S) (a:=10866796334) (r:=169400530) (d:=143327232)
    hq (by decide +kernel) (by decide) (by decide +kernel)
  change (S*q-10866796334)%576=82
  rw [eq]; omega

theorem donors (q : ℕ) (hq : 0<q) : Row314DirectSupport.Donors (C q) ∧ Row314DirectSupport.Donors (E q) := by
  obtain ⟨u,eq₁⟩ := on_ray (s:=D) (a:=258780967118) (r:=31129325362) (d:=19327352832)
    hq (by decide +kernel) (by decide) (by decide +kernel)
  obtain ⟨v,eq₂⟩ := on_ray (s:=F) (a:=2722724785358) (r:=524270490418) (d:=463856467968)
    hq (by decide +kernel) (by decide) (by decide +kernel)
  constructor
  · unfold C
    rw [eq₁]
    exact Row314DirectSupport.Donors.gate0 u
  · unfold E
    rw [eq₂]
    exact Row314DirectSupport.Donors.gate11 v

private theorem unit {d : ℕ} (hit : Row314DirectSupport.Donors d) :
    0<d ∧ d%9=1 ∧ stock d=d := by
  have phase : d%2304=2098 := by cases hit <;> omega
  have eqn : d=2098+2304*(d/2304) := by omega
  have ok := Row314MiddleThreeFloorCuts.direct_key (E:=fun _ => False) ThreeRow224Closed.scale
    (eqn ▸ Original54CrossedRank.h2live _) hit
  refine ⟨by omega,?_,?_⟩
  · cases hit <;> omega
  simpa only [empty_promotion] using ok

private theorem gap {p s a q : ℕ} (base : p+a<s) (hq : 0<q) : p*q<s*q-a := by
  have big := Nat.mul_lt_mul_of_pos_right base hq
  rw [Nat.add_mul] at big
  have := Nat.le_mul_of_pos_right a hq
  omega

theorem budgets (q : ℕ) (hq : 0<q) :
    0<C q ∧ C q%9=1 ∧ 0<E q ∧ E q%9=1 ∧
    K*stock (C q)<B q ∧ K*stock (E q)<B q ∧
    M*2^(max 75 (58+max 34117 47996))*q ≤ stock (C q) := by
  obtain ⟨left,right⟩ := donors q hq
  obtain ⟨cp,cm,cs⟩ := unit left
  obtain ⟨ep,em,es⟩ := unit right
  refine ⟨cp,cm,ep,em,?_,?_,?_⟩
  · rw [cs]
    exact (Nat.mul_le_mul_left K (Nat.sub_le (D*q) _)).trans_lt
      ((Nat.mul_assoc K D q) ▸ gap (p:=K*D) (s:=S) (a:=10866796334) (by decide +kernel) hq)
  · rw [es]
    exact (Nat.mul_le_mul_left K (Nat.sub_le (F*q) _)).trans_lt
      ((Nat.mul_assoc K F q) ▸ gap (p:=K*F) (s:=S) (a:=10866796334) (by decide +kernel) hq)
  · rw [cs]
    exact (gap (s:=D) (a:=258780967118) (by decide +kernel) hq).le

#print axioms shield
#print axioms budgets
end CollatzConjecture.Row314BatchMixedFloorBudget
