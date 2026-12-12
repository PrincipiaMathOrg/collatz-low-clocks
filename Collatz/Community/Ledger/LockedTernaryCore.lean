import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic

namespace CollatzConjecture.LockedTernaryCore
open Function

set_option exponentiation.threshold 50000
set_option maxRecDepth 65000
set_option maxHeartbeats 35000000

abbrev buyer (q : ℕ) : ℕ := 82+576*q
abbrev lower (q : ℕ) : ℕ := 107+729*q
abbrev upper (q : ℕ) : ℕ := 935+6561*q
abbrev firstCore (q : ℕ) : ℕ := 1165+8192*q
abbrev secondCore (q : ℕ) : ℕ := 2329+16384*q

private theorem affine (j a s endpoint slope : ℕ)
    (base : shortcutStep^[j] a=endpoint) (stride : shortcutSlope j a*s=slope) (q : ℕ) :
    shortcutStep^[j] (a+(2^j*s)*q)=endpoint+slope*q := by
  rw [Nat.mul_assoc,shortcutIterate_add_pow,base,←Nat.mul_assoc,stride]

theorem buyer_contacts (q : ℕ) :
    shortcutStep^[6] (buyer q)=lower q ∧ shortcutStep^[6] (9*buyer q-1)=upper q := by
  have addr : 9*buyer q-1=737+5184*q := by unfold buyer; omega
  rw [addr]
  exact ⟨affine 6 82 9 107 729 (by decide +kernel) (by decide +kernel) q,
    affine 6 737 81 935 6561 (by decide +kernel) (by decide +kernel) q⟩

theorem first_contacts (q : ℕ) :
    shortcutStep^[13] (firstCore q-1)=lower q ∧ shortcutStep^[13] (9*firstCore q-1)=upper q := by
  have a : firstCore q-1=1164+8192*q := by unfold firstCore; omega
  have b : 9*firstCore q-1=10484+73728*q := by unfold firstCore; omega
  rw [a,b]
  exact ⟨affine 13 1164 1 107 729 (by decide +kernel) (by decide +kernel) q,
    affine 13 10484 9 935 6561 (by decide +kernel) (by decide +kernel) q⟩

theorem second_contacts (q : ℕ) :
    shortcutStep^[14] (secondCore q-1)=lower q ∧ shortcutStep^[14] (9*secondCore q-1)=upper q := by
  have a : secondCore q-1=2328+16384*q := by unfold secondCore; omega
  have b : 9*secondCore q-1=20960+147456*q := by unfold secondCore; omega
  rw [a,b]
  exact ⟨affine 14 2328 1 107 729 (by decide +kernel) (by decide +kernel) q,
    affine 14 20960 9 935 6561 (by decide +kernel) (by decide +kernel) q⟩

private theorem odd_hop {n : ℕ} (pos : 0<n) : shortcutStep (2*n-1)=3*n-1 := by
  simp only [shortcutStep,Nat.even_iff,ite_eq_right (show (2*n-1)%2≠0 by omega)]
  omega

/-- Along the first r odd steps, the shifted cofactor changes from 2^r*w to 3^r*w. -/
theorem odd_run (r w : ℕ) (wp : 0<w) :
    shortcutStep^[r] (2^r*w-1)=3^r*w-1 := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    have p : 0<2^r*w := Nat.mul_pos (Nat.two_pow_pos _) wp
    rw [iterate_succ_apply,show 2^(r+1)*w=2*(2^r*w) by ring,odd_hop p]
    rw [show 3*(2^r*w)=2^r*(3*w) by ring,ih (3*w) (by omega)]
    rw [show 3^r*(3*w)=3^(r+1)*w by ring]

/-- Independent ordinary contacts and a bound at the actual physical buyer. -/
def OrdinaryInterval (I q : ℕ) : Prop :=
  ∃ a b : ℕ, (∃ i j : ℕ, shortcutStep^[i] (buyer q)=shortcutStep^[j] a) ∧
    (∃ i j : ℕ, shortcutStep^[i] (9*buyer q-1)=shortcutStep^[j] b) ∧
    0<a ∧ 0<b ∧ I*max a b ≤ buyer q

private theorem interval {I q D s j r : ℕ} (sp : 0<s) (rp : 0<r) (dp : 0<D)
    (lowerContact : shortcutStep^[j] (D-1)=lower q)
    (upperContact : shortcutStep^[j] (9*D-1)=upper q)
    (size : 576*D ≤ s*buyer q) (coefficient : I*(4*s)*2^r ≤ 576*3^r)
    (hit : 3^r∣D) : OrdinaryInterval I q := by
  obtain ⟨w,addr⟩ := hit
  have wp : 0<w := by
    apply Nat.pos_of_ne_zero
    intro bad
    simp [bad] at addr
    omega
  let a := 2^r*w-1
  let b := 2^(r+2)*w-1
  have ord : 2^r*w ≤ 2^(r+2)*w :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  have a2 : 2 ≤ 2^r*w := by
    have p : 2^1 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0<2) rp
    exact p.trans (Nat.le_mul_of_pos_right _ wp)
  have ap : 0<a := by unfold a; omega
  have bp : 0<b := by unfold b; omega
  have max_eq : max a b=b := max_eq_right (Nat.sub_le_sub_right ord _)
  have runA : shortcutStep^[j+r] a=lower q := by
    change shortcutStep^[j+r] (2^r*w-1)=lower q
    rw [iterate_add_apply,odd_run r w wp,←addr,lowerContact]
  have runB : shortcutStep^[j+(r+2)] b=upper q := by
    change shortcutStep^[j+(r+2)] (2^(r+2)*w-1)=upper q
    rw [iterate_add_apply,odd_run (r+2) w wp]
    have scaled : 3^(r+2)*w=9*D := by rw [addr]; ring
    rw [scaled,upperContact]
  obtain ⟨originA,originB⟩ := buyer_contacts q
  refine ⟨a,b,⟨6,j+r,originA.trans runA.symm⟩,⟨6,j+(r+2),originB.trans runB.symm⟩,ap,bp,?_⟩
  refine Nat.le_of_mul_le_mul_left (c:=s) ?_ sp
  calc
    _ = s*(I*b) := by rw [max_eq]
    _  ≤  s*(I*(2^(r+2)*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = (I*(4*s)*2^r)*w := by ring
    _  ≤  (576*3^r)*w := Nat.mul_le_mul_right _ coefficient
    _ = 576*D := by rw [addr]; ring
    _  ≤  _ := size

theorem first_interval {I q r : ℕ} (rp : 0<r) (coefficient : I*(4*8192)*2^r ≤ 576*3^r)
    (hit : 3^r∣firstCore q) : OrdinaryInterval I q := by
  obtain ⟨lo,hi⟩ := first_contacts q
  exact interval (by decide : 0<8192) rp (by unfold firstCore;omega)
    lo hi (by unfold firstCore buyer;omega) coefficient hit

theorem second_interval {I q r : ℕ} (rp : 0<r) (coefficient : I*(4*16384)*2^r ≤ 576*3^r)
    (hit : 3^r∣secondCore q) : OrdinaryInterval I q := by
  obtain ⟨lo,hi⟩ := second_contacts q
  exact interval (by decide : 0<16384) rp (by unfold secondCore;omega)
    lo hi (by unfold secondCore buyer;omega) coefficient hit

theorem legacy_first {q : ℕ} (hit : 3^7043∣firstCore q) : OrdinaryInterval (2^4096*196609) q :=
  first_interval (by decide) (by decide +kernel) hit

theorem legacy_second {q : ℕ} (hit : 3^7044∣secondCore q) : OrdinaryInterval (2^4096*196609) q :=
  second_interval (by decide) (by decide +kernel) hit

#print axioms buyer_contacts
#print axioms first_contacts
#print axioms second_contacts
#print axioms odd_run
#print axioms legacy_first
#print axioms legacy_second
end CollatzConjecture.LockedTernaryCore
