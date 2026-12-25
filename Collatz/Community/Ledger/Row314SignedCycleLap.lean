import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314SignedCycleLap
open Row314VolunteerAffineByteReplay (replay replay_sound)
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- A literal positive affine check on q=256+n covers every larger coefficient. -/
def Certified (L o u : ℕ) : Prop :=
  u ≤ 2^L*256 ∧ u ≤ 3^o*256 ∧
  replay L (2^L*256-u) (2^L) = some (3^o*256-u,3^o)

theorem lap {L o u : ℕ} (h : Certified L o u) (q : ℕ) (hq : 256 ≤ q) :
    shortcutStep^[L] (2^L*q-u) = 3^o*q-u := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hq
  rcases h with ⟨hx,hy,word⟩
  have result := replay_sound _ _ _ _ _ word n
  rw [Nat.mul_add,Nat.mul_add]
  have shift (x y z : ℕ) (bounded : z ≤ x) : x+y-z = (x-z)+y := by omega
  have a : 2^L*256 + 2^L*n - u = (2^L*256-u)+2^L*n := shift _ _ _ hx
  have b : 3^o*256 + 3^o*n - u = (3^o*256-u)+3^o*n := shift _ _ _ hy
  rw [a,b]
  exact result

theorem repeated {L o u : ℕ} (h : Certified L o u) (z q : ℕ) (hq : 256 ≤ q) :
    shortcutStep^[L*z] (2^(L*z)*q-u) = 3^(o*z)*q-u := by
  induction z generalizing q with
  | zero => simp
  | succ z ih =>
    have hp : 256 ≤ 2^(L*z)*q := hq.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hq' : 256 ≤ 3^o*q := hq.trans (Nat.le_mul_of_pos_left _ (by positivity))
    rw [show L*(z+1)=L*z+L by ring, Function.iterate_add_apply, pow_add]
    rw [show 2^(L*z)*2^L*q = 2^L*(2^(L*z)*q) by ring,lap h _ hp]
    rw [show 3^o*(2^(L*z)*q) = 2^(L*z)*(3^o*q) by ring,ih _ hq']
    rw [show o*(z+1)=o*z+o by ring,pow_add]
    simp only [Nat.mul_assoc]

theorem cycle1 : Certified 1 1 1 := by unfold Certified; decide +kernel
theorem cycle5 : Certified 3 2 5 := by unfold Certified; decide +kernel
theorem cycle7 : Certified 3 2 7 := by unfold Certified; decide +kernel
theorem cycle10 : Certified 3 2 10 := by unfold Certified; decide +kernel
theorem cycle17 : Certified 11 7 17 := by unfold Certified; decide +kernel
theorem cycle25 : Certified 11 7 25 := by unfold Certified; decide +kernel
theorem cycle37 : Certified 11 7 37 := by unfold Certified; decide +kernel
theorem cycle55 : Certified 11 7 55 := by unfold Certified; decide +kernel
theorem cycle82 : Certified 11 7 82 := by unfold Certified; decide +kernel
theorem cycle41 : Certified 11 7 41 := by unfold Certified; decide +kernel
theorem cycle61 : Certified 11 7 61 := by unfold Certified; decide +kernel
theorem cycle91 : Certified 11 7 91 := by unfold Certified; decide +kernel
theorem cycle136 : Certified 11 7 136 := by unfold Certified; decide +kernel
theorem cycle68 : Certified 11 7 68 := by unfold Certified; decide +kernel
theorem cycle34 : Certified 11 7 34 := by unfold Certified; decide +kernel

#print axioms lap
#print axioms repeated
#print axioms cycle1
#print axioms cycle5
#print axioms cycle7
#print axioms cycle10
#print axioms cycle17
#print axioms cycle25
#print axioms cycle37
#print axioms cycle55
#print axioms cycle82
#print axioms cycle41
#print axioms cycle61
#print axioms cycle91
#print axioms cycle136
#print axioms cycle68
#print axioms cycle34
end CollatzConjecture.Row314SignedCycleLap
