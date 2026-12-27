import Collatz.Community.Ledger.TriplingSparseMersenneQuarterExit

namespace CollatzConjecture.TriplingSparseMersenneProgressions
open Function TriplingSparseMersenneQuarterExit
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem residue (j : ℕ) (hj : j%2048=210 ∨ j%2048=419) :
    3^(250+4374*j)%16384=9945 ∨ 3^(250+4374*j)%16384=10417 := by
  have b : Nat.ModEq 16384 (3^4374) 3097 := by decide +kernel
  have g : Nat.ModEq 16384 (3^250) 12649 := by decide +kernel
  have per : Nat.ModEq 16384 (3097^2048) 1 := by decide +kernel
  have step (r : ℕ) (hr : j%2048=r) :
      Nat.ModEq 16384 (3^(250+4374*j)) (12649*3097^r) := by
    rw [pow_add, pow_mul]
    apply g.mul
    apply (b.pow j).trans
    have e : j=r+2048*(j/2048) := by omega
    conv_lhs => rw [e, pow_add, pow_mul]
    simpa only [one_pow,mul_one] using (Nat.ModEq.refl (3097^r)).mul (per.pow (j/2048))
  rcases hj with h|h
  · exact Or.inl ((step 210 h).trans (by decide +kernel : Nat.ModEq 16384 (12649*3097^210) 9945))
  · exact Or.inr ((step 419 h).trans (by decide +kernel : Nat.ModEq 16384 (12649*3097^419) 10417))

theorem common_endpoint {B L : ℕ} (shape : 3*B+34=8192*2^L)
    (res : 3^(L+5)%16384=9945 ∨ 3^(L+5)%16384=10417) :
    shortcutStep^[L+27] B = shortcutStep^[L+27] (9*B-1) := by
  have p : 0<2^L := by positivity
  have l := shortcutIterate_add_pow 5 10 (B/32)
  have r := shortcutIterate_add_pow 13 8089 (3*2^L-1)
  have lower : shortcutStep^[5] B = 2^(L+8)*1-1 := by
    rw [show B=10+2^5*(B/32) by omega,l,show shortcutStep^[5] 10=1 by decide,
        show shortcutSlope 5 10=3 by decide,pow_add]
    norm_num <;> omega
  have upper : shortcutStep^[13] (9*B-1)=2^L*243-1 := by
    rw [show 9*B-1=8089+2^13*(3*2^L-1) by omega,r,show shortcutStep^[13] 8089=80 by decide,
        show shortcutSlope 13 8089=81 by decide]
    omega
  have le : shortcutStep^[L+13] B=27*3^(L+5)-1 := by
    rw [show L+13=(L+8)+5 by omega, iterate_add_apply, lower, adaptive_odd_shift _ _ (by decide)]
    rw [show L+8=(L+5)+3 by omega,pow_add]
    norm_num <;> omega
  have ue : shortcutStep^[L+13] (9*B-1)=3^(L+5)-1 := by
    rw [iterate_add_apply, upper, adaptive_odd_shift _ _ (by decide), pow_add]
    norm_num
  rw [show L+27=14+(L+13) by omega, iterate_add_apply _ 14 (L+13), iterate_add_apply _ 14 (L+13), le, ue]
  exact (merger _ res).symm

theorem published_progressions (j : ℕ) (hj : j%2048=210 ∨ j%2048=419) :
    let J := 253+4374*j
    let B := 10+144*((2^(J+1)-4)/27)
    shortcutStep^[J+19] B = shortcutStep^[J+19] (9*B-1) := by
  let L := 245+4374*j
  let B := 10+144*((2^(254+4374*j)-4)/27)
  have p : Nat.ModEq 27 (2^(254+4374*j)) 4 := by
    rw [pow_add, pow_mul]
    have a : Nat.ModEq 27 (2^254) 4 := by decide +kernel
    have b : Nat.ModEq 27 (2^4374) 1 := by decide +kernel
    simpa only [one_pow,mul_one] using a.mul (b.pow j)
  change 2^(254+4374*j)%27=4 at p
  have eq : 2^(254+4374*j)=512*2^L := by
    rw [show 254+4374*j=9+L by dsimp [L]; omega,pow_add]
    rfl
  have shape : 3*B+34=8192*2^L := by dsimp [B]; omega
  have ph := residue j hj
  have pe : L+5=250+4374*j := by dsimp [L]; omega
  have result := common_endpoint shape (pe.symm ▸ ph)
  dsimp only
  rw [show 253+4374*j+1=254+4374*j by omega, show 253+4374*j+19=L+27 by dsimp [L]; omega]
  exact result

end CollatzConjecture.TriplingSparseMersenneProgressions
