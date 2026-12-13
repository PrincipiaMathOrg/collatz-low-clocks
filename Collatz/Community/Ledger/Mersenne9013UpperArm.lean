import Collatz.Community.Ledger.TriplingMersenneSupport

namespace CollatzConjecture.Mersenne9013UpperArm
open Function
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A common arithmetic progression on which all three shortcuts have
fixed parity words. Its period clears the binary clocks and ternary divisions. -/
private theorem chart (J : ℕ) (large : 100 ≤ J)
    (tern : Nat.ModEq (3^14) (2^(J+1)) 3378688) :
    ∃ t : ℕ, 2^(J+1)=1099770021804620382208+5385144351531158470656*t := by
  have two : Nat.ModEq (2^50) (2^(J+1)) 1099770021804620382208 :=
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (show 50 ≤ J+1 by omega))).trans (by decide)
  have three : Nat.ModEq (3^14) (2^(J+1)) 1099770021804620382208 := tern.trans (by decide)
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2^50) (3^14))).mp ⟨two,three⟩
  have rem : 2^(J+1)%5385144351531158470656=1099770021804620382208 := both
  refine ⟨2^(J+1)/5385144351531158470656,?_⟩
  have h := Nat.mod_add_div (2^(J+1)) 5385144351531158470656
  omega

private theorem upper_walk (t : ℕ) :
    shortcutStep^[18] (1425301948258788015340361+6979147079584381377970176*t) = 11890927737586858328054+58225229885296028418048*t := by
  have h := shortcutIterate_add_pow 18 1425301948258788015340361 (26623333280885243904*t)
  rw [show shortcutStep^[18] 1425301948258788015340361=11890927737586858328054 by decide +kernel,
      show shortcutSlope 18 1425301948258788015340361=2187 by decide +kernel] at h
  rw [show 1425301948258788015340361+6979147079584381377970176*t=1425301948258788015340361+2^18*(26623333280885243904*t) by ring, h]
  ring

private theorem receiver_walk (t : ℕ) :
    shortcutStep^[36] (234352984887222805851209+1147535055337323786928128*t) = 11890927737586858328054+58225229885296028418048*t := by
  have h := shortcutIterate_add_pow 36 234352984887222805851209 (16698832846848*t)
  rw [show shortcutStep^[36] 234352984887222805851209=11890927737586858328054 by decide +kernel,
      show shortcutSlope 36 234352984887222805851209=3486784401 by decide +kernel] at h
  rw [show 234352984887222805851209+1147535055337323786928128*t=234352984887222805851209+2^36*(16698832846848*t) by ring, h]
  ring

private theorem helper_walk (t : ℕ) :
    shortcutStep^[50] (26039220543024756205690+127503895037480420769792*t) = 725764632421072897+3553786003741212672*t := by
  have h := shortcutIterate_add_pow 50 26039220543024756205690 (113246208*t)
  rw [show shortcutStep^[50] 26039220543024756205690=725764632421072897 by decide +kernel,
      show shortcutSlope 50 26039220543024756205690=31381059609 by decide +kernel] at h
  rw [show 26039220543024756205690+127503895037480420769792*t=26039220543024756205690+2^50*(113246208*t) by ring, h]
  ring

theorem uniform_gate (J : ℕ) (large : 100 ≤ J)
    (tern : Nat.ModEq (3^14) (2^(J+1)) 3378688) :
    let X := 2^(J+1)
    let B := 144*X-134
    let U := 9*B-1
    let y := (2^22*X-7196485)/3^9
    let c := (y+1)/9
    3^9 ∣ 2^22*X-7196485 ∧ y=9*c-1 ∧ shortcutStep^[18] U=shortcutStep^[36] y ∧
      c%144=10 ∧ c<B ∧ 196609*shortcutStep^[50] c ≤ B := by
  obtain ⟨t,hx⟩ := chart J large tern
  dsimp only
  rw [hx]
  let x := 1099770021804620382208+5385144351531158470656*t
  let y := 234352984887222805851209+1147535055337323786928128*t
  let c := 26039220543024756205690+127503895037480420769792*t
  have eqY : 2^22*x-7196485 = 3^9*y := by dsimp [x,y]; omega
  have eqC : y+1=9*c := by dsimp [y,c]; omega
  have eqU : 9*(144*x-134)-1=1425301948258788015340361+6979147079584381377970176*t := by dsimp [x]; omega
  change 3^9 ∣ 2^22*x-7196485 ∧ _
  refine ⟨⟨y,eqY⟩,?_⟩
  have yy : (2^22*x-7196485)/3^9=y := by omega
  have cc : (y+1)/9=c := by omega
  change (2^22*x-7196485)/3^9=9*(((2^22*x-7196485)/3^9+1)/9)-1 ∧ _
  rw [yy,cc,eqU]
  refine ⟨by omega,?_,?_,?_,?_⟩
  · exact (upper_walk t).trans (receiver_walk t).symm
  · dsimp [c]; omega
  · dsimp [c,x]; omega
  · rw [show shortcutStep^[50] c=_ from helper_walk t]; omega

end CollatzConjecture.Mersenne9013UpperArm
