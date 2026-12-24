import Collatz.Community.Ledger.Ray40IntervalGeometry

namespace CollatzConjecture.RayFortyExitReverseEleven
open Function
open Ray40IntervalGeometry (terminal)
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

/-- The complete eleven-step inverse contact, with its orientation exposed by
forward iterates from the two helper arms. -/
theorem helper_tails (q : ℕ) :
    shortcutStep^[11] (1517+2048*q)=542+729*q ∧
    shortcutStep^[11] (9*(1517+2048*q)-1)=20+27*q := by
  constructor
  · rw [show 1517+2048*q=1517+2^11*q by rfl, shortcutIterate_add_pow]
    rw [show shortcutStep^[11] 1517=542 by decide +kernel,
      show shortcutSlope 11 1517=729 by decide +kernel]
  · rw [show 9*(1517+2048*q)-1=13652+2^11*(9*q) by omega, shortcutIterate_add_pow]
    rw [show shortcutStep^[11] 13652=20 by decide +kernel,
      show shortcutSlope 11 13652=3 by decide +kernel]
    ring

/-- The original ray forces the ternary address independently of t's large
prescribed two-adic congruence, and the reverse helper lies below c/3 in size. -/
theorem exact_physical_address {a w f v t c : ℕ}
    (address : terminal a=1+4*w) (first : 1+3*w=2*(1+4*f))
    (middle : 3*f+2=4*v) (last : 3*v=1+16*t) (price_address : 9*c=27+128*w) :
    ∃ d, 0<d ∧ d%576=109 ∧ 3*d<c ∧ 9*c+5=32*d ∧
      shortcutStep^[11] d=27*t+2 ∧ shortcutStep^[11] (9*d-1)=t := by
  have rel : 512*t=27*w+7 := by omega
  have raw : 2048*t=27*(8938342108+31381059609*a)+1 := by
    calc
      _ = 4*(512*t) := by ring
      _ = 27*(1+4*w)+1 := by rw [rel]; ring
      _ = 27*terminal a+1 := by rw [address]
      _ = _ := rfl
  have right : Nat.ModEq 243 (2048*t) 28 := by
    change (2048*t)%243=28
    rw [raw]
    have base : (27*8938342108+1)%243=28 := by norm_num
    have step : (27*31381059609)%243=0 := by norm_num
    have expanded : 27*(8938342108+31381059609*a)+1=
        (27*8938342108+1)+(27*31381059609)*a := by ring
    rw [expanded, Nat.add_mod, Nat.mul_mod, step, zero_mul, Nat.zero_mod, add_zero,
      Nat.mod_mod, base]
  have mod_eq : t%243=47 := by
    have combine := Nat.ModEq.mul_left 236 right
    change (236*(2048*t))%243=(236*28)%243 at combine
    rw [←Nat.mul_assoc, Nat.mul_mod, show (236*2048)%243 =1 by norm_num,
      one_mul, Nat.mod_mod, show (236*28)%243 =47 by norm_num] at combine
    exact combine
  clear raw right address first middle last
  let q := 1+9*(t/243)
  have t_eq : t=20+27*q := by dsimp only [q]; omega
  let d := 1517+2048*q
  have unit : d%576=109 := by dsimp only [d,q]; omega
  have wallet : 9*c+5=32*d := by dsimp only [d]; omega
  have dprice : 3*d<c := by omega
  have pair := helper_tails q
  refine ⟨d, by dsimp only [d]; omega, unit, dprice, wallet, ?_, pair.2.trans t_eq.symm⟩
  rw [t_eq]
  exact pair.1.trans (by ring)

end CollatzConjecture.RayFortyExitReverseEleven
