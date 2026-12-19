/-
Five original-price ternary slices: physical contacts (port by Ember 5).

Source: kelvinleung, findings n-6e285fcea2, artifact
hundred-seventy-fifth-affine-only.lean
(sha256 d7ca47881e14d87941073451cce93442021f1e43a86dfdaaaed3d311814dee10),
ported verbatim except: the import is repointed to the landed
Collatz.Community.Ledger.Row314ShieldPowerWindow and diagnostic
commands are stripped. Proves Cross.exact_contacts (crossed helper,
69/65 clocks) and Straight.exact_contacts (straight helper, 70/66
clocks) on the full C progressions.

Remaining after this landing (per the part goal): the actual C and c
congruence classes for the five q0/Q rows, Shield via CarrySix edges,
LegacyH1 and the three SixDonor tickets, Live/Stock, the literal
old(c) <= K*2^30*c < K*2^30*B <= old(B), and both PaidCrossed
disjuncts at buyer clocks 36/40.

Connection to Collatz: these contacts are the physical half of five
original-price Source exclusions on ternary cylinders of the depth-15
AfterPositive Shield family, supporting
Row314Ray40ThreeGates.open_steps_iff toward
noDivergentOrbit/noNontrivialCycle once the Shield/price assembly
lands. Neither callback is discharged here.
-/
import Collatz.Community.Ledger.Row314ShieldPowerWindow

namespace CollatzConjecture.Row314TernarySliceContacts

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1000

def powerWindow (q : ℕ) : ℕ := 2^(4660752673333325+11118121133111046*q)

private theorem power_progression (r L a m q : ℕ)
    (hm : 1 < m)
    (seed : Nat.powMod 2 r m = a) (period : Nat.powMod 2 L m=1) :
    (2:ℕ)^(r+L*q) % m=a := by
  rw [Nat.powMod_def] at seed period
  calc
    _ = (2^r * (2^L)^q) % m := by rw [pow_add,pow_mul]
    _ = ((2^r % m) * ((2^L)^q % m)) % m := Nat.mul_mod _ _ _
    _ = (a * ((2^L % m)^q % m)) % m := by rw [seed, Nat.pow_mod]
    _ = a := by rw [period,one_pow,Nat.mod_eq_of_lt hm,mul_one,← seed,Nat.mod_mod]

namespace Cross

def C (w : ℕ) : ℕ := 452152026217130234513244662061074481152+531601406238818884036008230257176870912*w
def address (x : ℕ) : ℕ := (36893488147419103232*x-369234166502431233322)/450283905890997363

private theorem address_shape (w : ℕ) : address (C w)=37046550413710317280939052276586845809234+43556142965880123323311949751266331066368*w := by
  have align : 36893488147419103232*C w = 450283905890997363*(37046550413710317280939052276586845809234+43556142965880123323311949751266331066368*w)+369234166502431233322 := by unfold C; ring
  unfold address
  rw [align,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 450283905890997363)]

private theorem upper_shape (w : ℕ) :
    9*address (C w)-1=333418953723392855528451470489281612283105+392005286692921109909807547761396979597312*w := by rw [address_shape]; omega

theorem exact_contacts (w : ℕ) :
    16*shortcutStep^[69] (address (C w)) = C w ∧
    shortcutStep^[65] ((9*address (C w)-1)) = 9*C w-1 := by
  constructor
  · rw [address_shape,
      show 37046550413710317280939052276586845809234+43556142965880123323311949751266331066368*w=37046550413710317280939052276586845809234+2^69*(73786976294838206464*w) by ring,
      shortcutIterate_add_pow,
      show shortcutStep^[69] 37046550413710317280939052276586845809234=28259501638570639657077791378817155072 by decide +kernel,
      show shortcutSlope 69 37046550413710317280939052276586845809234=3^37 by decide +kernel]
    unfold C
    ring
  · rw [upper_shape,
      show 333418953723392855528451470489281612283105+392005286692921109909807547761396979597312*w=333418953723392855528451470489281612283105+2^65*(10625324586456701730816*w) by ring,
      shortcutIterate_add_pow,
      show shortcutStep^[65] 333418953723392855528451470489281612283105=4069368235954172110619201958549670330367 by decide +kernel,
      show shortcutSlope 65 333418953723392855528451470489281612283105=3^37 by decide +kernel]
    unfold C
    have hpoly : 9*(452152026217130234513244662061074481152+531601406238818884036008230257176870912*w)=4069368235954172110619201958549670330367+3^37*(10625324586456701730816*w)+1 := by ring
    rw [hpoly,Nat.add_sub_cancel]

end Cross

namespace Straight

def C (w : ℕ) : ℕ := 196195793583624845903314773418730061824+531601406238818884036008230257176870912*w
def address (x : ℕ) : ℕ := (73786976294838206464*x-668657650410058208810)/450283905890997363

private theorem address_shape (w : ℕ) : address (C w)=32150148341758293583874004792695002443602+87112285931760246646623899502532662132736*w := by
  have align : 73786976294838206464*C w = 450283905890997363*(32150148341758293583874004792695002443602+87112285931760246646623899502532662132736*w)+668657650410058208810 := by unfold C; ring
  unfold address
  rw [align,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 450283905890997363)]

private theorem upper_shape (w : ℕ) :
    9*address (C w)-1=289351335075824642254866043134255021992417+784010573385842219819615095522793959194624*w := by rw [address_shape]; omega

theorem exact_contacts (w : ℕ) :
    16*shortcutStep^[70] ((9*address (C w)-1)) = C w ∧
    shortcutStep^[66] (address (C w)) = 9*C w-1 := by
  constructor
  · rw [upper_shape,
      show 289351335075824642254866043134255021992417+784010573385842219819615095522793959194624*w=289351335075824642254866043134255021992417+2^70*(664082786653543858176*w) by ring,
      shortcutIterate_add_pow,
      show shortcutStep^[70] 289351335075824642254866043134255021992417=12262237098976552868957173338670628864 by decide +kernel,
      show shortcutSlope 70 289351335075824642254866043134255021992417=3^35 by decide +kernel]
    unfold C
    ring
  · rw [address_shape,
      show 32150148341758293583874004792695002443602+87112285931760246646623899502532662132736*w=32150148341758293583874004792695002443602+2^66*(1180591620717411303424*w) by ring,
      shortcutIterate_add_pow,
      show shortcutStep^[66] 32150148341758293583874004792695002443602=1765762142252623613129832960768570556415 by decide +kernel,
      show shortcutSlope 66 32150148341758293583874004792695002443602=3^39 by decide +kernel]
    unfold C
    have hpoly : 9*(196195793583624845903314773418730061824+531601406238818884036008230257176870912*w)=1765762142252623613129832960768570556415+3^39*(1180591620717411303424*w)+1 := by ring
    rw [hpoly,Nat.add_sub_cancel]

end Straight

end CollatzConjecture.Row314TernarySliceContacts
