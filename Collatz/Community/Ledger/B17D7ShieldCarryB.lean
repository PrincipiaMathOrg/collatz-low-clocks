import Mathlib
import Collatz.Community.Ledger.B17D7ShieldDirect
import Collatz.Community.Ledger.Row314FootData007
import Collatz.Community.Ledger.Row314FootData008
import Collatz.Community.Ledger.Row314FootData009
import Collatz.Community.Ledger.Row314FootData010
import Collatz.Community.Ledger.Row314FootData011
import Collatz.Community.Ledger.Row314FootData012
import Collatz.Community.Ledger.Row314FootData013

namespace CollatzConjecture.B17D7ShieldCarryB

/-! Carry catalogue batch B (lean-d, stage 2c of lean-d2b274b70ee3
part (1), delegate lean-17aaa4280b01): every gate in each listed
carry book is gcd-obstructed against D0, and against D7 except a
named hit gate where present (four hits total across batches).
Reflection over imported Gate lists; decide only.  Exact mirror:
867 books / 11155 gates, D0 zero hits, D7 hits exactly
b2187_674[6], b243_203[4], b6561_858[12], b19683_12894[7].
Book-constructor assembly + gate classes remain separate. -/

open Row314FootRank

def obstructed (a m c s : ℕ) : Prop :=
  a % Nat.gcd m s ≠ c % Nat.gcd m s

instance (a m c s : ℕ) : Decidable (obstructed a m c s) := by
  unfold obstructed; infer_instance

set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

theorem b729_96_obstructed :
    (b729_96.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_110_obstructed :
    (b729_110.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_111_obstructed :
    (b729_111.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_132_obstructed :
    (b729_132.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_135_obstructed :
    (b729_135.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_140_obstructed :
    (b729_140.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_143_obstructed :
    (b729_143.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_151_obstructed :
    (b729_151.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_153_obstructed :
    (b729_153.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_156_obstructed :
    (b729_156.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_163_obstructed :
    (b729_163.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_165_obstructed :
    (b729_165.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_168_obstructed :
    (b729_168.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_174_obstructed :
    (b729_174.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_176_obstructed :
    (b729_176.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_179_obstructed :
    (b729_179.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_188_obstructed :
    (b729_188.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_192_obstructed :
    (b729_192.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_196_obstructed :
    (b729_196.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_216_obstructed :
    (b729_216.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_232_obstructed :
    (b729_232.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_245_obstructed :
    (b729_245.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_249_obstructed :
    (b729_249.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_257_obstructed :
    (b729_257.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_260_obstructed :
    (b729_260.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_261_obstructed :
    (b729_261.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_264_obstructed :
    (b729_264.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_277_obstructed :
    (b729_277.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_293_obstructed :
    (b729_293.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_300_obstructed :
    (b729_300.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_304_obstructed :
    (b729_304.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_313_obstructed :
    (b729_313.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_314_obstructed :
    (b729_314.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_319_obstructed :
    (b729_319.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_322_obstructed :
    (b729_322.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_334_obstructed :
    (b729_334.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_336_obstructed :
    (b729_336.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_339_obstructed :
    (b729_339.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_353_obstructed :
    (b729_353.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_354_obstructed :
    (b729_354.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_357_obstructed :
    (b729_357.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_378_obstructed :
    (b729_378.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_386_obstructed :
    (b729_386.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_394_obstructed :
    (b729_394.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_395_obstructed :
    (b729_395.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_396_obstructed :
    (b729_396.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_402_obstructed :
    (b729_402.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_403_obstructed :
    (b729_403.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_406_obstructed :
    (b729_406.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_411_obstructed :
    (b729_411.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_419_obstructed :
    (b729_419.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_422_obstructed :
    (b729_422.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_434_obstructed :
    (b729_434.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_435_obstructed :
    (b729_435.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_437_obstructed :
    (b729_437.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_439_obstructed :
    (b729_439.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_459_obstructed :
    (b729_459.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_461_obstructed :
    (b729_461.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_475_obstructed :
    (b729_475.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_480_obstructed :
    (b729_480.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_484_obstructed :
    (b729_484.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_488_obstructed :
    (b729_488.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_500_obstructed :
    (b729_500.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_504_obstructed :
    (b729_504.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_507_obstructed :
    (b729_507.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_512_obstructed :
    (b729_512.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_520_obstructed :
    (b729_520.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_535_obstructed :
    (b729_535.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_536_obstructed :
    (b729_536.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_540_obstructed :
    (b729_540.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_543_obstructed :
    (b729_543.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_547_obstructed :
    (b729_547.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_556_obstructed :
    (b729_556.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_557_obstructed :
    (b729_557.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_562_obstructed :
    (b729_562.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_571_obstructed :
    (b729_571.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_577_obstructed :
    (b729_577.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_579_obstructed :
    (b729_579.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_596_obstructed :
    (b729_596.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_597_obstructed :
    (b729_597.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_606_obstructed :
    (b729_606.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_614_obstructed :
    (b729_614.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_615_obstructed :
    (b729_615.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_618_obstructed :
    (b729_618.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_621_obstructed :
    (b729_621.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_624_obstructed :
    (b729_624.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_626_obstructed :
    (b729_626.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_629_obstructed :
    (b729_629.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_637_obstructed :
    (b729_637.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_638_obstructed :
    (b729_638.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_642_obstructed :
    (b729_642.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_649_obstructed :
    (b729_649.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_654_obstructed :
    (b729_654.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_662_obstructed :
    (b729_662.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_663_obstructed :
    (b729_663.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_665_obstructed :
    (b729_665.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_677_obstructed :
    (b729_677.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_678_obstructed :
    (b729_678.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_682_obstructed :
    (b729_682.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_695_obstructed :
    (b729_695.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_718_obstructed :
    (b729_718.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_723_obstructed :
    (b729_723.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_727_obstructed :
    (b729_727.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_12_obstructed :
    (b2187_12.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_18_obstructed :
    (b2187_18.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_20_obstructed :
    (b2187_20.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_114_obstructed :
    (b2187_114.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_129_obstructed :
    (b2187_129.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_159_obstructed :
    (b2187_159.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_237_obstructed :
    (b2187_237.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_247_obstructed :
    (b2187_247.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_363_obstructed :
    (b2187_363.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_371_obstructed :
    (b2187_371.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_375_obstructed :
    (b2187_375.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_381_obstructed :
    (b2187_381.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_490_obstructed :
    (b2187_490.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_503_obstructed :
    (b2187_503.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_533_obstructed :
    (b2187_533.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_582_obstructed :
    (b2187_582.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_651_obstructed :
    (b2187_651.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_674_obstructed :
    (b2187_674.all fun g => decide (obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧ (obstructed 777854098 2415919104 g.form.constant g.form.slope ∨ (g.form.constant = 21625767442 ∧ g.form.slope = 16529940864)))) = true := by decide
theorem b2187_707_obstructed :
    (b2187_707.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_733_obstructed :
    (b2187_733.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_747_obstructed :
    (b2187_747.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_867_obstructed :
    (b2187_867.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_888_obstructed :
    (b2187_888.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_966_obstructed :
    (b2187_966.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1019_obstructed :
    (b2187_1019.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1101_obstructed :
    (b2187_1101.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1104_obstructed :
    (b2187_1104.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1152_obstructed :
    (b2187_1152.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1193_obstructed :
    (b2187_1193.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1219_obstructed :
    (b2187_1219.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1235_obstructed :
    (b2187_1235.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1262_obstructed :
    (b2187_1262.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1311_obstructed :
    (b2187_1311.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1403_obstructed :
    (b2187_1403.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1431_obstructed :
    (b2187_1431.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1436_obstructed :
    (b2187_1436.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1473_obstructed :
    (b2187_1473.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1507_obstructed :
    (b2187_1507.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1514_obstructed :
    (b2187_1514.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1528_obstructed :
    (b2187_1528.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1549_obstructed :
    (b2187_1549.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1557_obstructed :
    (b2187_1557.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1587_obstructed :
    (b2187_1587.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1596_obstructed :
    (b2187_1596.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1638_obstructed :
    (b2187_1638.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1721_obstructed :
    (b2187_1721.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1748_obstructed :
    (b2187_1748.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1750_obstructed :
    (b2187_1750.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1821_obstructed :
    (b2187_1821.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1829_obstructed :
    (b2187_1829.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1833_obstructed :
    (b2187_1833.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1839_obstructed :
    (b2187_1839.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1948_obstructed :
    (b2187_1948.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1961_obstructed :
    (b2187_1961.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2019_obstructed :
    (b2187_2019.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2040_obstructed :
    (b2187_2040.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2058_obstructed :
    (b2187_2058.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2109_obstructed :
    (b2187_2109.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2132_obstructed :
    (b2187_2132.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2160_obstructed :
    (b2187_2160.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2165_obstructed :
    (b2187_2165.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4_obstructed :
    (b6561_4.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_99_obstructed :
    (b6561_99.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_258_obstructed :
    (b6561_258.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1021_obstructed :
    (b6561_1021.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1047_obstructed :
    (b6561_1047.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1271_obstructed :
    (b6561_1271.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1534_obstructed :
    (b6561_1534.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2018_obstructed :
    (b6561_2018.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2263_obstructed :
    (b6561_2263.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2445_obstructed :
    (b6561_2445.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2747_obstructed :
    (b6561_2747.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2936_obstructed :
    (b6561_2936.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3174_obstructed :
    (b6561_3174.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3234_obstructed :
    (b6561_3234.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3297_obstructed :
    (b6561_3297.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3663_obstructed :
    (b6561_3663.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3944_obstructed :
    (b6561_3944.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3987_obstructed :
    (b6561_3987.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4378_obstructed :
    (b6561_4378.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4450_obstructed :
    (b6561_4450.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4805_obstructed :
    (b6561_4805.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4935_obstructed :
    (b6561_4935.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5283_obstructed :
    (b6561_5283.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5395_obstructed :
    (b6561_5395.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5484_obstructed :
    (b6561_5484.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5850_obstructed :
    (b6561_5850.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_6131_obstructed :
    (b6561_6131.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_6374_obstructed :
    (b6561_6374.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_6392_obstructed :
    (b6561_6392.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_19_obstructed :
    (b81_19.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_46_obstructed :
    (b81_46.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_73_obstructed :
    (b81_73.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_24_obstructed :
    (b243_24.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_41_obstructed :
    (b243_41.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_65_obstructed :
    (b243_65.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_116_obstructed :
    (b243_116.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_122_obstructed :
    (b243_122.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_146_obstructed :
    (b243_146.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_186_obstructed :
    (b243_186.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_197_obstructed :
    (b243_197.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_203_obstructed :
    (b243_203.all fun g => decide (obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧ (obstructed 777854098 2415919104 g.form.constant g.form.slope ∨ (g.form.constant = 15176431954 ∧ g.form.slope = 8264970432)))) = true := by decide
theorem b243_222_obstructed :
    (b243_222.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_227_obstructed :
    (b243_227.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_5_obstructed :
    (b729_5.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_45_obstructed :
    (b729_45.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_59_obstructed :
    (b729_59.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_72_obstructed :
    (b729_72.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_86_obstructed :
    (b729_86.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_92_obstructed :
    (b729_92.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_98_obstructed :
    (b729_98.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_124_obstructed :
    (b729_124.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_155_obstructed :
    (b729_155.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_166_obstructed :
    (b729_166.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_170_obstructed :
    (b729_170.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_173_obstructed :
    (b729_173.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_219_obstructed :
    (b729_219.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_233_obstructed :
    (b729_233.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_248_obstructed :
    (b729_248.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_288_obstructed :
    (b729_288.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_302_obstructed :
    (b729_302.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide

end CollatzConjecture.B17D7ShieldCarryB
