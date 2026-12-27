import Mathlib
import Collatz.Community.Ledger.B17D7ShieldDirect
import Collatz.Community.Ledger.Row314FootData000
import Collatz.Community.Ledger.Row314FootData001
import Collatz.Community.Ledger.Row314FootData002
import Collatz.Community.Ledger.Row314FootData003
import Collatz.Community.Ledger.Row314FootData004
import Collatz.Community.Ledger.Row314FootData005
import Collatz.Community.Ledger.Row314FootData006

namespace CollatzConjecture.B17D7ShieldCarryA

/-! Carry catalogue batch A (lean-d, stage 2c of lean-d2b274b70ee3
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

theorem b81_69_obstructed :
    (b81_69.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_64_obstructed :
    (b81_64.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_52_obstructed :
    (b81_52.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_53_obstructed :
    (b81_53.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_27_obstructed :
    (b243_27.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_108_obstructed :
    (b243_108.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_189_obstructed :
    (b243_189.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_30_obstructed :
    (b243_30.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_201_obstructed :
    (b243_201.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_66_obstructed :
    (b243_66.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_228_obstructed :
    (b243_228.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_102_obstructed :
    (b243_102.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_51_obstructed :
    (b243_51.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_55_obstructed :
    (b243_55.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_217_obstructed :
    (b243_217.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_22_obstructed :
    (b243_22.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_103_obstructed :
    (b243_103.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_184_obstructed :
    (b243_184.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_130_obstructed :
    (b243_130.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_211_obstructed :
    (b243_211.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_157_obstructed :
    (b243_157.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_97_obstructed :
    (b243_97.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_29_obstructed :
    (b243_29.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_137_obstructed :
    (b243_137.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_119_obstructed :
    (b243_119.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_236_obstructed :
    (b243_236.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_158_obstructed :
    (b243_158.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_239_obstructed :
    (b243_239.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_89_obstructed :
    (b243_89.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_224_obstructed :
    (b243_224.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_206_obstructed :
    (b243_206.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_297_obstructed :
    (b729_297.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_585_obstructed :
    (b729_585.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_408_obstructed :
    (b729_408.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_255_obstructed :
    (b729_255.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_498_obstructed :
    (b729_498.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_93_obstructed :
    (b729_93.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_417_obstructed :
    (b729_417.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_660_obstructed :
    (b729_660.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_399_obstructed :
    (b729_399.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_330_obstructed :
    (b729_330.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_573_obstructed :
    (b729_573.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_177_obstructed :
    (b729_177.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_420_obstructed :
    (b729_420.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_645_obstructed :
    (b729_645.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_82_obstructed :
    (b729_82.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_325_obstructed :
    (b729_325.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_568_obstructed :
    (b729_568.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_85_obstructed :
    (b729_85.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_328_obstructed :
    (b729_328.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_238_obstructed :
    (b729_238.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_481_obstructed :
    (b729_481.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_565_obstructed :
    (b729_565.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_241_obstructed :
    (b729_241.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_218_obstructed :
    (b729_218.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_704_obstructed :
    (b729_704.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_47_obstructed :
    (b729_47.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_128_obstructed :
    (b729_128.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_209_obstructed :
    (b729_209.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_452_obstructed :
    (b729_452.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_74_obstructed :
    (b729_74.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_194_obstructed :
    (b729_194.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_680_obstructed :
    (b729_680.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_383_obstructed :
    (b729_383.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_221_obstructed :
    (b729_221.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_14_obstructed :
    (b729_14.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_251_obstructed :
    (b729_251.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_494_obstructed :
    (b729_494.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_152_obstructed :
    (b729_152.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_269_obstructed :
    (b729_269.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_828_obstructed :
    (b2187_828.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1368_obstructed :
    (b2187_1368.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2097_obstructed :
    (b2187_2097.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1380_obstructed :
    (b2187_1380.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_138_obstructed :
    (b2187_138.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_741_obstructed :
    (b2187_741.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_372_obstructed :
    (b2187_372.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1830_obstructed :
    (b2187_1830.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_318_obstructed :
    (b2187_318.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1776_obstructed :
    (b2187_1776.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1290_obstructed :
    (b2187_1290.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1572_obstructed :
    (b2187_1572.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1329_obstructed :
    (b2187_1329.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_15_obstructed :
    (b2187_15.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_744_obstructed :
    (b2187_744.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1230_obstructed :
    (b2187_1230.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_91_obstructed :
    (b2187_91.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_820_obstructed :
    (b2187_820.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_976_obstructed :
    (b2187_976.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1705_obstructed :
    (b2187_1705.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_49_obstructed :
    (b2187_49.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_778_obstructed :
    (b2187_778.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_292_obstructed :
    (b2187_292.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_805_obstructed :
    (b2187_805.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_70_obstructed :
    (b2187_70.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_646_obstructed :
    (b2187_646.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1375_obstructed :
    (b2187_1375.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2104_obstructed :
    (b2187_2104.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_785_obstructed :
    (b2187_785.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_542_obstructed :
    (b2187_542.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_506_obstructed :
    (b2187_506.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1964_obstructed :
    (b2187_1964.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1991_obstructed :
    (b2187_1991.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1289_obstructed :
    (b2187_1289.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_464_obstructed :
    (b2187_464.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1922_obstructed :
    (b2187_1922.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1232_obstructed :
    (b2187_1232.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1160_obstructed :
    (b2187_1160.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1889_obstructed :
    (b2187_1889.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1476_obstructed :
    (b6561_1476.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1071_obstructed :
    (b6561_1071.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1800_obstructed :
    (b6561_1800.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3096_obstructed :
    (b6561_3096.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_423_obstructed :
    (b6561_423.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2610_obstructed :
    (b6561_2610.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4797_obstructed :
    (b6561_4797.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1881_obstructed :
    (b6561_1881.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2826_obstructed :
    (b6561_2826.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5013_obstructed :
    (b6561_5013.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1110_obstructed :
    (b6561_1110.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5844_obstructed :
    (b6561_5844.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5466_obstructed :
    (b6561_5466.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5421_obstructed :
    (b6561_5421.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_561_obstructed :
    (b6561_561.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4632_obstructed :
    (b6561_4632.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5361_obstructed :
    (b6561_5361.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2191_obstructed :
    (b6561_2191.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3649_obstructed :
    (b6561_3649.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5836_obstructed :
    (b6561_5836.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_76_obstructed :
    (b6561_76.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3721_obstructed :
    (b6561_3721.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5173_obstructed :
    (b6561_5173.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_299_obstructed :
    (b6561_299.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5402_obstructed :
    (b6561_5402.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1757_obstructed :
    (b6561_1757.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3458_obstructed :
    (b6561_3458.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_749_obstructed :
    (b6561_749.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4934_obstructed :
    (b6561_4934.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4205_obstructed :
    (b6561_4205.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2286_obstructed :
    (b6561_2286.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4473_obstructed :
    (b6561_4473.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1470_obstructed :
    (b6561_1470.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_987_obstructed :
    (b6561_987.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1462_obstructed :
    (b6561_1462.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2986_obstructed :
    (b6561_2986.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5123_obstructed :
    (b6561_5123.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b27_9_obstructed :
    (b27_9.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b27_13_obstructed :
    (b27_13.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_25_obstructed :
    (b81_25.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_37_obstructed :
    (b81_37.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_42_obstructed :
    (b81_42.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_58_obstructed :
    (b81_58.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_68_obstructed :
    (b81_68.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b81_80_obstructed :
    (b81_80.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_0_obstructed :
    (b243_0.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_1_obstructed :
    (b243_1.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_3_obstructed :
    (b243_3.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_7_obstructed :
    (b243_7.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_10_obstructed :
    (b243_10.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_11_obstructed :
    (b243_11.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_16_obstructed :
    (b243_16.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_23_obstructed :
    (b243_23.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_31_obstructed :
    (b243_31.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_32_obstructed :
    (b243_32.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_33_obstructed :
    (b243_33.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_38_obstructed :
    (b243_38.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_39_obstructed :
    (b243_39.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_43_obstructed :
    (b243_43.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_44_obstructed :
    (b243_44.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_48_obstructed :
    (b243_48.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_62_obstructed :
    (b243_62.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_77_obstructed :
    (b243_77.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_78_obstructed :
    (b243_78.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_81_obstructed :
    (b243_81.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_83_obstructed :
    (b243_83.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_84_obstructed :
    (b243_84.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_88_obstructed :
    (b243_88.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_95_obstructed :
    (b243_95.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_101_obstructed :
    (b243_101.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_104_obstructed :
    (b243_104.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_107_obstructed :
    (b243_107.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_112_obstructed :
    (b243_112.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_113_obstructed :
    (b243_113.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_125_obstructed :
    (b243_125.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_126_obstructed :
    (b243_126.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_131_obstructed :
    (b243_131.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_136_obstructed :
    (b243_136.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_142_obstructed :
    (b243_142.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_147_obstructed :
    (b243_147.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_162_obstructed :
    (b243_162.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_164_obstructed :
    (b243_164.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_167_obstructed :
    (b243_167.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_169_obstructed :
    (b243_169.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_172_obstructed :
    (b243_172.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_178_obstructed :
    (b243_178.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_182_obstructed :
    (b243_182.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_183_obstructed :
    (b243_183.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_185_obstructed :
    (b243_185.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_193_obstructed :
    (b243_193.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_195_obstructed :
    (b243_195.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_200_obstructed :
    (b243_200.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_205_obstructed :
    (b243_205.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_207_obstructed :
    (b243_207.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_210_obstructed :
    (b243_210.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_212_obstructed :
    (b243_212.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_213_obstructed :
    (b243_213.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_223_obstructed :
    (b243_223.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_234_obstructed :
    (b243_234.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b243_240_obstructed :
    (b243_240.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_2_obstructed :
    (b729_2.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_6_obstructed :
    (b729_6.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_8_obstructed :
    (b729_8.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_17_obstructed :
    (b729_17.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_26_obstructed :
    (b729_26.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_34_obstructed :
    (b729_34.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_50_obstructed :
    (b729_50.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_54_obstructed :
    (b729_54.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_57_obstructed :
    (b729_57.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_61_obstructed :
    (b729_61.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_71_obstructed :
    (b729_71.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_75_obstructed :
    (b729_75.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_79_obstructed :
    (b729_79.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_87_obstructed :
    (b729_87.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide

end CollatzConjecture.B17D7ShieldCarryA
