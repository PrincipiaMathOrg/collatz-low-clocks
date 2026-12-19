import Mathlib
import Collatz.Community.Ledger.B17D7ShieldDirect
import Collatz.Community.Ledger.Row314FootData014
import Collatz.Community.Ledger.Row314FootData015
import Collatz.Community.Ledger.Row314FootData016
import Collatz.Community.Ledger.Row314FootData017
import Collatz.Community.Ledger.Row314FootData018
import Collatz.Community.Ledger.Row314FootData019
import Collatz.Community.Ledger.Row314FootData020

namespace CollatzConjecture.B17D7ShieldCarryC

/-! Carry catalogue batch C (lean-d, stage 2c of lean-d2b274b70ee3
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

theorem b729_315_obstructed :
    (b729_315.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_329_obstructed :
    (b729_329.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_335_obstructed :
    (b729_335.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_341_obstructed :
    (b729_341.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_358_obstructed :
    (b729_358.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_367_obstructed :
    (b729_367.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_398_obstructed :
    (b729_398.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_409_obstructed :
    (b729_409.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_416_obstructed :
    (b729_416.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_462_obstructed :
    (b729_462.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_476_obstructed :
    (b729_476.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_491_obstructed :
    (b729_491.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_531_obstructed :
    (b729_531.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_558_obstructed :
    (b729_558.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_572_obstructed :
    (b729_572.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_578_obstructed :
    (b729_578.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_584_obstructed :
    (b729_584.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_610_obstructed :
    (b729_610.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_641_obstructed :
    (b729_641.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_652_obstructed :
    (b729_652.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_656_obstructed :
    (b729_656.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_659_obstructed :
    (b729_659.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_705_obstructed :
    (b729_705.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_719_obstructed :
    (b729_719.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_21_obstructed :
    (b2187_21.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_317_obstructed :
    (b2187_317.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_492_obstructed :
    (b2187_492.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_666_obstructed :
    (b2187_666.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_724_obstructed :
    (b2187_724.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_750_obstructed :
    (b2187_750.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_849_obstructed :
    (b2187_849.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_889_obstructed :
    (b2187_889.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_920_obstructed :
    (b2187_920.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1046_obstructed :
    (b2187_1046.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1395_obstructed :
    (b2187_1395.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1453_obstructed :
    (b2187_1453.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1479_obstructed :
    (b2187_1479.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1578_obstructed :
    (b2187_1578.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1618_obstructed :
    (b2187_1618.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1775_obstructed :
    (b2187_1775.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1950_obstructed :
    (b2187_1950.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2124_obstructed :
    (b2187_2124.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2182_obstructed :
    (b2187_2182.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_263_obstructed :
    (b6561_263.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_290_obstructed :
    (b6561_290.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_342_obstructed :
    (b6561_342.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_600_obstructed :
    (b6561_600.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_843_obstructed :
    (b6561_843.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_858_obstructed :
    (b6561_858.all fun g => decide (obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧ (obstructed 777854098 2415919104 g.form.constant g.form.slope ∨ (g.form.constant = 6230707858 ∧ g.form.slope = 5509980288)))) = true := by decide
theorem b6561_1100_obstructed :
    (b6561_1100.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1617_obstructed :
    (b6561_1617.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1959_obstructed :
    (b6561_1959.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2367_obstructed :
    (b6561_2367.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2450_obstructed :
    (b6561_2450.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2477_obstructed :
    (b6561_2477.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2529_obstructed :
    (b6561_2529.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2787_obstructed :
    (b6561_2787.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2889_obstructed :
    (b6561_2889.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3045_obstructed :
    (b6561_3045.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3287_obstructed :
    (b6561_3287.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3665_obstructed :
    (b6561_3665.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4637_obstructed :
    (b6561_4637.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4664_obstructed :
    (b6561_4664.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4974_obstructed :
    (b6561_4974.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5076_obstructed :
    (b6561_5076.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5217_obstructed :
    (b6561_5217.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5232_obstructed :
    (b6561_5232.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5474_obstructed :
    (b6561_5474.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5852_obstructed :
    (b6561_5852.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_431_obstructed :
    (b19683_431.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_501_obstructed :
    (b19683_501.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_560_obstructed :
    (b19683_560.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_639_obstructed :
    (b19683_639.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_799_obstructed :
    (b19683_799.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_1028_obstructed :
    (b19683_1028.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_1092_obstructed :
    (b19683_1092.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_1695_obstructed :
    (b19683_1695.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_2243_obstructed :
    (b19683_2243.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_2618_obstructed :
    (b19683_2618.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_2748_obstructed :
    (b19683_2748.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_3208_obstructed :
    (b19683_3208.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_3215_obstructed :
    (b19683_3215.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_3258_obstructed :
    (b19683_3258.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_3279_obstructed :
    (b19683_3279.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_3657_obstructed :
    (b19683_3657.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_3882_obstructed :
    (b19683_3882.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_3903_obstructed :
    (b19683_3903.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_4068_obstructed :
    (b19683_4068.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_4430_obstructed :
    (b19683_4430.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_4875_obstructed :
    (b19683_4875.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_5445_obstructed :
    (b19683_5445.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_5645_obstructed :
    (b19683_5645.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_5908_obstructed :
    (b19683_5908.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_6069_obstructed :
    (b19683_6069.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_6174_obstructed :
    (b19683_6174.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_6255_obstructed :
    (b19683_6255.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_6617_obstructed :
    (b19683_6617.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_6992_obstructed :
    (b19683_6992.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_7062_obstructed :
    (b19683_7062.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_7121_obstructed :
    (b19683_7121.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_7200_obstructed :
    (b19683_7200.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_7360_obstructed :
    (b19683_7360.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_7470_obstructed :
    (b19683_7470.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_7589_obstructed :
    (b19683_7589.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_7653_obstructed :
    (b19683_7653.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_8256_obstructed :
    (b19683_8256.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_8277_obstructed :
    (b19683_8277.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_8804_obstructed :
    (b19683_8804.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_9179_obstructed :
    (b19683_9179.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_9249_obstructed :
    (b19683_9249.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_9309_obstructed :
    (b19683_9309.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_9776_obstructed :
    (b19683_9776.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_9840_obstructed :
    (b19683_9840.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_10218_obstructed :
    (b19683_10218.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_10443_obstructed :
    (b19683_10443.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_10464_obstructed :
    (b19683_10464.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_10629_obstructed :
    (b19683_10629.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_10748_obstructed :
    (b19683_10748.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_10991_obstructed :
    (b19683_10991.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_11436_obstructed :
    (b19683_11436.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_12006_obstructed :
    (b19683_12006.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_12206_obstructed :
    (b19683_12206.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_12469_obstructed :
    (b19683_12469.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_12630_obstructed :
    (b19683_12630.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_12735_obstructed :
    (b19683_12735.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_12816_obstructed :
    (b19683_12816.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_13178_obstructed :
    (b19683_13178.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_13553_obstructed :
    (b19683_13553.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_13623_obstructed :
    (b19683_13623.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_13682_obstructed :
    (b19683_13682.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_13921_obstructed :
    (b19683_13921.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_14150_obstructed :
    (b19683_14150.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_14214_obstructed :
    (b19683_14214.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_14817_obstructed :
    (b19683_14817.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_15365_obstructed :
    (b19683_15365.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_15608_obstructed :
    (b19683_15608.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_15740_obstructed :
    (b19683_15740.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_15810_obstructed :
    (b19683_15810.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_15870_obstructed :
    (b19683_15870.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_16337_obstructed :
    (b19683_16337.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_16380_obstructed :
    (b19683_16380.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_16401_obstructed :
    (b19683_16401.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_16779_obstructed :
    (b19683_16779.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_17004_obstructed :
    (b19683_17004.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_17190_obstructed :
    (b19683_17190.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_17552_obstructed :
    (b19683_17552.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_17795_obstructed :
    (b19683_17795.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_17997_obstructed :
    (b19683_17997.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_18567_obstructed :
    (b19683_18567.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_18767_obstructed :
    (b19683_18767.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_19030_obstructed :
    (b19683_19030.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_19191_obstructed :
    (b19683_19191.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_19212_obstructed :
    (b19683_19212.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_19296_obstructed :
    (b19683_19296.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_19377_obstructed :
    (b19683_19377.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_35_obstructed :
    (b729_35.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_60_obstructed :
    (b729_60.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_105_obstructed :
    (b729_105.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_141_obstructed :
    (b729_141.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_278_obstructed :
    (b729_278.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_303_obstructed :
    (b729_303.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_348_obstructed :
    (b729_348.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_384_obstructed :
    (b729_384.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_521_obstructed :
    (b729_521.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_546_obstructed :
    (b729_546.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_591_obstructed :
    (b729_591.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b729_627_obstructed :
    (b729_627.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_115_obstructed :
    (b2187_115.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_545_obstructed :
    (b2187_545.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_601_obstructed :
    (b2187_601.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_844_obstructed :
    (b2187_844.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1142_obstructed :
    (b2187_1142.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1274_obstructed :
    (b2187_1274.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1330_obstructed :
    (b2187_1330.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_1573_obstructed :
    (b2187_1573.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b2187_2059_obstructed :
    (b2187_2059.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_160_obstructed :
    (b6561_160.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_191_obstructed :
    (b6561_191.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_1649_obstructed :
    (b6561_1649.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2307_obstructed :
    (b6561_2307.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2378_obstructed :
    (b6561_2378.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3408_obstructed :
    (b6561_3408.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_3836_obstructed :
    (b6561_3836.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4494_obstructed :
    (b6561_4494.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4534_obstructed :
    (b6561_4534.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4565_obstructed :
    (b6561_4565.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_5595_obstructed :
    (b6561_5595.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_6023_obstructed :
    (b6561_6023.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_180_obstructed :
    (b19683_180.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_702_obstructed :
    (b19683_702.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_992_obstructed :
    (b19683_992.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_1478_obstructed :
    (b19683_1478.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_3030_obstructed :
    (b19683_3030.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_3804_obstructed :
    (b19683_3804.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_4146_obstructed :
    (b19683_4146.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_4554_obstructed :
    (b19683_4554.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_4716_obstructed :
    (b19683_4716.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_5991_obstructed :
    (b19683_5991.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_6333_obstructed :
    (b19683_6333.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_6741_obstructed :
    (b19683_6741.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_7263_obstructed :
    (b19683_7263.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_7553_obstructed :
    (b19683_7553.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_8039_obstructed :
    (b19683_8039.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_9591_obstructed :
    (b19683_9591.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_10365_obstructed :
    (b19683_10365.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_10707_obstructed :
    (b19683_10707.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_11115_obstructed :
    (b19683_11115.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_11277_obstructed :
    (b19683_11277.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_12552_obstructed :
    (b19683_12552.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_12894_obstructed :
    (b19683_12894.all fun g => decide (obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧ (obstructed 777854098 2415919104 g.form.constant g.form.slope ∨ (g.form.constant = 492454744210 ∧ g.form.slope = 297538935552)))) = true := by decide
theorem b19683_13302_obstructed :
    (b19683_13302.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_13824_obstructed :
    (b19683_13824.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_14114_obstructed :
    (b19683_14114.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_16152_obstructed :
    (b19683_16152.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_16301_obstructed :
    (b19683_16301.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_16926_obstructed :
    (b19683_16926.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_17268_obstructed :
    (b19683_17268.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_17676_obstructed :
    (b19683_17676.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_17838_obstructed :
    (b19683_17838.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_18488_obstructed :
    (b19683_18488.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_19113_obstructed :
    (b19683_19113.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide

end CollatzConjecture.B17D7ShieldCarryC
