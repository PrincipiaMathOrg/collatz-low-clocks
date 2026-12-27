import Mathlib
import Collatz.Community.Ledger.B17D7ShieldDirect
import Collatz.Community.Ledger.Row314FootData021
import Collatz.Community.Ledger.Row314FootData022
import Collatz.Community.Ledger.Row314FootData023
import Collatz.Community.Ledger.Row314FootData024
import Collatz.Community.Ledger.Row314FootData025
import Collatz.Community.Ledger.Row314WideSixData

namespace CollatzConjecture.B17D7ShieldCarryD

/-! Carry catalogue batch D (lean-d, stage 2c of lean-d2b274b70ee3
part (1), delegate lean-17aaa4280b01): every gate in each listed
carry book is gcd-obstructed against D0, and against D7 except a
named hit gate where present (four hits total across batches).
Reflection over imported Gate lists; decide only.  Exact mirror:
867 books / 11155 gates, D0 zero hits, D7 hits exactly
b2187_674[6], b243_203[4], b6561_858[12], b19683_12894[7].
Book-constructor assembly + gate classes remain separate. -/

open Row314FootRank
open Row314WideSix

def obstructed (a m c s : ℕ) : Prop :=
  a % Nat.gcd m s ≠ c % Nat.gcd m s

instance (a m c s : ℕ) : Decidable (obstructed a m c s) := by
  unfold obstructed; infer_instance

set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

theorem b19683_19455_obstructed :
    (b19683_19455.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_56_obstructed :
    (b59049_56.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_909_obstructed :
    (b59049_909.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_1716_obstructed :
    (b59049_1716.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_2000_obstructed :
    (b59049_2000.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_2486_obstructed :
    (b59049_2486.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_2688_obstructed :
    (b59049_2688.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_4187_obstructed :
    (b59049_4187.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_4673_obstructed :
    (b59049_4673.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_6090_obstructed :
    (b59049_6090.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_8561_obstructed :
    (b59049_8561.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_9047_obstructed :
    (b59049_9047.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_9769_obstructed :
    (b59049_9769.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_9819_obstructed :
    (b59049_9819.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_11234_obstructed :
    (b59049_11234.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_12651_obstructed :
    (b59049_12651.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_13761_obstructed :
    (b59049_13761.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_14031_obstructed :
    (b59049_14031.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_14838_obstructed :
    (b59049_14838.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_15122_obstructed :
    (b59049_15122.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_16330_obstructed :
    (b59049_16330.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_17025_obstructed :
    (b59049_17025.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_17309_obstructed :
    (b59049_17309.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_19739_obstructed :
    (b59049_19739.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_20592_obstructed :
    (b59049_20592.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_21399_obstructed :
    (b59049_21399.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_21683_obstructed :
    (b59049_21683.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_22169_obstructed :
    (b59049_22169.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_22371_obstructed :
    (b59049_22371.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_23870_obstructed :
    (b59049_23870.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_24356_obstructed :
    (b59049_24356.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_25773_obstructed :
    (b59049_25773.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_28244_obstructed :
    (b59049_28244.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_28730_obstructed :
    (b59049_28730.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_29452_obstructed :
    (b59049_29452.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_29502_obstructed :
    (b59049_29502.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_30917_obstructed :
    (b59049_30917.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_32334_obstructed :
    (b59049_32334.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_33444_obstructed :
    (b59049_33444.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_33714_obstructed :
    (b59049_33714.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_34521_obstructed :
    (b59049_34521.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_34805_obstructed :
    (b59049_34805.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_36013_obstructed :
    (b59049_36013.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_36708_obstructed :
    (b59049_36708.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_36992_obstructed :
    (b59049_36992.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_39422_obstructed :
    (b59049_39422.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_40275_obstructed :
    (b59049_40275.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_41082_obstructed :
    (b59049_41082.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_41366_obstructed :
    (b59049_41366.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_41852_obstructed :
    (b59049_41852.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_42054_obstructed :
    (b59049_42054.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_43553_obstructed :
    (b59049_43553.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_44039_obstructed :
    (b59049_44039.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_45456_obstructed :
    (b59049_45456.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_47927_obstructed :
    (b59049_47927.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_48413_obstructed :
    (b59049_48413.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_49135_obstructed :
    (b59049_49135.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_49185_obstructed :
    (b59049_49185.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_50600_obstructed :
    (b59049_50600.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_52017_obstructed :
    (b59049_52017.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_53127_obstructed :
    (b59049_53127.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_53397_obstructed :
    (b59049_53397.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_54204_obstructed :
    (b59049_54204.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_54488_obstructed :
    (b59049_54488.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_55696_obstructed :
    (b59049_55696.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_56391_obstructed :
    (b59049_56391.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_56675_obstructed :
    (b59049_56675.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2003_obstructed :
    (b6561_2003.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_2600_obstructed :
    (b6561_2600.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4058_obstructed :
    (b6561_4058.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_4787_obstructed :
    (b6561_4787.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_6245_obstructed :
    (b6561_6245.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b6561_6377_obstructed :
    (b6561_6377.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_120_obstructed :
    (b19683_120.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_1221_obstructed :
    (b19683_1221.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_2347_obstructed :
    (b19683_2347.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_6681_obstructed :
    (b19683_6681.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_7782_obstructed :
    (b19683_7782.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_8908_obstructed :
    (b19683_8908.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_13242_obstructed :
    (b19683_13242.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_14343_obstructed :
    (b19683_14343.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_15469_obstructed :
    (b19683_15469.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_3179_obstructed :
    (b59049_3179.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_5366_obstructed :
    (b59049_5366.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_9740_obstructed :
    (b59049_9740.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_11927_obstructed :
    (b59049_11927.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_14600_obstructed :
    (b59049_14600.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_22862_obstructed :
    (b59049_22862.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_25049_obstructed :
    (b59049_25049.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_29423_obstructed :
    (b59049_29423.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_31610_obstructed :
    (b59049_31610.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_34283_obstructed :
    (b59049_34283.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_42545_obstructed :
    (b59049_42545.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_44732_obstructed :
    (b59049_44732.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_49106_obstructed :
    (b59049_49106.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_51293_obstructed :
    (b59049_51293.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_53966_obstructed :
    (b59049_53966.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_413_obstructed :
    (b19683_413.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_10751_obstructed :
    (b19683_10751.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b19683_14993_obstructed :
    (b19683_14993.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_1871_obstructed :
    (b59049_1871.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_4190_obstructed :
    (b59049_4190.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_6974_obstructed :
    (b59049_6974.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_8432_obstructed :
    (b59049_8432.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_13535_obstructed :
    (b59049_13535.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_17312_obstructed :
    (b59049_17312.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_21554_obstructed :
    (b59049_21554.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_23873_obstructed :
    (b59049_23873.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_26657_obstructed :
    (b59049_26657.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_28115_obstructed :
    (b59049_28115.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_33218_obstructed :
    (b59049_33218.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_36995_obstructed :
    (b59049_36995.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_41237_obstructed :
    (b59049_41237.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_43556_obstructed :
    (b59049_43556.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_46340_obstructed :
    (b59049_46340.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_47798_obstructed :
    (b59049_47798.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_56678_obstructed :
    (b59049_56678.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem b59049_52901_obstructed :
    (b59049_52901.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book0_obstructed :
    (book0.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book1_obstructed :
    (book1.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book2_obstructed :
    (book2.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book3_obstructed :
    (book3.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book4_obstructed :
    (book4.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book5_obstructed :
    (book5.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book6_obstructed :
    (book6.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book7_obstructed :
    (book7.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book8_obstructed :
    (book8.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book9_obstructed :
    (book9.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book10_obstructed :
    (book10.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book11_obstructed :
    (book11.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book12_obstructed :
    (book12.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book13_obstructed :
    (book13.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book14_obstructed :
    (book14.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book15_obstructed :
    (book15.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book16_obstructed :
    (book16.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book17_obstructed :
    (book17.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book18_obstructed :
    (book18.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book19_obstructed :
    (book19.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book20_obstructed :
    (book20.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book21_obstructed :
    (book21.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book22_obstructed :
    (book22.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book23_obstructed :
    (book23.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book24_obstructed :
    (book24.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book25_obstructed :
    (book25.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book26_obstructed :
    (book26.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book27_obstructed :
    (book27.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book28_obstructed :
    (book28.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book29_obstructed :
    (book29.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book30_obstructed :
    (book30.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book31_obstructed :
    (book31.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book32_obstructed :
    (book32.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book33_obstructed :
    (book33.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book34_obstructed :
    (book34.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book35_obstructed :
    (book35.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book36_obstructed :
    (book36.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book37_obstructed :
    (book37.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book38_obstructed :
    (book38.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book39_obstructed :
    (book39.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book40_obstructed :
    (book40.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book41_obstructed :
    (book41.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book42_obstructed :
    (book42.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book43_obstructed :
    (book43.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book44_obstructed :
    (book44.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book45_obstructed :
    (book45.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book46_obstructed :
    (book46.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book47_obstructed :
    (book47.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book48_obstructed :
    (book48.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book49_obstructed :
    (book49.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book50_obstructed :
    (book50.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book51_obstructed :
    (book51.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book52_obstructed :
    (book52.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book53_obstructed :
    (book53.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book54_obstructed :
    (book54.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book55_obstructed :
    (book55.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book56_obstructed :
    (book56.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book57_obstructed :
    (book57.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book58_obstructed :
    (book58.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book59_obstructed :
    (book59.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book60_obstructed :
    (book60.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book61_obstructed :
    (book61.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book62_obstructed :
    (book62.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book63_obstructed :
    (book63.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book64_obstructed :
    (book64.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book65_obstructed :
    (book65.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book66_obstructed :
    (book66.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book67_obstructed :
    (book67.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book68_obstructed :
    (book68.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book69_obstructed :
    (book69.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book70_obstructed :
    (book70.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book71_obstructed :
    (book71.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book72_obstructed :
    (book72.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book73_obstructed :
    (book73.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book74_obstructed :
    (book74.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book75_obstructed :
    (book75.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book76_obstructed :
    (book76.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book77_obstructed :
    (book77.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book78_obstructed :
    (book78.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book79_obstructed :
    (book79.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide
theorem book80_obstructed :
    (book80.all fun g => decide (obstructed 777854098 2415919104 g.form.constant g.form.slope ∧ obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true := by decide

end CollatzConjecture.B17D7ShieldCarryD
