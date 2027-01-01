import Mathlib
import Collatz.Community.Ledger.Row314InteriorBooks00
import Collatz.Community.Ledger.Row314InteriorBooks01
import Collatz.Community.Ledger.B17D7ShieldDirect

namespace CollatzConjecture.B17D7ShieldTransition

/-! Prototype shard (lean-d, NOT submitted): transition catalogue
71 books / 576 gates, all gcd-obstructed vs D7 and D0.
Reflection over imported Receipt lists; decide only, no axioms. -/

open Row314JointInterior
open B17D7Merging (d7Form)
open B17D7ShieldDirect (d0Form affine_disjoint_of_mod_ne)

set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

def obstructed (a m c s : ℕ) : Prop :=
  a % Nat.gcd m s ≠ c % Nat.gcd m s

instance (a m c s : ℕ) : Decidable (obstructed a m c s) := by
  unfold obstructed; infer_instance

theorem b4608_1202_obstructed :
    (b4608_1202.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b4608_2738_obstructed :
    (b4608_2738.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b13824_178_obstructed :
    (b13824_178.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b13824_10930_obstructed :
    (b13824_10930.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b13824_12466_obstructed :
    (b13824_12466.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b13824_11442_obstructed :
    (b13824_11442.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b13824_12978_obstructed :
    (b13824_12978.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b13824_4274_obstructed :
    (b13824_4274.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b13824_8882_obstructed :
    (b13824_8882.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_18610_obstructed :
    (b41472_18610.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_9394_obstructed :
    (b41472_9394.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_23218_obstructed :
    (b41472_23218.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_37042_obstructed :
    (b41472_37042.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_1714_obstructed :
    (b41472_1714.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_15538_obstructed :
    (b41472_15538.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_17074_obstructed :
    (b41472_17074.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_7858_obstructed :
    (b41472_7858.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_21682_obstructed :
    (b41472_21682.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_35506_obstructed :
    (b41472_35506.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_28338_obstructed :
    (b41472_28338.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_16050_obstructed :
    (b41472_16050.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_29874_obstructed :
    (b41472_29874.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_6834_obstructed :
    (b41472_6834.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_3762_obstructed :
    (b41472_3762.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_17586_obstructed :
    (b41472_17586.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_22194_obstructed :
    (b41472_22194.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_13490_obstructed :
    (b41472_13490.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_41138_obstructed :
    (b41472_41138.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_46258_obstructed :
    (b124416_46258.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_73906_obstructed :
    (b124416_73906.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_115378_obstructed :
    (b124416_115378.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_6322_obstructed :
    (b124416_6322.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_89266_obstructed :
    (b124416_89266.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_20146_obstructed :
    (b124416_20146.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_103090_obstructed :
    (b124416_103090.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_33970_obstructed :
    (b124416_33970.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_44722_obstructed :
    (b124416_44722.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_86194_obstructed :
    (b124416_86194.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_113842_obstructed :
    (b124416_113842.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_42162_obstructed :
    (b124416_42162.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_60594_obstructed :
    (b124416_60594.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_32946_obstructed :
    (b124416_32946.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_9906_obstructed :
    (b124416_9906.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_51378_obstructed :
    (b124416_51378.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_23730_obstructed :
    (b124416_23730.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_65202_obstructed :
    (b124416_65202.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_106674_obstructed :
    (b124416_106674.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_37554_obstructed :
    (b124416_37554.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_79026_obstructed :
    (b124416_79026.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_20658_obstructed :
    (b124416_20658.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_103602_obstructed :
    (b124416_103602.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_75954_obstructed :
    (b124416_75954.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_31410_obstructed :
    (b124416_31410.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_114354_obstructed :
    (b124416_114354.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_8370_obstructed :
    (b124416_8370.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_49842_obstructed :
    (b124416_49842.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_77490_obstructed :
    (b124416_77490.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b124416_27314_obstructed :
    (b124416_27314.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_100_obstructed :
    (b41472_100.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_9316_obstructed :
    (b41472_9316.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_23140_obstructed :
    (b41472_23140.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_2404_obstructed :
    (b41472_2404.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_30052_obstructed :
    (b41472_30052.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_34660_obstructed :
    (b41472_34660.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_19684_obstructed :
    (b41472_19684.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_33508_obstructed :
    (b41472_33508.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_10468_obstructed :
    (b41472_10468.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_31204_obstructed :
    (b41472_31204.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_12772_obstructed :
    (b41472_12772.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_26596_obstructed :
    (b41472_26596.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide
theorem b41472_40420_obstructed :
    (b41472_40420.all fun r => decide (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧ obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true := by decide


/-- Bridge: a receipt in a book whose reflection check passed is
gcd-obstructed against both D7 and D0, so neither form meets its
gate ray.  This is the consumer-facing form of the 71 reflection
facts above; the Registered-constructor assembly remains separate. -/
theorem obstructed_of_mem {book : List Row314FootInterior.Receipt}
    (hall : (book.all fun r => decide
      (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧
       obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true)
    {r : Row314FootInterior.Receipt} (hr : r ∈ book) :
    obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧
    obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope :=
  of_decide_eq_true (List.all_eq_true.mp hall r hr)

theorem d7_ne_gate_of_mem {book : List Row314FootInterior.Receipt}
    (hall : (book.all fun r => decide
      (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧
       obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true)
    {r : Row314FootInterior.Receipt} (hr : r ∈ book) (w t : ℕ) :
    d7Form w ≠ r.gate.form.constant + r.gate.form.slope * t := by
  have h := (obstructed_of_mem hall hr).1
  unfold d7Form obstructed at *
  exact affine_disjoint_of_mod_ne (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) h w t

theorem d0_ne_gate_of_mem {book : List Row314FootInterior.Receipt}
    (hall : (book.all fun r => decide
      (obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧
       obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true)
    {r : Row314FootInterior.Receipt} (hr : r ∈ book) (w t : ℕ) :
    d0Form w ≠ r.gate.form.constant + r.gate.form.slope * t := by
  have h := (obstructed_of_mem hall hr).2
  unfold d0Form obstructed at *
  exact affine_disjoint_of_mod_ne (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) h w t

end CollatzConjecture.B17D7ShieldTransition
