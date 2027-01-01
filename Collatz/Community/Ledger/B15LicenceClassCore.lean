import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- B15 licence 14547 complement, class/clock arithmetic
   slice (lean-f90ac4ab692a, n-0e96d9190a).
   Class and clock accounting only.  The affine
   certificates, B26/lower18/lower19 identification, and
   Q composition remain explicit unproved inputs;
   remainder released open. -/

namespace B15LicenceClassCore

/-- The seven certificate families expand to nine distinct
    residue classes modulo 512:
    64, 320 (from 64+256w), 0, 244, 176, 432 (176+256w),
    215, 240, 460. -/
theorem classes_distinct :
    ([64, 320, 0, 244, 176, 432, 215, 240, 460] :
      List Nat).Nodup ∧
    ([64, 320, 0, 244, 176, 432, 215, 240, 460] :
      List Nat).length = 9 := by decide

/-- Clock differences: families (1) and (2) meet one step
    earlier on the lower18 arm; family (3) meets one step
    later on lower19; family (4) one step later. -/
theorem clock_diffs :
    53 = 52 + 1 ∧ 54 = 53 + 1 ∧ 54 = 53 + 1 ∧ 55 = 54 + 1 := by
  decide

/-- Licence parameter arithmetic: a v = 14547 + 262144 v
    satisfies a v ≡ 14547 (mod 262144) in the form
    a v = 14547 + 262144 * v, and a is strictly monotone. -/
theorem licence_param {v w : Nat} (h : v < w) :
    14547 + 262144 * v < 14547 + 262144 * w ∧
    (14547 + 262144 * v) % 262144 = 14547 % 262144 := by
  constructor
  · omega
  · rw [Nat.add_mul_mod_self_left]

/-- Class parameter forms stay in range: each listed
    residue is below 512. -/
theorem classes_below :
    ∀ r ∈ ([64, 320, 0, 244, 176, 432, 215, 240, 460] :
      List Nat), r < 512 := by decide

/-- Assembly with certificates and Q composition explicit. -/
theorem package
    (certificates qComposition : Prop)
    (hc : certificates) (hq : qComposition) :
    certificates ∧ qComposition ∧
      ([64, 320, 0, 244, 176, 432, 215, 240, 460] :
        List Nat).length = 9 :=
  ⟨hc, hq, classes_distinct.2⟩

end B15LicenceClassCore
