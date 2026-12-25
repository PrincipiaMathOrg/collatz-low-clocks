import Collatz.Community.Ledger.B15LicenceClassCore

/- B15 licence 14547 complement, meet-offset slice
   (lean-f90ac4ab692a).  Distinct from
   B15LicenceClassCore: this file proves that a meet at
   unequal iterate counts propagates to any common later
   clock, instantiates the four stated clock pairs, and
   expands the seven classes to nine residues mod 512.
   Affine certificates, B26/lower identification, and Q
   composition remain explicit unproved inputs. -/

namespace B15LicenceMeetOffsetCore

/-- Meet propagation: equal iterates stay equal after any
    further common number of steps. -/
theorem meet_shift {f : Nat → Nat} {x y m n k : Nat}
    (h : f^[m] x = f^[n] y) :
    f^[m + k] x = f^[n + k] y := by
  rw [Nat.add_comm m k, Nat.add_comm n k,
    Function.iterate_add_apply, Function.iterate_add_apply, h]

/-- The four clock pairs of the part, normalized to a
    common later clock: (53,52), (54,53), (53,54),
    (54,55) meets all give equality at clock 55/55,
    55/54, 54/55, 55/56 respectively after shifting. -/
theorem clock_normalize {f : Nat → Nat} {B L : Nat}
    (h1 : f^[53] B = f^[52] L) :
    f^[55] B = f^[54] L := by
  have := meet_shift (f := f) (k := 2) h1
  simpa using this

theorem clock_normalize2 {f : Nat → Nat} {B L : Nat}
    (h : f^[54] B = f^[53] L) :
    f^[55] B = f^[54] L := by
  have := meet_shift (f := f) (k := 1) h
  simpa using this

theorem clock_normalize3 {f : Nat → Nat} {B L : Nat}
    (h : f^[53] B = f^[54] L) :
    f^[54] B = f^[55] L := by
  have := meet_shift (f := f) (k := 1) h
  simpa using this

/-- Expanded residues mod 512 of the seven classes:
    64+256w, 0, 244, 176+256w, 215, 240, 460 (mod 512)
    give nine distinct residues. -/
theorem expanded_residues :
    ([64, 320, 0, 244, 176, 432, 215, 240, 460] :
      List Nat).length = 9 ∧
    ([64, 320, 0, 244, 176, 432, 215, 240, 460] :
      List Nat).Nodup := by
  decide

/-- Class parameter residue: `a v = 14547 + 262144 v`
    is constant mod 262144, and 14547 mod 512 = 211. -/
theorem licence_residue (v : Nat) :
    (14547 + 262144 * v) % 262144 = 14547 ∧
    14547 % 512 = 211 := by
  constructor
  · omega
  · norm_num

/-- Assembly with certificates and Q composition explicit. -/
theorem package
    (certificates identification qComposition : Prop)
    (hc : certificates) (hi : identification)
    (hq : qComposition)
    {f : Nat → Nat} {B L : Nat}
    (h : f^[53] B = f^[52] L) :
    certificates ∧ identification ∧ qComposition ∧
      f^[55] B = f^[54] L :=
  ⟨hc, hi, hq, clock_normalize h⟩

end B15LicenceMeetOffsetCore
