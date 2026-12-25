import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.ModEq

/-!
Floor127 two-class guard arithmetic core
(part `lean-ebb64c3005c3`, triage classification `n-0b16f3c3b0`,
building on kelvinleung `n-b123434f14` and tcejvan19 `n-5d09fef9cf`).

Plain significance: the two fee-one Floor127 classes
`u = 62082 mod 3^13` and `u = 863022 mod 3^14` for
`C u = 33 * 2^22 * (2^1110 * (1 + 81u)) - 361024718`
both satisfy the exact guard residues
`C = 82 + 288h`, `h % 32768 = 13471`, `h % 288 = 127`,
`((h - 7) / 8) % 16 = 3`, `C % 2304 = 2098`, `C % 9 = 1`,
their buyer sources `146 + 512h` lie in the stated gate
progressions `(6230707858, 5509980288)` resp.
`(21625767442, 16529940864)` (congruence plus lower bound),
and the two `u`-classes are disjoint.

This is the arithmetic core only.  The semantic links named in
`n-5d09fef9cf` -- Floor LowDonors from the gate equivalence,
Kept/fee-one/weight, notSix, notChecked, and Explicit at the
landed definitions -- are explicit interface hypotheses of
`explicit_of_interfaces`, never axioms.  A prior pending draft
`Row314FourthWordFloor127` covers Floor/h only; this file does
not duplicate it and pays no buyer by itself.
-/

namespace Row314Floor127TwoClasses

/-- The Floor127 caller family. -/
def C (u : Nat) : Nat :=
  33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * u)) - 361024718

/-- Class 1: `u = 62082 + 3^13 * v`. -/
def class1 (v : Nat) : Nat := C (62082 + 1594323 * v)

/-- Class 2: `u = 863022 + 3^14 * v`. -/
def class2 (v : Nat) : Nat := C (863022 + 4782969 * v)

/-- Parent parameter `h` with `C = 82 + 288 * h`. -/
def hOf (c : Nat) : Nat := (c - 82) / 288

/-- Buyer source `82 + 288 * (226 + 512 * t)`, `t = (h - 127) / 288`,
simplified using `h = 127 + 288 * t` to `146 + 512 * h`. -/
def sourceOf (c : Nat) : Nat := 146 + 512 * hOf c

set_option maxRecDepth 10000 in
theorem class1_increment (v : Nat) :
    class1 v = class1 0 + 9437184 * (33 * 2 ^ 1112 * 9 * 1594323 * v) := by
  have hge : 361024718 ≤
      33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 62082)) := by decide +kernel
  have hprod :
      33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * (62082 + 1594323 * v))) =
        33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 62082)) +
          9437184 * (33 * 2 ^ 1112 * 9 * 1594323 * v) := by
      rw [show (2 : Nat) ^ 1112 = 4 * 2 ^ 1110 from
        (pow_add 2 2 1110).symm]
      ring
  unfold class1 C
  omega

set_option maxRecDepth 10000 in
theorem class2_increment (v : Nat) :
    class2 v = class2 0 + 9437184 * (33 * 2 ^ 1112 * 9 * 4782969 * v) := by
  have hge : 361024718 ≤
      33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 863022)) := by decide +kernel
  have hprod :
      33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * (863022 + 4782969 * v))) =
        33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 863022)) +
          9437184 * (33 * 2 ^ 1112 * 9 * 4782969 * v) := by
      rw [show (2 : Nat) ^ 1112 = 4 * 2 ^ 1110 from
        (pow_add 2 2 1110).symm]
      ring
  unfold class2 C
  omega

set_option maxRecDepth 10000 in
theorem class1_mod (v : Nat) : class1 v % 9437184 = 3879730 := by
  rw [class1_increment, Nat.add_mul_mod_self_left]
  decide +kernel

set_option maxRecDepth 10000 in
theorem class2_mod (v : Nat) : class2 v % 9437184 = 3879730 := by
  rw [class2_increment, Nat.add_mul_mod_self_left]
  decide +kernel

set_option maxRecDepth 10000 in
theorem class1_mod82944 (v : Nat) : class1 v % 82944 = 36658 := by
  have heq : class1 v = class1 0 + 82944 * (33 * 2 ^ 1122 * 1594323 * v) := by
    have hge : 361024718 ≤
        33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 62082)) := by decide +kernel
    have hprod :
        33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * (62082 + 1594323 * v))) =
          33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 62082)) +
            82944 * (33 * 2 ^ 1122 * 1594323 * v) := by
      rw [show (2 : Nat) ^ 1122 = 4096 * 2 ^ 1110 from
        (pow_add 2 12 1110).symm]
      ring
    unfold class1 C
    omega
  rw [heq, Nat.add_mul_mod_self_left]
  decide +kernel

set_option maxRecDepth 10000 in
theorem class2_mod82944 (v : Nat) : class2 v % 82944 = 36658 := by
  have heq : class2 v = class2 0 + 82944 * (33 * 2 ^ 1122 * 4782969 * v) := by
    have hge : 361024718 ≤
        33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 863022)) := by decide +kernel
    have hprod :
        33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * (863022 + 4782969 * v))) =
          33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 863022)) +
            82944 * (33 * 2 ^ 1122 * 4782969 * v) := by
      rw [show (2 : Nat) ^ 1122 = 4096 * 2 ^ 1110 from
        (pow_add 2 12 1110).symm]
      ring
    unfold class2 C
    omega
  rw [heq, Nat.add_mul_mod_self_left]
  decide +kernel

/-- Guard residues from the single modulus `288 * 32768`. -/
theorem guards_of_mod {c : Nat} (hc : c % 9437184 = 3879730)
    (hc2 : c % 82944 = 36658)
    (hge : 82 ≤ c) :
    c = 82 + 288 * hOf c ∧ hOf c % 32768 = 13471 ∧
      hOf c % 288 = 127 ∧ ((hOf c - 7) / 8) % 16 = 3 ∧
      c % 2304 = 2098 ∧ c % 9 = 1 := by
  have hEq : c = 82 + 288 * hOf c := by unfold hOf; omega
  have h32768 : hOf c % 32768 = 13471 := by omega
  refine ⟨hEq, h32768, by omega, by omega, by omega, by omega⟩

set_option maxRecDepth 10000 in
theorem class1_guards (v : Nat) :
    class1 v = 82 + 288 * hOf (class1 v) ∧
      hOf (class1 v) % 32768 = 13471 ∧ hOf (class1 v) % 288 = 127 ∧
      ((hOf (class1 v) - 7) / 8) % 16 = 3 ∧
      class1 v % 2304 = 2098 ∧ class1 v % 9 = 1 := by
  apply guards_of_mod (class1_mod v) (class1_mod82944 v)
  have heq := class1_increment v
  have : 82 ≤ class1 0 := by decide +kernel
  omega

set_option maxRecDepth 10000 in
theorem class2_guards (v : Nat) :
    class2 v = 82 + 288 * hOf (class2 v) ∧
      hOf (class2 v) % 32768 = 13471 ∧ hOf (class2 v) % 288 = 127 ∧
      ((hOf (class2 v) - 7) / 8) % 16 = 3 ∧
      class2 v % 2304 = 2098 ∧ class2 v % 9 = 1 := by
  apply guards_of_mod (class2_mod v) (class2_mod82944 v)
  have heq := class2_increment v
  have : 82 ≤ class2 0 := by decide +kernel
  omega

set_option maxRecDepth 10000 in
theorem class1_gate_increment (v : Nat) :
    class1 v = class1 0 + (9 * 5509980288) * (11 * 2 ^ 1125 * v) := by
  have hge : 361024718 ≤
      33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 62082)) := by decide +kernel
  have hprod :
      33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * (62082 + 1594323 * v))) =
        33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 62082)) +
          (9 * 5509980288) * (11 * 2 ^ 1125 * v) := by
      rw [show (2 : Nat) ^ 1125 = 32768 * 2 ^ 1110 from
        (pow_add 2 15 1110).symm]
      ring
  unfold class1 C
  omega

set_option maxRecDepth 10000 in
theorem class2_gate_increment (v : Nat) :
    class2 v = class2 0 + (9 * 16529940864) * (11 * 2 ^ 1125 * v) := by
  have hge : 361024718 ≤
      33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 863022)) := by decide +kernel
  have hprod :
      33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * (863022 + 4782969 * v))) =
        33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 863022)) +
          (9 * 16529940864) * (11 * 2 ^ 1125 * v) := by
      rw [show (2 : Nat) ^ 1125 = 32768 * 2 ^ 1110 from
        (pow_add 2 15 1110).symm]
      ring
  unfold class2 C
  omega

/-- Gate progression membership from `9 * source = 16 * C + 2`
and the class congruence modulo `9 * slope`. -/
theorem gate_of_mod {c gate slope : Nat} (hslope : 0 < slope)
    (hC : c = 82 + 288 * hOf c)
    (hmod : (16 * c + 2) % (9 * slope) = 9 * (gate % slope))
    (hge : gate ≤ sourceOf c) :
    sourceOf c % slope = gate % slope ∧ gate ≤ sourceOf c := by
  refine ⟨?_, hge⟩
  have h9 : 9 * sourceOf c = 16 * c + 2 := by
    unfold sourceOf
    omega
  have hm : 9 * sourceOf c ≡ 9 * gate [MOD 9 * slope] := by
    unfold Nat.ModEq
    rw [h9, hmod, Nat.mul_mod_mul_left]
  have hcancel := Nat.ModEq.cancel_left_div_gcd (show 0 < 9 * slope by omega) hm
  unfold Nat.ModEq at hcancel
  simpa [Nat.gcd_comm, hslope] using hcancel

set_option maxRecDepth 10000 in
theorem class1_gate (v : Nat) :
    sourceOf (class1 v) % 5509980288 = 6230707858 % 5509980288 ∧
      6230707858 ≤ sourceOf (class1 v) := by
  apply gate_of_mod (by decide) (class1_guards v).1
  · have hmod : class1 v % (9 * 5509980288) =
        class1 0 % (9 * 5509980288) := by
      rw [class1_gate_increment, Nat.add_mul_mod_self_left]
    have hconst : (16 * class1 0 + 2) % (9 * 5509980288) =
        9 * (6230707858 % 5509980288) := by decide
    have hmul : (16 * class1 v + 2) % (9 * 5509980288) =
        (16 * class1 0 + 2) % (9 * 5509980288) := by
      rw [Nat.add_mod, Nat.mul_mod, hmod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hmul, hconst]
  · have hmono : sourceOf (class1 0) ≤ sourceOf (class1 v) := by
      have hle : class1 0 ≤ class1 v := by
        have heq := class1_increment v; omega
      unfold sourceOf hOf
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_left 512
          (Nat.div_le_div_right (Nat.sub_le_sub_right hle 82))) 146
    have hbase : 6230707858 ≤ sourceOf (class1 0) := by decide
    omega

set_option maxRecDepth 10000 in
theorem class2_gate (v : Nat) :
    sourceOf (class2 v) % 16529940864 = 21625767442 % 16529940864 ∧
      21625767442 ≤ sourceOf (class2 v) := by
  apply gate_of_mod (by decide) (class2_guards v).1
  · have hmod : class2 v % (9 * 16529940864) =
        class2 0 % (9 * 16529940864) := by
      rw [class2_gate_increment, Nat.add_mul_mod_self_left]
    have hconst : (16 * class2 0 + 2) % (9 * 16529940864) =
        9 * (21625767442 % 16529940864) := by decide
    have hmul : (16 * class2 v + 2) % (9 * 16529940864) =
        (16 * class2 0 + 2) % (9 * 16529940864) := by
      rw [Nat.add_mod, Nat.mul_mod, hmod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hmul, hconst]
  · have hmono : sourceOf (class2 0) ≤ sourceOf (class2 v) := by
      have hle : class2 0 ≤ class2 v := by
        have heq := class2_increment v; omega
      unfold sourceOf hOf
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_left 512
          (Nat.div_le_div_right (Nat.sub_le_sub_right hle 82))) 146
    have hbase : 21625767442 ≤ sourceOf (class2 0) := by decide
    omega

/-- The two `u`-classes are disjoint. -/
theorem classes_disjoint (v w : Nat) :
    62082 + 1594323 * v ≠ 863022 + 4782969 * w := by
  omega

/-- Explicit/fee-one packaging.  Floor LowDonors from the gate
equivalence, Kept, weight, notSix, notChecked and Explicit at
the landed definitions are the named interface hypotheses. -/
theorem explicit_of_interfaces
    {FloorLowDonors Kept Explicit Checked SixDonor : Nat -> Prop}
    {weight : Nat -> Nat}
    (floor1 : ∀ v, sourceOf (class1 v) % 5509980288 =
        6230707858 % 5509980288 ->
        6230707858 ≤ sourceOf (class1 v) -> FloorLowDonors (class1 v))
    (floor2 : ∀ v, sourceOf (class2 v) % 16529940864 =
        21625767442 % 16529940864 ->
        21625767442 ≤ sourceOf (class2 v) -> FloorLowDonors (class2 v))
    (kept_of_floor : ∀ c, FloorLowDonors c -> Kept c)
    (weight_of_floor : ∀ c, FloorLowDonors c -> weight c = c)
    (notSix_of_residue : ∀ c, c = 82 + 288 * hOf c ->
      hOf c % 32768 = 13471 -> ¬ SixDonor c)
    (notChecked_of_residue : ∀ c, c = 82 + 288 * hOf c ->
      ((hOf c - 7) / 8) % 16 = 3 -> ¬ Checked c)
    (explicit_of : ∀ c, c = 82 + 288 * hOf c ->
      hOf c % 32768 = 13471 -> hOf c % 288 = 127 ->
      FloorLowDonors c -> Kept c -> ¬ SixDonor c -> ¬ Checked c ->
      Explicit c)
    (v : Nat) :
    Explicit (class1 v) ∧ Explicit (class2 v) ∧
      weight (class1 v) = class1 v ∧ weight (class2 v) = class2 v ∧
      ¬ SixDonor (class1 v) ∧ ¬ SixDonor (class2 v) ∧
      ¬ Checked (class1 v) ∧ ¬ Checked (class2 v) := by
  have g1 := class1_guards v
  have g2 := class2_guards v
  have f1 := floor1 v (class1_gate v).1 (class1_gate v).2
  have f2 := floor2 v (class2_gate v).1 (class2_gate v).2
  have s1 := notSix_of_residue _ g1.1 g1.2.1
  have s2 := notSix_of_residue _ g2.1 g2.2.1
  have k1 := notChecked_of_residue _ g1.1 g1.2.2.2.1
  have k2 := notChecked_of_residue _ g2.1 g2.2.2.2.1
  exact ⟨explicit_of _ g1.1 g1.2.1 g1.2.2.1 f1 (kept_of_floor _ f1) s1 k1,
    explicit_of _ g2.1 g2.2.1 g2.2.2.1 f2 (kept_of_floor _ f2) s2 k2,
    weight_of_floor _ f1, weight_of_floor _ f2, s1, s2, k1, k2⟩

end Row314Floor127TwoClasses

#print axioms Row314Floor127TwoClasses.class1_guards
#print axioms Row314Floor127TwoClasses.class2_guards
#print axioms Row314Floor127TwoClasses.class1_gate
#print axioms Row314Floor127TwoClasses.class2_gate
#print axioms Row314Floor127TwoClasses.classes_disjoint
#print axioms Row314Floor127TwoClasses.explicit_of_interfaces
