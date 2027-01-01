import Mathlib
import Collatz.Community.Ledger.B17D7Merging
import Collatz.Community.Ledger.Row314RepriceLower

namespace CollatzConjecture.B17D7ShieldDirect

open B17D7Merging (d7Form bForm)
open Row314RepriceLower (DirectImages)

/-! B17 D7 Shield stage 2a (delegate lean-d2b274b70ee3 part (1),
source note n-caf182db73; exact mirror
audit/verify_lean_d_b17_d7_shield_direct.py ALL PASS).

Proved here: the abstract gcd-obstruction criterion for two affine
forms to be disjoint; OwnOne residues and O < D < B coefficient
bounds for D7 and D0; and that neither D7(w) nor D0(w) lies on any
of the 44 direct Shield rays (Row314RepriceLower.DirectImages), for
every w. NOT proved here: the carry/transition catalogue reflection
(11155 carry + 576 transition gates) and hence full Shield-freeness
off the four D7 gate classes; that remains open on the part and is
delegated as shard work. No statement is weakened: the direct-ray
component is proved for all w, with no gate-class exception needed. -/

/-- The D0 cheaper primitive at 2006. -/
def d0Form (w : ℕ) : ℕ := 1750172050 + 5435817984 * w

/-- Gcd obstruction: if a common divisor `d` of the two slopes
separates the two constants modulo `d`, the affine forms never meet.
This is the criterion each catalogue gate must be checked against;
a gate meeting `a + m*w` forces `a ≡ c [MOD gcd m s]`. -/
theorem affine_disjoint_of_mod_ne {a m c s d : ℕ}
    (hm : d ∣ m) (hs : d ∣ s) (h : a % d ≠ c % d) (w t : ℕ) :
    a + m * w ≠ c + s * t := by
  intro heq
  apply h
  have h1 : a + m * w ≡ a [MOD d] := by
    have hmw : m * w ≡ 0 [MOD d] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm w)
    simpa using (Nat.ModEq.refl a).add hmw
  have h2 : c + s * t ≡ c [MOD d] := by
    have hst : s * t ≡ 0 [MOD d] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hs t)
    simpa using (Nat.ModEq.refl c).add hst
  have h3 : a ≡ c [MOD d] := h1.symm.trans (heq ▸ h2)
  exact h3

/-- OwnOne residues for D7: constant 82 mod 576, slope 0 mod 147456,
constant not 65170 mod 147456, and D7 ≡ 1 mod 9. -/
theorem d7_ownOne (w : ℕ) :
    d7Form w % 576 = 82 ∧ d7Form w % 147456 ≠ 65170 ∧
      d7Form w % 9 = 1 := by
  unfold d7Form
  refine ⟨by omega, by omega, by omega⟩

/-- OwnOne residues for D0, same form. -/
theorem d0_ownOne (w : ℕ) :
    d0Form w % 576 = 82 ∧ d0Form w % 147456 ≠ 65170 ∧
      d0Form w % 9 = 1 := by
  unfold d0Form
  refine ⟨by omega, by omega, by omega⟩

/-- O < D0 < B for every w (D7 case is `B17D7Merging.d7_between`). -/
theorem d0_between (w : ℕ) :
    1442098 + 4478976 * w < d0Form w ∧ d0Form w < bForm w := by
  unfold d0Form bForm
  constructor <;> omega

/-- Every direct Shield ray is separated from the D7 constant modulo
8192 (uniform modulus: 8192 divides every ray slope and the D7 slope,
and no ray constant is 7314 mod 8192).  Casing on a generic index
avoids the dependent-elimination equation failure that casing
directly on `DirectImages (d7Form w)` hits at ray0. -/
theorem direct_mod8192_ne_d7 {x : ℕ} (h : DirectImages x) :
    x % 8192 ≠ 7314 := by
  cases h <;> omega

/-- Every direct Shield ray is separated from the D0 constant modulo
8192 (no ray constant is 402 mod 8192). -/
theorem direct_mod8192_ne_d0 {x : ℕ} (h : DirectImages x) :
    x % 8192 ≠ 402 := by
  cases h <;> omega

/-- D7 avoids every direct Shield ray, for every w. -/
theorem d7_not_direct (w : ℕ) : ¬ DirectImages (d7Form w) := by
  intro h
  exact direct_mod8192_ne_d7 h (by unfold d7Form; omega)

/-- D0 avoids every direct Shield ray, for every w. -/
theorem d0_not_direct (w : ℕ) : ¬ DirectImages (d0Form w) := by
  intro h
  exact direct_mod8192_ne_d0 h (by unfold d0Form; omega)

/-- The four D7 gate classes have total density 46 / 129140163:
two classes mod 14348907, one mod 4782969, one mod 129140163. -/
theorem d7_gate_density :
    (2 : ℚ) / 14348907 + 1 / 4782969 + 1 / 129140163
      = 46 / 129140163 := by
  norm_num

end CollatzConjecture.B17D7ShieldDirect
