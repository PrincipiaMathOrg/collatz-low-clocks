import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `v₂ = 9` predecessor `Avoids946` obstruction (abstract core)

Formalizes jackrichardson's note `n-5638e352b1`, §2.  This is
verification/formalization of that argument, not a new mechanism, and it
discharges neither row-314 callback.

Setup, as explicit hypotheses exactly as in the note: a backwards gate
(form `(c, S)`, clock `j ≥ 9`) whose exit is the `v₂ = 9` receipt entry
`E_J`, with `c % 576 = 370`.  The endpoint equality gives the cleared
equation `3^o * c + d = 2^j * a_J`, where `o` is the odd count of
`T^j c` and `d` is determined by the odd positions:

* `o = 3`, odd positions `{1, 3, 4}`: `d = 58`;
* `o = 4`, odd positions `{1, 3, 4, e}`: `d = 174 + 2^e`.

For `e ≥ 9` (and for `o = 3`) reducing modulo `512` forces
`c % 512 = 434`; with `c % 9 = 1` (from `c % 576 = 370`) this gives
`c % 4608 = 946`.  Hence, when `Nat.gcd S 4608 = 4608` (the note's
slope conclusion `v₂ S ≥ 9`, `v₃ S ≥ 2`), `Avoids c S 4608 946` fails,
so the predecessor is not Eligible, witness-none or sponsor: both
require that `Avoids` clause.  The two remaining small-`e` variants are
also formalized: `e = 6` gives `c % 4608 = 370`, so the LowForm clause
`Avoids c S 4608 370` fails when `S % 4608 = 0`; `e = 8` gives
`c % 512 = 178`, so `(3 * c) % 512 = 22` and the Safe clause
`Avoids (3 * c) (3 * S) 512 22` fails when `(3 * S) % 512 = 0`.

`Avoids` below is copied verbatim from the landed ledger definition in
`ThreeHeightSixGateCertificates.lean`.

Connection to Collatz: this serves `noDivergentOrbit`/`noNontrivialCycle`
via row-314 `Q(B)`, `B = 82 + 288 * h`, at `Row314ResidualBuyerRank.rank`
(`open_steps_iff_callbacks`): it is the predecessor-rigidity step
explaining the registry `v₂ ≥ 10` gap at ordinary scales for a `v₂ = 9`
receipt in a Book chain.  Remaining explicit links: identification of
the cleared equation and odd-position data with the actual
`endpoint`/`exit`/`Eligible` definitions (including the parity-prefix
forcing and the slope equation giving `Nat.gcd S 4608 = 4608`), the two
huge-clock escape families (`e = 7` witness-none and the class-82
sponsor family), first-gate placement, lower-arm contact, both row-314
callbacks, and ChartAsk.  Neither callback is discharged and Collatz is
not proved.
-/

namespace V2NinePredecessorAvoids

/-- Copied verbatim from the landed ledger
(`ThreeHeightSixGateCertificates.lean`). -/
def Avoids (a b modulus residue : ℕ) : Prop :=
  a % (Nat.gcd b modulus) ≠ residue % (Nat.gcd b modulus)

/-- If `modulus ∣ b`, the gcd in `Avoids` is the full modulus. -/
theorem gcd_eq_of_dvd {b modulus : ℕ} (h : modulus ∣ b) :
    Nat.gcd b modulus = modulus :=
  Nat.dvd_antisymm (Nat.gcd_dvd_right b modulus)
    (Nat.dvd_gcd h (dvd_refl modulus))

/-- With full gcd, `Avoids a b modulus residue` fails exactly when
`a % modulus = residue % modulus`. -/
theorem not_avoids_of_gcd_eq {a b modulus residue : ℕ}
    (hgcd : Nat.gcd b modulus = modulus)
    (h : a % modulus = residue % modulus) :
    ¬ Avoids a b modulus residue := by
  unfold Avoids
  rw [hgcd]
  exact fun hne => hne h

/-- Any conjunction containing a failed `Avoids` clause is false; in
particular an Eligible receipt (witness-none or sponsor) cannot have a
failed `Avoids c S 4608 946` clause. -/
theorem not_and_of_not_avoids {a b modulus residue : ℕ} {P : Prop}
    (h : ¬ Avoids a b modulus residue) :
    ¬ (Avoids a b modulus residue ∧ P) :=
  fun hcon => h hcon.1

/-- `512 ∣ 2^j * a` for `j ≥ 9`, in mod form. -/
theorem two_pow_mul_mod_512 {j a : ℕ} (hj : 9 ≤ j) :
    (2 ^ j * a) % 512 = 0 := by
  have hdvd : (512 : ℕ) ∣ 2 ^ j * a := by
    have h9 : (512 : ℕ) = 2 ^ 9 := by norm_num
    rw [h9]
    exact dvd_trans (pow_dvd_pow 2 hj) (Dvd.intro a rfl)
  exact Nat.mod_eq_zero_of_dvd hdvd

/-- `512 ∣ 2^e` for `e ≥ 9`, in mod form. -/
theorem two_pow_mod_512 {e : ℕ} (he : 9 ≤ e) :
    (2 ^ e) % 512 = 0 := by
  have := two_pow_mul_mod_512 (a := 1) he
  simpa using this

/-- CRT step: `c % 512 = 434` and `c % 9 = 1` give `c % 4608 = 946`
(`946 % 512 = 434`, `946 % 9 = 1`, and `gcd 512 9 = 1`). -/
theorem c_mod_4608_of {c : ℕ} (h512 : c % 512 = 434) (h9 : c % 9 = 1) :
    c % 4608 = 946 := by
  omega

/-- Main case `o = 3`, odd positions `{1, 3, 4}`, `d = 58`:
`27 * c + 58 = 2^j * a` with `j ≥ 9` and `c % 576 = 370` forces
`c % 4608 = 946`, so `Avoids c S 4608 946` fails when
`Nat.gcd S 4608 = 4608`. -/
theorem avoids946_fails_o3 {c S j a : ℕ}
    (hc : c % 576 = 370) (hj : 9 ≤ j)
    (hgcd : Nat.gcd S 4608 = 4608)
    (hEq : 27 * c + 58 = 2 ^ j * a) :
    c % 4608 = 946 ∧ ¬ Avoids c S 4608 946 := by
  have hY : (2 ^ j * a) % 512 = 0 := two_pow_mul_mod_512 hj
  have h512 : c % 512 = 434 := by omega
  have h4608 : c % 4608 = 946 := c_mod_4608_of h512 (by omega)
  exact ⟨h4608, not_avoids_of_gcd_eq hgcd (by rw [h4608])⟩

/-- Main case `o = 4`, odd positions `{1, 3, 4, e}` with `e ≥ 9`,
`d = 174 + 2^e`: `81 * c + (174 + 2^e) = 2^j * a` with `j ≥ 9` and
`c % 576 = 370` forces `c % 4608 = 946`, so `Avoids c S 4608 946`
fails when `Nat.gcd S 4608 = 4608`. -/
theorem avoids946_fails_o4 {c S j a e : ℕ}
    (hc : c % 576 = 370) (hj : 9 ≤ j) (he : 9 ≤ e)
    (hgcd : Nat.gcd S 4608 = 4608)
    (hEq : 81 * c + (174 + 2 ^ e) = 2 ^ j * a) :
    c % 4608 = 946 ∧ ¬ Avoids c S 4608 946 := by
  have hY : (2 ^ j * a) % 512 = 0 := two_pow_mul_mod_512 hj
  have hX : (2 ^ e) % 512 = 0 := two_pow_mod_512 he
  have h512 : c % 512 = 434 := by omega
  have h4608 : c % 4608 = 946 := c_mod_4608_of h512 (by omega)
  exact ⟨h4608, not_avoids_of_gcd_eq hgcd (by rw [h4608])⟩

/-- Variant `e = 6` (`d = 174 + 64 = 238`): `c % 4608 = 370`, so the
LowForm clause `Avoids c S 4608 370` fails when `S % 4608 = 0`. -/
theorem lowform370_fails_e6 {c S j a : ℕ}
    (hc : c % 576 = 370) (hj : 9 ≤ j)
    (hS : S % 4608 = 0)
    (hEq : 81 * c + 238 = 2 ^ j * a) :
    c % 4608 = 370 ∧ ¬ Avoids c S 4608 370 := by
  have hY : (2 ^ j * a) % 512 = 0 := two_pow_mul_mod_512 hj
  have h4608 : c % 4608 = 370 := by omega
  have hgcd : Nat.gcd S 4608 = 4608 :=
    gcd_eq_of_dvd (Nat.dvd_of_mod_eq_zero hS)
  exact ⟨h4608, not_avoids_of_gcd_eq hgcd (by rw [h4608])⟩

/-- Variant `e = 8` (`d = 174 + 256 = 430`): `c % 512 = 178`, so
`(3 * c) % 512 = 22` and the Safe clause `Avoids (3 * c) (3 * S) 512 22`
fails when `(3 * S) % 512 = 0`. -/
theorem safe22_fails_e8 {c S j a : ℕ}
    (hc : c % 576 = 370) (hj : 9 ≤ j)
    (hS : (3 * S) % 512 = 0)
    (hEq : 81 * c + 430 = 2 ^ j * a) :
    c % 512 = 178 ∧ (3 * c) % 512 = 22 ∧ ¬ Avoids (3 * c) (3 * S) 512 22 := by
  have hY : (2 ^ j * a) % 512 = 0 := two_pow_mul_mod_512 hj
  have h512 : c % 512 = 178 := by omega
  have h3c : (3 * c) % 512 = 22 := by omega
  have hgcd : Nat.gcd (3 * S) 512 = 512 :=
    gcd_eq_of_dvd (Nat.dvd_of_mod_eq_zero hS)
  exact ⟨h512, h3c, not_avoids_of_gcd_eq hgcd (by rw [h3c])⟩

#print axioms gcd_eq_of_dvd
#print axioms not_avoids_of_gcd_eq
#print axioms not_and_of_not_avoids
#print axioms two_pow_mul_mod_512
#print axioms two_pow_mod_512
#print axioms c_mod_4608_of
#print axioms avoids946_fails_o3
#print axioms avoids946_fails_o4
#print axioms lowform370_fails_e6
#print axioms safe22_fails_e8

end V2NinePredecessorAvoids
