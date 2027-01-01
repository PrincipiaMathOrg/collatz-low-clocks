import Collatz.Community.Ledger.MixedPhaseSixFinal
import Mathlib.Data.Nat.EvenOddRec

namespace CollatzConjecture.MixedPhaseSixRemainderZero
open Function MixedPhaseSixOrbit MixedPhaseSixContacts EvenCoverActualParent

open private scaled_shape same_word from Collatz.Community.Ledger.MixedPhaseSixContacts
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit
open private source_shape from Collatz.Community.Ledger.MixedPhaseSixFinal

set_option maxRecDepth 12000
set_option maxHeartbeats 800000

def seed (b : Bool) : ℕ := if b then 24057 else 10086
def grade (b : Bool) (t : ℕ) : ℕ := 97 + 54 * (seed b + 131072 * t)
def clock (b : Bool) (t : ℕ) : ℕ := 11 * grade b t + 9
def parameter (b : Bool) (t : ℕ) : ℕ := 5 + 11 * (seed b + 131072 * t)
def mclock (b : Bool) : ℕ := if b then 20 else 19
private def xSeed (b : Bool) : ℕ := if b then 225529 else 387041
private def vSeed (b : Bool) : ℕ := if b then 260241 else 861145

theorem clock_phase (b : Bool) (t : ℕ) : clock b t = exponent (parameter b t) := by
  unfold clock grade exponent parameter
  omega

private theorem phase_zero (b : Bool) (t : ℕ) : (clock b t - 9) % 11 = 0 := by
  unfold clock
  omega

private theorem mod_even {n r : ℕ} (h : (3 : ℕ) ^ n % 1048576 = r) :
    (3 : ℕ) ^ (2 * n) % 1048576 = (r * r) % 1048576 := by
  rw [two_mul, pow_add, Nat.mul_mod, h]

private theorem mod_odd {n r : ℕ} (h : (3 : ℕ) ^ n % 1048576 = r) :
    (3 : ℕ) ^ (2 * n + 1) % 1048576 = (r * r * 3) % 1048576 := by
  rw [pow_succ, Nat.mul_mod (3 ^ (2*n)) 3, mod_even h]
  exact (Nat.mul_mod (r*r) 3 1048576).symm

private def residue (n : ℕ) : ℕ :=
  Nat.evenOddRec (P := fun _ => ℕ) 1
    (fun _ r => r*r%1048576) (fun _ r => r*r*3%1048576) n

private theorem residue_eq (n : ℕ) : (3 : ℕ)^n%1048576 = residue n := by
  induction n using Nat.evenOddRec with
  | h0 => rfl
  | h_even n ih =>
    unfold residue
    rw [Nat.evenOddRec_even _ _ _ (by decide) n]
    exact mod_even ih
  | h_odd n ih =>
    unfold residue
    rw [Nat.evenOddRec_odd _ _ _ (by decide) n]
    exact mod_odd ih

private theorem period : (3 : ℕ) ^ 262144 % 1048576 = 1 := by
  rw [residue_eq]
  decide +kernel

private theorem pow_period (n : ℕ) :
    (3 : ℕ) ^ n % 1048576 = 3 ^ (n % 262144) % 1048576 := by
  have e : n = 262144 * (n / 262144) + n % 262144 := by omega
  conv_lhs =>
    rw [e, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, period]
  simp

private theorem x_seed (b : Bool) : (3 : ℕ) ^ (clock b 0 - 8) % 1048576 = xSeed b := by
  rw [residue_eq]
  cases b <;> decide +kernel

private theorem v_seed (b : Bool) : (3 : ℕ) ^ (7 * grade b 0 + 3) % 1048576 = vSeed b := by
  rw [residue_eq]
  cases b <;> decide +kernel

private theorem x_mod (b : Bool) (t : ℕ) :
    (3 : ℕ) ^ (clock b t - 8) % 1048576 = xSeed b := by
  have shift : clock b t = clock b 0 + 77856768 * t := by
    unfold clock grade
    omega
  have pos : 8 ≤ clock b 0 := by unfold clock; omega
  have eq : (clock b t - 8) % 262144 = (clock b 0 - 8) % 262144 := by
    rw [shift]
    omega
  rw [pow_period, eq, ← pow_period, x_seed]

private theorem v_mod (b : Bool) (t : ℕ) :
    (3 : ℕ) ^ (7 * grade b t + 3) % 1048576 = vSeed b := by
  have shift : grade b t = grade b 0 + 7077888 * t := by
    unfold grade
    omega
  have eq : (7 * grade b t + 3) % 262144 =
      (7 * grade b 0 + 3) % 262144 := by
    rw [shift]
    omega
  rw [pow_period, eq, ← pow_period, v_seed]

private theorem m_cert (b : Bool) :
    0 < xSeed b ∧ mclock b ≤ 20 ∧
    shortcutStep^[mclock b] (27 * xSeed b - 1) = shortcutStep^[mclock b] (xSeed b - 1) ∧
    shortcutSlope (mclock b) (27 * xSeed b - 1) * 27 =
      shortcutSlope (mclock b) (xSeed b - 1) := by
  cases b <;> decide +kernel

private theorem v_cert (b : Bool) :
    17 ≤ vSeed b ∧
    shortcutStep^[24] (16 * vSeed b - 17) = shortcutStep^[20] (27 * vSeed b - 17) ∧
    shortcutSlope 24 (16 * vSeed b - 17) = shortcutSlope 20 (27 * vSeed b - 17) * 27 := by
  cases b <;> decide +kernel

private theorem lift_left_one {i j x y l u : ℕ}
    (hit : shortcutStep^[i] x = shortcutStep^[j] y)
    (slope : shortcutSlope i x = shortcutSlope j y * l) :
    shortcutStep^[i] (x + 2 ^ i * u) = shortcutStep^[j] (y + 2 ^ j * (l * u)) := by
  have hs : shortcutSlope i x * 1 = shortcutSlope j y * l :=
    (Nat.mul_one (shortcutSlope i x)).trans slope
  have lifted := same_word (k := 1) (l := l) (u := u) hit hs
  rw [Nat.one_mul u] at lifted
  exact lifted

theorem contacts (b : Bool) (t : ℕ) :
    shortcutStep^[mclock b] (3 ^ (clock b t - 5) - 1) =
      shortcutStep^[mclock b] (3 ^ (clock b t - 8) - 1) ∧
    shortcutStep^[24] (16 * v (grade b t) 0 - 17) =
      shortcutStep^[20] (27 * v (grade b t) 0 - 17) := by
  let X := (3 : ℕ) ^ (clock b t - 8)
  let V := (3 : ℕ) ^ (7 * grade b t + 3)
  have xform : X = xSeed b + 2 ^ 20 * (X / 1048576) := by
    have e := Nat.mod_add_div X 1048576
    rw [show X % 1048576 = xSeed b from x_mod b t] at e
    exact e.symm
  have vform : V = vSeed b + 2 ^ 20 * (V / 1048576) := by
    have e := Nat.mod_add_div V 1048576
    rw [show V % 1048576 = vSeed b from v_mod b t] at e
    exact e.symm
  have xm : (3 : ℕ) ^ (clock b t - 5) = 27 * X := by
    have e : clock b t - 5 = 3 + (clock b t - 8) := by unfold clock; omega
    rw [e, pow_add]
    rfl
  have vp : v (grade b t) 0 = V := by
    unfold v V
    rw [pow_zero, one_mul, pow_add, pow_mul]
    rfl
  constructor
  · obtain ⟨pos, fit, hit, slope⟩ := m_cert b
    let w := X / 1048576
    have xx : X = xSeed b + 2 ^ 20 * w := xform
    have lx : 1 ≤ 27 * xSeed b := by omega
    have rx : 1 ≤ 1 * xSeed b := by omega
    rw [xm]
    change shortcutStep^[mclock b] (27 * X - 1) = shortcutStep^[mclock b] (X - 1)
    rw [xx, scaled_shape fit lx,
      show xSeed b + 2 ^ 20 * w - 1 = 1 * (xSeed b + 2 ^ 20 * w) - 1 by rw [Nat.one_mul],
      scaled_shape fit rx]
    have hs : shortcutSlope (mclock b) (27 * xSeed b - 1) * 27 =
        shortcutSlope (mclock b) (xSeed b - 1) * 1 := by rwa [Nat.mul_one]
    have lift := same_word (k := 27) (l := 1) (u := 2 ^ (20 - mclock b) * w) hit hs
    simpa only [Nat.one_mul] using lift
  · obtain ⟨pos, hit, slope⟩ := v_cert b
    let w := V / 1048576
    have vv : V = vSeed b + 2 ^ 20 * w := vform
    have left : 16 * V - 17 = (16 * vSeed b - 17) + 2 ^ 24 * w := by
      rw [vv, Nat.mul_add, ← Nat.mul_assoc]
      have h : 17 ≤ 16 * vSeed b := by omega
      change 16 * vSeed b + 2 ^ 24 * w - 17 = _
      omega
    have right : 27 * V - 17 = (27 * vSeed b - 17) + 2 ^ 20 * (27 * w) := by
      rw [vv, Nat.mul_add]
      have e : 27 * (2 ^ 20 * w) = 2 ^ 20 * (27 * w) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 27, Nat.mul_assoc]
      rw [e]
      have h : 17 ≤ 27 * vSeed b := by omega
      omega
    rw [vp, left, right]
    exact lift_left_one (i := 24) (j := 20) (x := 16 * vSeed b - 17)
      (y := 27 * vSeed b - 17) (l := 27) (u := w) hit slope

theorem donor_receipt (b : Bool) (t : ℕ) :
    0 < donor (clock b t) ∧ donor (clock b t) % 9 = 1 ∧
      W (donor (clock b t)) < W (source (clock b t)) := by
  rw [clock_phase]
  exact MixedPhaseSixPurchase.donor_receipt (parameter b t)

theorem purchase {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (b : Bool) (t : ℕ) (below : TriplingAgreementBelowWith W P (source (clock b t))) :
    P (source (clock b t)) ↔ P (9 * source (clock b t) - 1) := by
  have clock_eq : clock b t = 11 * grade b t + 9 + 0 := (Nat.add_zero _).symm
  have large : 17 ≤ clock b t := by unfold clock grade; omega
  have even : clock b t % 2 = 0 := by unfold clock grade; omega
  obtain ⟨gap, tail⟩ := contacts b t
  obtain ⟨pos, res, smaller⟩ := donor_receipt b t
  exact comparison inv clock_eq large even (transport inv gap) (transport inv tail)
    (below _ pos res smaller)

private theorem old_remainder (i : Fin 17) (t : ℕ) :
    (exponent (sourceParameter i t) - 9) % 11 ≠ 0 := by
  have base : (exponent (cell i).seed - 9) % 11 ≠ 0 := by
    fin_cases i <;> decide +kernel
  have shift : exponent (sourceParameter i t) = exponent (cell i).seed + 9732096 * t := by
    unfold exponent sourceParameter stride
    omega
  have pos : 9 ≤ exponent (cell i).seed := by unfold exponent; omega
  rw [shift]
  omega

theorem disjoint_old (b : Bool) (t : ℕ) :
    ¬ MixedPhaseSixCriterion.Covered (source (clock b t)) := by
  rintro ⟨i, u, same⟩
  have hp := congrArg (fun x : ℕ => x + 12) same
  rw [clock_phase, source_shape, source_shape] at hp
  have eq := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hp
  rw [← clock_phase] at eq
  exact old_remainder i u (eq.symm ▸ phase_zero b t)

end CollatzConjecture.MixedPhaseSixRemainderZero

#print axioms CollatzConjecture.MixedPhaseSixRemainderZero.contacts
#print axioms CollatzConjecture.MixedPhaseSixRemainderZero.purchase
#print axioms CollatzConjecture.MixedPhaseSixRemainderZero.disjoint_old
