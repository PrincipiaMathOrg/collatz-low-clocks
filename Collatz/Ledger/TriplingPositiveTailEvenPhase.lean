import Mathlib.Data.Nat.Totient
import Collatz.Ledger.TriplingTwoOddRationalBridge
import Collatz.Ledger.TriplingPositiveTailLowGap

namespace CollatzConjecture

open Function

private theorem evenPhase_lowLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x : ℕ} (e : ℕ) : P (2 ^ e * x) ↔ P x := by
  have hp' (k : ℕ) : P (2 ^ e * x) ↔ P (shortcutStep^[k] (2 ^ e * x)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  simpa only [shortcutFork_halvings] using hp' e

/-- An odd lower cofactor can attach to the positive phase of an even gap-two pair
using a rational zero attachment followed by a common positive phase window. -/
theorem triplingGapTwo_evenPositivePhase {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {b e z H : ℕ}
    (he : 29 ≤ e) (hH : 39 ≤ H) (hz : Odd z) (hmod : (2 ^ H * z) % 2187 = 746)
    (hattach : W (triplingRationalPhaseZeroBase H z) < W b)
    (hprice : triplingPositiveMixedProxy (max ((H - 11) / 2 - 1) ((e - 1) / 2 + 1)) z < b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 ^ e * z) ↔ P (9 * (2 ^ e * z) + 2) := by
  let i := (H - 11) / 2 - 1
  let j := (e - 1) / 2 + 1
  have hl := triplingPositive_rationalZeroAttachment hp (by omega) hz.pos hmod hattach hbelow
  have hpl := triplingRationalBridgePhase hp (n := H - 11) (E := 0) (i := i) hz (by dsimp [i]; omega)
  simp only [pow_zero, one_mul] at hpl
  have hpr := triplingRationalBridgePhase hp (n := e - 1) (E := 2) (i := j) hz rfl
  have hwindow := triplingPositive_protectedPhaseWindow hp hW
    (i := i) (j := j) (e := (H - 11) % 2) (f := (e - 1) % 2)
    (by dsimp [i]; omega) (by dsimp [j]; omega) (by omega) (by omega) hz hprice hbelow
  have hr : 9 * (2 ^ e * z) + 2 = 2 ^ 1 * (1 + 2 ^ (e - 1) * (3 ^ 2 * z)) := by
    rw [show (2 : ℕ) ^ e = 2 ^ (e - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]]
    ring
  rw [hr]
  exact (evenPhase_lowLabel hp e).trans (hl.trans (hpl.trans (hwindow.trans
    (hpr.symm.trans (evenPhase_lowLabel hp 1).symm))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 1600 in
private theorem evenPhase_smallPowers :
    ∀ k : Fin 1458, 0 < k.val → (2 : ℕ) ^ k.val % 2187 ≠ 1 := by decide

private abbrev EvenPhaseUnits := (ZMod 2187)ˣ

private noncomputable def evenPhaseTwo : EvenPhaseUnits :=
  ((ZMod.isUnit_iff_coprime 2 2187).2 (by decide)).unit

private theorem evenPhaseTwo_val : (evenPhaseTwo : ZMod 2187) = 2 :=
  ((ZMod.isUnit_iff_coprime 2 2187).2 (by decide)).unit_spec

private theorem evenPhase_pow_surjective : Function.Surjective
    (fun k : Fin 1458 => evenPhaseTwo ^ k.val) := by
  have hd {i j : Fin 1458} (hle : i.val ≤ j.val)
      (heq : evenPhaseTwo ^ i.val = evenPhaseTwo ^ j.val) : i.val = j.val := by
    by_contra hne
    have hstep : evenPhaseTwo ^ (j.val - i.val) = 1 := by
      rw [show j.val = i.val + (j.val - i.val) by omega, pow_add] at heq
      exact mul_left_cancel (heq.symm.trans (mul_one _).symm)
    have hp : ((2 ^ (j.val - i.val) : ℕ) : ZMod 2187) = (1 : ZMod 2187) := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, evenPhaseTwo_val, Nat.cast_pow, Nat.cast_ofNat]
        using congrArg (fun a : EvenPhaseUnits => (a : ZMod 2187)) hstep
    have hmod := congrArg (fun a : ZMod 2187 => a.val) hp
    have hbad : (2 : ℕ) ^ (j.val - i.val) % 2187 = 1 := by
      rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod] at hmod
      exact hmod
    let k : Fin 1458 := ⟨j.val - i.val, (Nat.sub_le _ _).trans_lt j.isLt⟩
    have hk : 0 < k.val := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
    exact evenPhase_smallPowers k hk hbad
  have hc : Fintype.card (Fin 1458) = Fintype.card EvenPhaseUnits := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient, show (2187 : ℕ) = 3 ^ 7 by decide,
      Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 6]
    decide
  apply ((Fintype.bijective_iff_injective_and_card _).2 ⟨?_, hc⟩).surjective
  intro i j heq
  apply Fin.ext
  rcases le_total i.val j.val with h | h
  · exact hd h heq
  · exact (hd h heq.symm).symm

/-- Every cofactor prime to three has an attachment precision in one modular period. -/
theorem triplingGapTwo_evenPhaseExponent {z : ℕ} (hz : ¬ 3 ∣ z) :
    ∃ H : ℕ, 39 ≤ H ∧ H ≤ 1496 ∧ (2 ^ H * z) % 2187 = 746 := by
  have hcop : Nat.Coprime z 2187 := by
    have h := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hz
    exact h.symm.pow_right 7
  let x : EvenPhaseUnits := ((ZMod.isUnit_iff_coprime z 2187).2 hcop).unit
  let y : EvenPhaseUnits := ((ZMod.isUnit_iff_coprime 746 2187).2 (by decide)).unit
  obtain ⟨k, hk⟩ := evenPhase_pow_surjective (y * (evenPhaseTwo ^ 39 * x)⁻¹)
  change evenPhaseTwo ^ k.val = y * (evenPhaseTwo ^ 39 * x)⁻¹ at hk
  refine ⟨39 + k.val, by omega, by omega, ?_⟩
  have hym : evenPhaseTwo ^ (39 + k.val) * x = y := by
    rw [Nat.add_comm 39, pow_add, mul_assoc, hk]
    group
  have hzmod : (x : ZMod 2187) = z := ((ZMod.isUnit_iff_coprime z 2187).2 hcop).unit_spec
  have hymod : (y : ZMod 2187) = 746 := ((ZMod.isUnit_iff_coprime 746 2187).2 (by decide)).unit_spec
  have hh : ((2 ^ (39 + k.val) * z : ℕ) : ZMod 2187) = (746 : ZMod 2187) := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, evenPhaseTwo_val, hzmod, hymod, Nat.cast_ofNat,
      Nat.cast_pow, Nat.cast_mul] using congrArg (fun a : EvenPhaseUnits => (a : ZMod 2187)) hym
  have hout := congrArg (fun a : ZMod 2187 => a.val) hh
  rw [ZMod.val_natCast] at hout
  exact hout

/-- Exact local price guard for the variable-length even positive return at clock ten. -/
def TriplingG10EvenPositiveCoveredWith (W : ℕ → ℕ) (b : ℕ) : Prop :=
  b % 18432 = 5221 ∧ ∃ j v w e z H : ℕ, Odd v ∧
    9 * b + 115 = 1024 * (2 ^ j * v) ∧ 3 ^ (j + 2) * v = 4 * w + 1 ∧
    w = 2 ^ e * z ∧ Odd z ∧ 29 ≤ e ∧ 39 ≤ H ∧
    (2 ^ H * z) % 2187 = 746 ∧ W (triplingRationalPhaseZeroBase H z) < W b ∧
    triplingPositiveMixedProxy (max ((H - 11) / 2 - 1) ((e - 1) / 2 + 1)) z < b

theorem triplingAgreement_of_G10EvenPositiveCoveredWith {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingG10EvenPositiveCoveredWith W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hb, j, v, w, e, z, H, hv, hS, hZ, hw, hz, he, hH, hmod, hattach, hprice⟩ := h
  apply (triplingG10_gapTwo_iff hp hb hv hS hZ).mpr
  rw [hw]
  exact triplingGapTwo_evenPositivePhase hp hW he hH hz hmod hattach hprice hbelow

private theorem evenPhase_cofactorBound {b j v w e z : ℕ} (hb : 5221 ≤ b)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v)) (hZ : 3 ^ (j + 2) * v = 4 * w + 1)
    (hw : w = 2 ^ e * z) (hje : j ≤ e) :
    2 ^ (e - j) * z < b := by
  have hvb : 9 * (2 ^ j * v) < 4 * b := by omega
  have hj : (3 : ℕ) ^ j ≤ 2 ^ j * 2 ^ j := by
    calc
      _ ≤ 4 ^ j := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]
  have hbound : 4 * w < 4 * (2 ^ j * b) := by
    calc
      _ ≤ 3 ^ (j + 2) * v := by omega
      _ = (9 : ℕ) * (3 ^ j * v) := by rw [pow_add]; ring
      _ ≤ 9 * ((2 ^ j * 2 ^ j) * v) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj)
      _ = 2 ^ j * (9 * (2 ^ j * v)) := by ring
      _ < 2 ^ j * (4 * b) := Nat.mul_lt_mul_of_pos_left hvb (by positivity)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ j)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hje, ← hw]
  omega

private theorem evenPhase_proxyBound {b e j H z : ℕ} (hz : 0 < z)
    (hlong : 1600 + 8 * j ≤ e) (hH : H ≤ 1496) (hsize : 2 ^ (e - j) * z < b) :
    triplingPositiveMixedProxy (max ((H - 11) / 2 - 1) ((e - 1) / 2 + 1)) z < b := by
  let n := e / 8 + 1
  let k := max ((H - 11) / 2 - 1) ((e - 1) / 2 + 1)
  have hk : k - 9 ≤ 4 * n := by
    dsimp [k, n]
    omega
  have hpow : (3 : ℕ) ^ (k - 9) ≤ 2 ^ (7 * n) := calc
    _ ≤ 3 ^ (4 * n) := Nat.pow_le_pow_right (by decide) hk
    _ = 81 ^ n := by rw [pow_mul]; rfl
    _ ≤ 128 ^ n := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [pow_mul]; rfl
  let A : ℕ := 2 ^ (24 + 7 * n)
  have hsmall : 172 < A * z := by
    have hle : (2 : ℕ) ^ 24 ≤ A := Nat.pow_le_pow_right (by decide) (by omega : 24 ≤ 24 + 7 * n)
    have hle' : A ≤ A * z := by
      simpa only [mul_one] using Nat.mul_le_mul_left A (by omega : 1 ≤ z)
    exact (by decide : 172 < (2 : ℕ) ^ 24).trans_le (hle.trans hle')
  have hA : 2 * A ≤ 2 ^ (e - j) := by
    dsimp [A]
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)
  have hB : (2 : ℕ) ^ 24 * 3 ^ (k - 9) ≤ A := by
    simpa only [A, pow_add] using Nat.mul_le_mul_left (2 ^ 24) hpow
  change 172 + 2 ^ 24 * (3 ^ (k - 9) * z) < b
  rw [← mul_assoc]
  calc
    _ ≤ 172 + A * z := Nat.add_le_add_left (Nat.mul_le_mul_right _ hB) _
    _ < (2 * A) * z := by rw [mul_assoc, two_mul]; omega
    _ ≤ 2 ^ (e - j) * z := Nat.mul_le_mul_right _ hA
    _ < b := hsize

/-- Arbitrarily long even residuals have a uniform paid exit. The precision grows
linearly with the first odd run to account for the cost of its cofactor. -/
theorem triplingG10EvenPositiveCoveredWith_of_long {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b j v w e z : ℕ} (hb : b % 18432 = 5221) (hcap : W b = 1048576 * b)
    (hv : Odd v) (hS : 9 * b + 115 = 1024 * (2 ^ j * v)) (hZ : 3 ^ (j + 2) * v = 4 * w + 1)
    (hw : w = 2 ^ e * z) (hz : Odd z) (hlong : 1600 + 8 * j ≤ e) :
    TriplingG10EvenPositiveCoveredWith W b := by
  have hb' : 5221 ≤ b := hb ▸ Nat.mod_le b 18432
  have hsize := evenPhase_cofactorBound hb' hS hZ hw (by omega)
  have hunit : ¬ 3 ∣ z := by
    intro hdiv
    have hw3 : 3 ∣ 4 * w := by rw [hw, ← mul_assoc]; exact hdiv.mul_left _
    have hz3 : 3 ∣ 4 * w + 1 := by
      rw [← hZ]
      exact (Nat.pow_dvd_pow 3 (by omega : 1 ≤ j + 2)).trans (dvd_mul_right _ _)
    have hbad := Nat.dvd_sub hz3 hw3
    norm_num at hbad
  obtain ⟨H, hH, hH', hmod⟩ := triplingGapTwo_evenPhaseExponent hunit
  have hHle : H ≤ e - j := by omega
  have hbase : triplingRationalPhaseZeroBase H z ≤ 2 ^ (e - j) * z := by
    unfold triplingRationalPhaseZeroBase
    exact ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hHle))
  refine ⟨hb, j, v, w, e, z, H, hv, hS, hZ, hw, hz, by omega, hH, hmod, ?_, ?_⟩
  · rw [hcap]
    exact (hW.2.1 _).trans_lt (Nat.mul_lt_mul_of_pos_left (hbase.trans_lt hsize) (by decide))
  · exact evenPhase_proxyBound hz.pos hlong hH' hsize

#print axioms triplingGapTwo_evenPositivePhase
#print axioms triplingGapTwo_evenPhaseExponent
#print axioms triplingAgreement_of_G10EvenPositiveCoveredWith
#print axioms triplingG10EvenPositiveCoveredWith_of_long

end CollatzConjecture
