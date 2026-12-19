import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Community.Ledger.TriplingOneFamilyMixed214Interval

/-! Variable first-halving clock, with the original 196609 full-family budget.
This widens the prior mixed214 return but does not close all odd cofactors. -/
set_option maxHeartbeats 1000000

namespace CollatzConjecture.TriplingMixed214VariableHalving
open Function TriplingAffineRoute TriplingTowerForkRoute TriplingBinarySurvivalRays
open TriplingOneFamilyMixed214Interval
open private follow walk_label iter_label double_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem halvings {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s z : ℕ) : P (2^s*z) ↔ P z := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2^(s+1)*z=2*(2^s*z) by ring]
    exact (double_label hp _).trans ih

/-- The first upper crest permits an independently chosen number of halvings. -/
theorem upper_variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k H s w z : ℕ} (shape : 17+243*k=2^H*w)
    (stop : 3^(H+2)*w=1+2^s*z) :
    P (9*(10+144*k)-1) ↔ P z := by
  have wp : 0<w := by by_contra! h; rw [show w=0 by omega,Nat.mul_zero] at shape; omega
  have first : P (89+1296*k) ↔ P (67+972*k) :=
    walk_label hp (afford:=fun _ => false) (by intros; contradiction)
      (digits "OH") (89,1296) (67,972) (by decide +kernel)
  have hit := iter_label hp (adaptive_odd_shift (H+2) w wp)
  have four : 2^(H+2)*w=4*(2^H*w) := by rw [pow_add]; ring
  rw [four,←shape,show 4*(17+243*k)-1=67+972*k by omega,stop] at hit
  rw [show 1+2^s*z-1=2^s*z by omega] at hit
  rw [show 9*(10+144*k)-1=89+1296*k by omega]
  exact first.trans (hit.trans (halvings hp s z))

private theorem crest_large {H : ℕ} (high : 83≤H) : 16*2^H≤3^(H+2) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le high
  have base : 16*2^83≤3^85 := by decide +kernel
  have growth : (2:ℕ)^d≤3^d := Nat.pow_le_pow_left (by decide) d
  calc
    16*2^(83+d)=(16*2^83)*2^d := by rw [pow_add]; ring
    _ ≤ 3^85*2^d := Nat.mul_le_mul_right _ base
    _ ≤ 3^85*3^d := Nat.mul_le_mul_left _ growth
    _ = 3^(83+d+2) := by rw [←pow_add]; congr 1 <;> omega

/-- A uniform coefficient inequality pays every cofactor at its original parent. -/
theorem coefficient_price {k H s w z : ℕ} (high : 83≤H)
    (shape : 17+243*k=2^H*w) (stop : 3^(H+2)*w=1+2^s*z)
    (coeff : (16*2^H-2)*2^s > 27*196609*(3^(H+2)-1)) :
    0<z ∧ 196609*z<10+144*k := by
  have wp : 0<w := by by_contra! h; rw [show w=0 by omega,Nat.mul_zero] at shape; omega
  have ap : 0<3^(H+2) := by positivity
  have dp : 0<2^H := by positivity
  have ep : 0<2^s := by positivity
  have ds : 16*2^H-2+2=16*2^H := Nat.sub_add_cancel (by omega)
  have az : 3^(H+2)-1+1=3^(H+2) := Nat.sub_add_cancel ap
  have uv : 16*2^H-2≤3^(H+2)-1 := by have := crest_large high; omega
  have ec : 27*196609<2^s := by
    have h := (Nat.mul_le_mul_left (27*196609) uv).trans_lt coeff
    exact Nat.lt_of_mul_lt_mul_right (calc
      (27*196609)*(16*2^H-2) < (16*2^H-2)*2^s := h
      _ = 2^s*(16*2^H-2) := Nat.mul_comm _ _)
  have coeffw := Nat.mul_lt_mul_of_pos_right coeff wp
  have offset : 2*2^s-27*196609≤(2*2^s-27*196609)*w :=
    Nat.le_mul_of_pos_right _ wp
  have es : 2*2^s-27*196609+27*196609=2*2^s := Nat.sub_add_cancel (by omega)
  have ws : w-1+1=w := Nat.sub_add_cancel wp
  have bond : 27*(10+144*k)+2=16*(2^H*w) := by rw [←shape]; ring
  have zp : 0<z := by
    by_contra! h
    have hA : 1<3^(H+2) := by
      calc 1 < 3^2 := by decide
           _ ≤ 3^(H+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hAw : 3^(H+2)≤3^(H+2)*w := Nat.le_mul_of_pos_right _ wp
    rw [show z=0 by omega] at stop
    simp only [Nat.mul_zero,Nat.add_zero] at stop
    omega
  have dsEw := congrArg (fun n : ℕ => n*2^s*w) ds
  have azCw := congrArg (fun n : ℕ => (27*196609)*n*w) az
  have esw := congrArg (fun n : ℕ => n*w) es
  have stopC := congrArg (fun n : ℕ => (27*196609)*n) stop
  have bondE := congrArg (fun n : ℕ => n*2^s) bond
  have funded : (27*196609)*z*2^s < 27*(10+144*k)*2^s := by
    nlinarith only [coeffw,offset,es,dsEw,azCw,esw,stopC,bondE]
  refine ⟨zp,?_⟩
  by_contra! bad
  have badmul := Nat.mul_le_mul_right (27*2^s) bad
  nlinarith only [funded,badmul]

/-- Both labels close at the ORIGINAL full-family induction hypothesis.
There is no sparse source-rule hypothesis and no additional paid helper. -/
theorem original_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {H s k w z : ℕ} (high : 83≤H) (shape : 17+243*k=2^H*w)
    (stop : 3^(H+2)*w=1+2^s*z)
    (coeff : (16*2^H-2)*2^s > 27*196609*(3^(H+2)-1))
    (below : ∀ i : ℕ, 10+144*i<10+144*k →
      (P (10+144*i) ↔ P (9*(10+144*i)-1))) :
    (P (10+144*k) ↔ P 1) ∧ (P (9*(10+144*k)-1) ↔ P 1) := by
  have split : 17+243*k=2^83*(2^(H-83)*w) := by
    calc
      17+243*k = 2^H*w := shape
      _ = 2^(83+(H-83))*w := by rw [Nat.add_sub_of_le high]
      _ = (2^83*2^(H-83))*w := by rw [pow_add]
      _ = 2^83*(2^(H-83)*w) := Nat.mul_assoc _ _ _
  obtain ⟨lower,lowpaid⟩ := lower_forty (P:=P) (k:=k) (v:=2^(H-83)*w) hp split
  obtain ⟨zp,upperpaid⟩ := coefficient_price (k:=k) (H:=H) (s:=s) (w:=w) (z:=z) high shape stop coeff
  have pay (n : ℕ) (pos : 0<n) (fits : 196609*n<10+144*k) : P n ↔ P 1 :=
    OneFamilyReduction.invariant_below_of_profile214 hp n
      (fun i hi => below i (hi.trans fits)) n pos le_rfl
  exact ⟨lower.trans (pay (1+3^40*(2^(H-83)*w)) (by positivity) lowpaid),
    (upper_variable (P:=P) (k:=k) (H:=H) (s:=s) (w:=w) (z:=z) hp shape stop).trans
      (pay z zp upperpaid)⟩

/-- At H=96, every first-halving count at least78 is funded. -/
theorem height96_at_least78 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {s k w z : ℕ} (hcount : 78 ≤ s) (shape : 17+243*k=2^96*w)
    (stop : 3^98*w=1+2^s*z)
    (below : ∀ i : ℕ, 10+144*i<10+144*k →
      (P (10+144*i) ↔ P (9*(10+144*i)-1))) :
    (P (10+144*k) ↔ P 1) ∧ (P (9*(10+144*k)-1) ↔ P 1) := by
  have base : (16*2^96-2)*2^78 > 27*196609*(3^98-1) := by decide +kernel
  have coeff : (16*2^96-2)*2^s > 27*196609*(3^98-1) :=
    base.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcount))
  exact original_labels (P:=P) (H:=96) (s:=s) (k:=k) (w:=w) (z:=z) hp (by decide : 83≤96) shape stop coeff below

/-- The widened H96/s78 progression, including all its cofactors. -/
theorem height96_first78 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ)
    (below : ∀ i : ℕ, 10+144*i<10+144*(9299343978076689785603392830807530723457376706061333+2^174*t) →
      (P (10+144*i) ↔ P (9*(10+144*i)-1))) :
    (P (10+144*(9299343978076689785603392830807530723457376706061333+2^174*t)) ↔ P 1) ∧
    (P (9*(10+144*(9299343978076689785603392830807530723457376706061333+2^174*t))-1) ↔ P 1) := by
  apply height96_at_least78 hp (s:=78) (w:=28521936076275769905532601+243*2^78*t)
    (z:=5404086637343597956358931079976705836410750104552+243*3^98*t) (by decide)
  · norm_num; ring
  · norm_num; ring
  · exact below

#print axioms upper_variable
#print axioms coefficient_price
#print axioms original_labels
#print axioms height96_at_least78
#print axioms height96_first78
end CollatzConjecture.TriplingMixed214VariableHalving
