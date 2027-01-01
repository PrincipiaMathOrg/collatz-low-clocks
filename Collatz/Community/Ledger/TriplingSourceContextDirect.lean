import Collatz.Community.Ledger.TriplingMixedUpperVerified
import Collatz.Community.Ledger.TriplingOneFamilyMixedLowerArmBase

/-!
Whole SOURCE-local comparison with binary depth6 and ternary depth11.
Both ordinary arm receivers lie strictly below the SAME requesting source n
under2*B<5*n. The upper uses the frozen generic16B-3 receiver withp11,b1;
the lower uses the frozen eight-step mixed prefix. No mask, minimum-source
calculation, global gate agreement, original-rank Below or convergence
premise is introduced. This is not a universal claim that all requests meet
the two displayed arithmetic depth conditions.
-/
namespace CollatzConjecture.TriplingSourceContextDirect
open Function
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def SourceLabels (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ x : ℕ, 0<x → x<n → (P x ↔ P 1)

private theorem odd_step {x y : ℕ} (odd : x%2=1) (equation : 3*x+1=2*y) :
    shortcutStep x=y := by
  have parity : ¬Even x := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right parity]
  omega

private theorem double_step (u : ℕ) : shortcutStep (2*u)=u := by
  have even : Even (2*u) := Nat.even_iff.mpr (by omega)
  rw [shortcutStep,ite_eq_left even]
  omega

/-- The canonical source4B-1 reaches9B-1 in two ordinary odd steps. -/
theorem source_upper_two (u : ℕ) (positive : 0<u) :
    shortcutStep^[2] (8*u-1)=18*u-1 := by
  have first : shortcutStep (8*u-1)=12*u-1 := odd_step (by omega) (by omega)
  have second : shortcutStep (12*u-1)=18*u-1 := odd_step (by omega) (by omega)
  change shortcutStep (shortcutStep (8*u-1))=18*u-1
  rw [first,second]

/-- The actual physical upper comparison label reaches v in three steps. -/
theorem physical_upper_three {u v : ℕ} (shape : 81*u=1+4*v) :
    shortcutStep^[3] (9*(2*u)-1)=v := by
  have positive : 0<u := by omega
  have source := TriplingMixedUpperVerified.VerifiedSourceReceiver.source_trace
    (B:=2*u) (v:=v) (by nlinarith only [shape])
  have shape_source : 4*(2*u)-1=8*u-1 := by omega
  rw [shape_source,show 5=3+2 by decide,iterate_add_apply,source_upper_two u positive] at source
  simpa only [show 9*(2*u)=18*u by ring] using source

/-- Exact rational-fee margin for the p11,b1 upper receiver. -/
theorem upper_scalar11 : (5:ℕ)*2^16<2*3^11 := by decide +kernel

theorem upper_budget11 {B z : ℕ} (positive : 0<B)
    (balance : 3^11*(z+1)=2^11*(32*B-5)) : 5*z<2*B := by
  have restore : 32*B-5+5=32*B := Nat.sub_add_cancel (by clear * - positive; omega)
  norm_num at balance ⊢
  have multiplied := congrArg (fun t : ℕ => 2048*t) restore
  nlinarith only [balance,multiplied,Nat.zero_le B]

/-- A positive upper ancestor under the actual ternary11 divisor. -/
theorem upper_receiver11 {B v : ℕ} (positive : 0<B) (shape : 81*B=2+8*v)
    (divisor : 3^11 ∣ 32*B-5) :
    ∃ z : ℕ, 0<z ∧ shortcutStep^[19] z=v ∧ 5*z<2*B := by
  have identity : 2^1*TriplingMixedUpperVerified.VerifiedSourceReceiver.lift B+1=32*B-5 := by
    unfold TriplingMixedUpperVerified.VerifiedSourceReceiver.lift
    norm_num
    clear * - positive
    omega
  have direct : 3^11 ∣ 2^1*TriplingMixedUpperVerified.VerifiedSourceReceiver.lift B+1 := by
    rw [identity]
    exact divisor
  obtain ⟨z,pz,path,balance⟩ :=
    TriplingMixedUpperVerified.VerifiedReceiver.inverse_visitor (a:=11) (b:=1) (by decide) direct
  have visit : shortcutStep^[19] z=v := by
    rw [show 19=7+12 by decide,iterate_add_apply]
    rw [show 11+1=12 by decide] at path
    rw [path]
    exact TriplingMixedUpperVerified.VerifiedSourceReceiver.lift_coalesces shape
  have exact_balance : 3^11*(z+1)=2^11*(32*B-5) := by simpa only [identity] using balance
  exact ⟨z,pz,visit,upper_budget11 positive exact_balance⟩

/-- Binary depth6 already pays the lower eight-step endpoint at2B/5. -/
theorem lower_budget6 {u v W : ℕ} (shape : 81*u=1+4*v) (depth : v+1=64*W) :
    5*(1+W)<4*u := by
  have relation : 81*u+3=256*W := by omega
  have lower : 4 ≤ u := by omega
  nlinarith only [relation,lower]

/-- Both actual arm receivers are below one common source cutoff. -/
theorem arms_from_source {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {u v n : ℕ}
    (shape : 81*u=1+4*v) (binary : 64 ∣ v+1)
    (ternary : 3^11 ∣ 32*(2*u)-5) (margin : 2*(2*u)<5*n)
    (labels : SourceLabels P n) : (P u ↔ P 1) ∧ (P v ↔ P 1) := by
  obtain ⟨W,depth⟩ := binary
  have low_path := TriplingOneFamilyMixedLowerArm.lower_prefix shape depth
  have low_margin : 4*u<5*n := by nlinarith only [margin]
  have low_cost : 5*(1+W)<5*n := (lower_budget6 shape depth).trans low_margin
  have low_smaller : 1+W<n := Nat.lt_of_mul_lt_mul_left low_cost
  have low : P u ↔ P 1 :=
    (TriplingMixedUpperVerified.VerifiedReceiver.iterate_label hp low_path).trans
      (labels (1+W) (by omega) low_smaller)
  have positive : 0<2*u := by clear * - shape; omega
  obtain ⟨z,pz,high_path,high_cost⟩ := upper_receiver11 (B:=2*u) (v:=v) positive
    (by nlinarith only [shape]) ternary
  have high_smaller : z<n := Nat.lt_of_mul_lt_mul_left (high_cost.trans margin)
  have high : P v ↔ P 1 :=
    (TriplingMixedUpperVerified.VerifiedReceiver.iterate_label hp high_path).symm.trans
      (labels z pz high_smaller)
  exact ⟨low,high⟩

/-- Whole original-parent Q, with no gate Below or current-mask assumption. -/
theorem source_local_pair {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {u v n : ℕ}
    (shape : 81*u=1+4*v) (binary : 64 ∣ v+1)
    (ternary : 3^11 ∣ 32*(2*u)-5) (margin : 2*(2*u)<5*n)
    (labels : SourceLabels P n) : P (2*u) ↔ P (9*(2*u)-1) := by
  obtain ⟨low,high⟩ := arms_from_source hp shape binary ternary margin labels
  have parent : P (2*u) ↔ P u := by simpa only [double_step] using hp (2*u)
  have upper := TriplingMixedUpperVerified.VerifiedReceiver.iterate_label hp (physical_upper_three shape)
  exact parent.trans (low.trans (high.symm.trans upper.symm))

/-- Parent-coordinate wrapper for source/request census clients. -/
theorem source_local_parent {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {B v n : ℕ}
    (shape : 81*B=2+8*v) (binary : 64 ∣ v+1)
    (ternary : 3^11 ∣ 32*B-5) (margin : 2*B<5*n)
    (labels : SourceLabels P n) : P B ↔ P (9*B-1) := by
  have even : B=2*(B/2) := by clear * - shape; omega
  have half_shape : 81*(B/2)=1+4*v := by clear * - shape even; omega
  have result := source_local_pair hp half_shape binary
    (by simpa only [←even] using ternary) (by simpa only [←even] using margin) labels
  simpa only [←even] using result

#print axioms source_upper_two
#print axioms physical_upper_three
#print axioms upper_scalar11
#print axioms upper_budget11
#print axioms upper_receiver11
#print axioms lower_budget6
#print axioms arms_from_source
#print axioms source_local_pair
#print axioms source_local_parent
end CollatzConjecture.TriplingSourceContextDirect
