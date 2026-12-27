import Collatz.Community.Ledger.TriplingForwardEndpointResidual
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.TriplingEndpointResidualComparison
open Function TriplingForwardEndpointResidual TriplingExactWordDecision
open private price_factor from Collatz.Community.Ledger.TriplingForwardEndpointResidual

theorem wordTest_buys {B x : ℕ} (limit : x+1 ≤ 6*B) (yes : wordTest x) :
    Buys B x := by
  obtain ⟨d,_,q,hq⟩ := yes
  let h := 2*d+35
  have eq : 2^d*x+1=3^h*q := hq
  have qp : 0<q := by
    by_contra! nq
    rw [show q=0 by omega,mul_zero] at eq
    omega
  let y := 2^h*q-1
  have hp : 2^1 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by dsimp [h]; omega : 1 ≤ h)
  norm_num at hp
  have yp : 0<y := by
    dsimp [y]
    exact Nat.sub_pos_of_lt (by have := Nat.le_mul_of_pos_right (2^h) qp; omega)
  have cap : 7*196609*2^d*2^h<3^h := price_factor d
  have cap' := Nat.mul_lt_mul_of_pos_right cap qp
  have ten : 2^d*x+1≤2^d*(6*B) := calc
    _ ≤ 2^d*x+2^d := Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^d)) _
    _ = 2^d*(x+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ limit
  have cancel : 2^d*(7*196609*(2^h*q)) < 2^d*(6*B) := by
    have e : 2^d*(7*196609*(2^h*q))=(7*196609*2^d*2^h)*q := by ring
    rw [e]
    apply cap'.trans_le
    rw [←eq]
    exact ten
  have strict := Nat.lt_of_mul_lt_mul_left cancel
  refine ⟨d,h,q,y,qp,yp,by dsimp [y]; omega,eq.symm,?_⟩
  have ly := Nat.mul_le_mul_left 196609 (Nat.sub_le (2^h*q) 1)
  omega

private theorem forward_pass {B x : ℕ} (yes : forwardTest B x) :
    ResistantTwoBlockNative.forwardCheck B x = true := by
  simp only [ResistantTwoBlockNative.forwardCheck,List.any_eq_true,List.mem_range,
    decide_eq_true_eq]
  obtain ⟨i,clk,pos,fee⟩ := yes
  exact ⟨i,by omega,pos,fee⟩

theorem good_improved {k : ℕ} (yes : good k) : improved k = true := by
  let B := 10+144*k
  change (forwardTest B B ∨ wordTest B) ∧
    (forwardTest B (9*B-1) ∨ wordTest (6*B-1)) at yes
  change (ResistantTwoBlockNative.forwardCheck B B || bank B B) &&
    (ResistantTwoBlockNative.forwardCheck B (9*B-1) || bank B (6*B-1)) = true
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Bool.or_eq_true_iff.mpr
  · exact yes.1.imp forward_pass (fun w => (bank_iff le_rfl).mpr (wordTest_buys (by dsimp [B]; omega) w))
  · exact yes.2.imp forward_pass (fun w => (bank_iff (by dsimp [B]; omega)).mpr
      (wordTest_buys (by dsimp [B]; omega) w))

theorem good_symmetric {k : ℕ} (yes : good k) : TriplingSymmetricResidual.test k = true := by
  have ext := TriplingShortAncestorResidual.retains_original (good_improved yes)
  simp [TriplingSymmetricResidual.test, ext]

theorem r4_subset_endpoint (B : ℕ) (h : TriplingFullHorizonResidual.Residual4 B) :
    ¬ good (B/144) := by
  intro yes
  have old := good_symmetric yes
  change (TriplingSymmetricResidual.test (B/144) ||
    TriplingFullHorizonResidual.fullPair (B/144)) = false at h
  simp [old] at h

theorem cofinal_strict_on_S (N : ℕ) :
    ∃ B>N, TriplingMersenneSupport.S B ∧ ¬ good (B/144) ∧
      ¬ TriplingFullHorizonResidual.Residual4 B := by
  obtain ⟨k,large,hit,old,full⟩ := TriplingFullHorizonResidual.cofinal_difference N
  have index : (10+144*k)/144=k := by omega
  refine ⟨10+144*k,by omega,hit,?_,?_⟩
  · rw [index]
    intro yes
    have conflict := good_symmetric yes
    rw [old] at conflict
    contradiction
  · change ¬ ((TriplingSymmetricResidual.test ((10+144*k)/144) ||
      TriplingFullHorizonResidual.fullPair ((10+144*k)/144)) = false)
    rw [index]
    simp [full]

theorem r4_fraction_tendsto_zero :
    Filter.Tendsto (fun n : ℕ =>
      (TriplingDensity.countBelow {k | TriplingFullHorizonResidual.Residual4 (10+144*k)} n : ℝ) / n)
      Filter.atTop (nhds 0) := by
  apply fraction_tendsto_zero
  have den := residual_zeroDensity wordTest
  apply den.subset
  intro k hk
  have x := r4_subset_endpoint (10+144*k) hk
  rwa [show (10+144*k)/144=k by omega] at x

#print axioms cofinal_strict_on_S
#print axioms r4_fraction_tendsto_zero
end CollatzConjecture.TriplingEndpointResidualComparison
