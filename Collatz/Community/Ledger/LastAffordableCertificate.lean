import Collatz.Community.Ledger.TriplingDelayedUpperEscape

namespace CollatzConjecture.LastAffordableCertificate
open Function
open private iter_pos from Collatz.Community.Ledger.TriplingForwardEndpointResidual
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

private theorem step_cases (z : ℕ) :
    2*shortcutStep z=z ∨ 2*shortcutStep z=3*z+1 := by
  by_cases e : Even z
  · left
    rw [shortcutStep,ite_eq_left e]
    obtain ⟨k,h⟩ := e
    omega
  · right
    rw [shortcutStep,ite_eq_right e]
    rw [Nat.even_iff] at e
    omega

/-- Discard every portion of a path before its last affordable point.
At the new start the remaining clock is minimal among all affordable sources. -/
private theorem last_point {Y U L : ℕ} (far : Y < U)
    (h : ∃ y j : ℕ, 0 < y ∧ y ≤ Y ∧ j ≤ L ∧ shortcutStep^[j] y=U) :
    ∃ y j : ℕ, 0 < y ∧ y ≤ Y ∧ j ≤ L ∧ shortcutStep^[j] y=U ∧
      2*Y+1 ≤ 3*y ∧ ∀ i, 0 < i → i ≤ j → Y < shortcutStep^[i] y := by
  classical
  let W := fun j : ℕ => ∃ y, 0 < y ∧ y ≤ Y ∧ shortcutStep^[j] y=U
  obtain ⟨z,t,zp,zy,tl,hit⟩ := h
  have wt : W t := ⟨z,zp,zy,hit⟩
  have anyW : ∃ j, W j := ⟨t,wt⟩
  let j := Nat.find anyW
  obtain ⟨y,yp,yy,path⟩ := Nat.find_spec anyW
  change shortcutStep^[j] y=U at path
  have jp : 0 < j := by
    by_contra! hj
    rw [show j=0 by omega] at path
    change y=U at path
    omega
  have high (i : ℕ) (ip : 0 < i) (ij : i ≤ j) : Y < shortcutStep^[i] y := by
    by_contra! low
    have wr : W (j-i) := ⟨shortcutStep^[i] y,iter_pos i y yp,low,by
      rw [←iterate_add_apply,Nat.sub_add_cancel ij]; exact path⟩
    exact Nat.find_min anyW (show j-i < j by omega) wr
  have up := high 1 (by decide) jp
  change Y < shortcutStep y at up
  have eq := step_cases y
  exact ⟨y,j,yp,yy,(Nat.find_min' anyW wt).trans tl,path,by omega,high⟩

/-- The affine intercept, divided by the odd slope, costs at most one
starting-value unit per step on a path which stays above its start. -/
private theorem envelope {y : ℕ} (yp : 0 < y) (i : ℕ) (iy : i ≤ y)
    (safe : ∀ h, h ≤ i → y ≤ shortcutStep^[h] y) :
    ∃ a ≤ i, 3^a*y ≤ 2^i*shortcutStep^[i] y ∧ 2^i*shortcutStep^[i] y ≤ 3^a*(y+i) := by
  induction i with
  | zero => exact ⟨0,le_rfl,by simp,by simp⟩
  | succ i ih =>
    have il : i ≤ y := by omega
    obtain ⟨a,ai,lo,up⟩ := ih il (fun h hh => safe h (by omega))
    let z := shortcutStep^[i] y
    change 3^a*y ≤ 2^i*z at lo
    change 2^i*z ≤ 3^a*(y+i) at up
    have yz : y ≤ z := safe i (by omega)
    have big : 2^i ≤ 2*3^a := by
      apply Nat.le_of_mul_le_mul_right _ yp
      calc
        2^i*y ≤ 2^i*z := Nat.mul_le_mul_left _ yz
        _ ≤ 3^a*(y+i) := up
        _ ≤ 3^a*(y+y) := Nat.mul_le_mul_left _ (by omega)
        _ = 2*3^a*y := by ring
    have step : 2^(i+1)*shortcutStep^[i+1] y=2^i*(2*shortcutStep z) := by
      rw [iterate_succ_apply',pow_succ]; dsimp only [z]; ring
    obtain e|o := step_cases z
    · rw [step,e]
      exact ⟨a,by omega,lo,up.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · rw [step,o]
      refine ⟨a+1,by omega,?_,?_⟩
      · rw [pow_succ]
        nlinarith only [Nat.mul_le_mul_left 3 lo, Nat.zero_le (2^i)]
      · rw [pow_succ]
        nlinarith only [Nat.mul_le_mul_left 3 up,big,Nat.zero_le (3^a)]

def follows (Y U : ℕ) : ℕ → ℕ → Bool
  | 0, z => decide (z=U)
  | j+1, z =>
    let v := shortcutStep z
    decide (Y < v) && follows Y U j v

private theorem follows_true {Y U y j : ℕ} (hit : shortcutStep^[j] y=U)
    (high : ∀ i, 0 < i → i ≤ j → Y < shortcutStep^[i] y) : follows Y U j y=true := by
  induction j generalizing y with
  | zero => simpa [follows] using hit
  | succ j ih =>
    apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true (high 1 (by omega) (by omega)),ih
      (by simpa only [iterate_succ_apply] using hit)
      (fun i ip ij => by simpa only [iterate_succ_apply] using high (i+1) (by omega) (by omega))⟩

def clockTest (Y U j a : ℕ) : Bool :=
  let q := 2^j*U/3^a
  let low := max (q-j) ((2*Y+3)/3)
  let top := min q Y
  (List.range (top+1-low)).any fun d => follows Y U j (low+d)

def check (Y U L : ℕ) : Bool :=
  (List.range (L+1)).any fun j => (List.range (j+1)).any fun a => clockTest Y U j a

theorem check_complete {Y U L : ℕ} (far : Y < U) (size : 3*L ≤ 2*Y+1)
    (h : ∃ y j : ℕ, 0 < y ∧ y ≤ Y ∧ j ≤ L ∧ shortcutStep^[j] y=U) : check Y U L=true := by
  obtain ⟨y,j,yp,yy,jl,hit,band,high⟩ := last_point far h
  have safe (i : ℕ) (ij : i ≤ j) : y ≤ shortcutStep^[i] y := by
    cases i with
    | zero => simp
    | succ i => exact yy.trans (high (i+1) (by omega) ij).le
  obtain ⟨a,aj,lo,up⟩ := envelope yp j (by omega) safe
  rw [hit] at lo up
  let q := 2^j*U/3^a
  have yl : y ≤ q := (Nat.le_div_iff_mul_le (by positivity : 0 < (3:ℕ)^a)).mpr (by rwa [Nat.mul_comm])
  have qu : q ≤ y+j := (Nat.div_le_of_le_mul up)
  let b := max (q-j) ((2*Y+3)/3)
  have byy : b ≤ y := max_le (by omega) (by omega)
  have yh : y ≤ min q Y := le_min yl yy
  simp only [check,List.any_eq_true,List.mem_range]
  refine ⟨j,by omega,a,by omega,?_⟩
  unfold clockTest
  apply List.any_eq_true.mpr
  refine ⟨y-b,List.mem_range.mpr ?_,?_⟩
  · change y-b < min q Y+1-b
    omega
  · change follows Y U j (b+(y-b))=true
    rw [Nat.add_sub_of_le byy]
    exact follows_true hit high


theorem miss_of_check {B U : ℕ} (far : B/196609 < U) (size : 3*(B.log2+1) ≤ 2*(B/196609)+1)
    (checked : check (B/196609) U (B.log2+1)=false) :
    TriplingShortAncestorResidual.shortAncestor B U=false := by
  cases h : TriplingShortAncestorResidual.shortAncestor B U with
  | false => rfl
  | true =>
    obtain ⟨y,j,yp,fee,jl,hit⟩ := (TriplingShortAncestorResidual.shortAncestor_iff B U).mp h
    have yy : y ≤ B/196609 := (Nat.le_div_iff_mul_le (by decide : 0 < 196609)).mpr
      (by simpa only [Nat.mul_comm] using fee)
    have bad := check_complete far size ⟨y,j,yp,yy,jl,hit⟩
    rw [checked] at bad
    contradiction

private theorem checked : check 1059600163814784713992626926003373006914766368421834366 1874942357467149070500387485651374471648547708361435897465209 198 = false := by decide +kernel

open DelayedUpperEscape

/-- A genuine sparse, delayed-paid parent for which the full upper search fails. -/
theorem upper_miss : TriplingShortAncestorResidual.shortAncestor B0 (9*B0-1)=false := by
  apply miss_of_check (by decide +kernel) (by decide +kernel)
  exact checked

theorem strict_sparse : TriplingMersenneSupport.S B0 ∧
    TriplingFullHorizonResidual.Residual4 B0 ∧ ¬DelayedUpperEscape.R B0 :=
  strict_of_upper_miss upper_miss

#print axioms check_complete
#print axioms upper_miss
#print axioms strict_sparse
end CollatzConjecture.LastAffordableCertificate
