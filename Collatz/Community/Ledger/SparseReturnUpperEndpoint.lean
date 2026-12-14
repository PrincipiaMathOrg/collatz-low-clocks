import Collatz.Community.Ledger.SparseReturnClockBarrier
import Collatz.Community.Ledger.DeepMersenneMixedPurchase

/-! # Buying the upper arm across a forward endpoint obstruction

The upper orbit near −55 stays above twice its original parent throughout
the dyadic window. Its positive clocks avoid the upper endpoints of all
admitted parents. On a cofinal subfamily of the proved sparse barrier,
one fixed ordinary path from a genuinely affordable admitted integer
nevertheless reaches the initial upper arm in 62 steps.
-/

namespace CollatzConjecture.SparseReturnUpperEndpoint

open Function
open TriplingMersenneSupport (S)
open OriginalReturnClockBarrier (Barrier)
open private mag gain gain_add high_block highs stays center_bound shift factors from
  Collatz.Community.Ledger.OriginalReturnClockBarrier

local notation "T" => shortcutStep

private theorem upper_quarter (j : ℕ) : 2^j ≤ 4*gain j 55 := by
  let k:=j/11
  let r:=j%11
  have er : j=11*k+r := by dsimp [k,r];omega
  have rk : r < 11 := Nat.mod_lt _ (by decide)
  have small : 2^r ≤ 4*gain r 55 := by interval_cases r <;> decide
  rw [er,pow_add,pow_mul,gain_add,(high_block k).1,(high_block k).2,
    show (2:ℕ)^11=2048 by decide]
  calc
    2048^k*2^r ≤ 2187^k*(4*gain r 55) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) k) small
    _ = 4*(2187^k*gain r 55) := by ring

/-- All these upper iterates exceed twice the original parent. -/
theorem upper_stays_above {B d w : ℕ} (big : 491 ≤ B)
    (row : B+6=2^d*w) (j : ℕ) (lim : j ≤ d) : 2*B < T^[j] (9*B-1) := by
  have ub : 9*B-1+55=2^d*(9*w) := by rw [show 9*B-1+55=9*(B+6) by omega,row];ring
  obtain ⟨a,ea,va⟩ := factors ub j lim
  have fee := Nat.mul_le_mul_right a (upper_quarter j)
  rw [Nat.mul_assoc,←ea,←va] at fee
  have bound := center_bound (stays highs (by decide) (a:=55) (by decide) j)
  omega

/-- A positive clock never lands on the upper endpoint of any admitted
original parent, even at unrestricted numerical price. -/
theorem positive_clock {B d w j : ℕ} (bp : 0 < B) (row : B+6=2^d*w)
    (pos : 0 < j) (lim : j ≤ d) : (T^[j] (9*B-1))%81≠8 := by
  have ub : 9*B-1+55=2^d*(9*w) := by rw [show 9*B-1+55=9*(B+6) by omega,row];ring
  have div (p : ℕ) (gp : p∣gain j 55) :
      9*p∣T^[j] (9*B-1)+mag^[j] 55 := by
    obtain ⟨q,eqn⟩ := gp
    refine ⟨2^(d-j)*q*w,?_⟩
    rw [shift ub j lim,eqn]
    ring
  by_cases rich : 3 ≤ j
  · have gp : 9∣gain j 55 := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le rich
      rw [gain_add,show gain 3 55=9 by decide];exact dvd_mul_right _ _
    have bound := div 9 gp
    have member := stays highs (by decide) (a:=55) (by decide) j
    have miss : (mag^[j] 55)%81≠73 := of_decide_eq_true
      (List.all_eq_true.mp (by decide : highs.all (fun b => decide (b%81≠73))=true) _ member)
    omega
  · have gp : 3∣gain j 55 := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
      rw [gain_add,show gain 1 55=3 by decide];exact dvd_mul_right _ _
    have bound := div 3 gp
    have whereJ : j=1 ∨ j=2 := by omega
    rcases whereJ with rfl|rfl
    · rw [show mag^[1] 55=82 by decide] at bound
      omega
    · rw [show mag^[2] 55=41 by decide] at bound
      omega

theorem no_forward_endpoint {B d w c : ℕ} (big : 491 ≤ B) (row : B+6=2^d*w)
    (cp : 0 < c) (cheaper : c < B) (admitted : c%9=1) (j : ℕ) (lim : j ≤ d) :
    T^[j] (9*B-1)≠c ∧ T^[j] (9*B-1)≠9*c-1 := by
  refine ⟨by have := upper_stays_above big row j lim;omega,?_⟩
  cases j with
  | zero => change 9*B-1≠9*c-1;omega
  | succ j =>
    have phase := positive_clock (by omega : 0 < B) row (j:=j+1) (by omega) lim
    omega

abbrev phaseBase : ℕ := 495436895002952149188290074
abbrev donorBase : ℕ := 39291654948993892351
private abbrev liftPhase : ℕ := 527400481075226974030262

set_option maxRecDepth 4000 in
/-- The chronological 62-step path, verified for every parameter by its
dyadic affine identity; precisely 56 of the inputs are odd. -/
theorem donor_path (t : ℕ) :
    T^[62] (donorBase+9*2^62*t)=9*(phaseBase+3^56*t)-55 := by
  rw [show donorBase+9*2^62*t=donorBase+2^62*(9*t) by ring,shortcutIterate_add_pow,
    show T^[62] donorBase=4458932055026569342694610611 by decide +kernel,
    show shortcutSlope 62 donorBase=3^56 by decide +kernel]
  dsimp only [phaseBase]
  omega

private theorem address (N : ℕ) :
    ∃ m t, N < m ∧ 2^(244+486*m)=phaseBase+3^56*t := by
  obtain ⟨m,e,w,ml,_,ex,ew,matchw⟩ :=
    DeepMersenneTernaryRealization.cofactor_residue 5 56 liftPhase N
  change e=486*m at ex
  change 729*w+1=2^e at ew
  have hit : 2^(244+486*m) ≡ phaseBase [MOD 3^56] := calc
    _ = 2^244*(729*w+1) := by rw [pow_add,←ex,←ew]
    _ ≡ 2^244*(729*liftPhase+1) [MOD 3^56] :=
      ((matchw.mul_left 729).add_right 1).mul_left _
    _ ≡ phaseBase [MOD 3^56] := by decide +kernel
  have le : phaseBase ≤ 2^(244+486*m) := (by decide : phaseBase ≤ 2^244).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  obtain ⟨t,et⟩ := (Nat.modEq_iff_exists_eq_add le).mp hit.symm
  exact ⟨m,t,ml,et⟩

/-- On cofinally many original sparse parents with the full-window barrier,
no cheaper admitted endpoint is on the upper forward window. An admitted
label at price 9·196609·C < B reaches that same initial upper in 62 ordinary steps. -/
theorem backward_purchase (N : ℕ) :
    ∃ B C, N < B ∧ 0 < C ∧ C%9=1 ∧ 9*196609*C < B ∧ S B ∧ Barrier B (B.log2+1) ∧
      T^[62] C=9*B-1 ∧ C%144=127 ∧ 62 ≤ B.log2+1 ∧
      ∀ c, 0 < c → c < B → c%9=1 → ∀ j ≤ B.log2+1,
        T^[j] (9*B-1)≠c ∧ T^[j] (9*B-1)≠9*c-1 := by
  obtain ⟨m,t,large,phase⟩ := address N
  obtain ⟨s,_,row,live,clock,wall⟩ := SparseReturnClockBarrier.progression m
  let B:=TriplingOneFamilySparseRequests.parent SparseReturnClockBarrier.row s
  let C:=donorBase+9*2^62*t
  change B+6=2^(244+486*m) at row
  change B.log2+1=244+486*m at clock
  have val : B+6=phaseBase+3^56*t := row.trans phase
  have fee : 9*196609*C < B := by dsimp only [C,donorBase,phaseBase] at val ⊢;omega
  have price : 491 ≤ B := by dsimp only [phaseBase] at val;omega
  have sz := @Nat.lt_two_pow_self (244+486*m)
  have toUpper : T^[62] C=9*B-1 := by
    rw [show C=donorBase+9*2^62*t from rfl,donor_path,←val]
    omega
  refine ⟨B,C,by omega,by dsimp [C,donorBase];omega,by dsimp [C,donorBase];omega,fee,live,wall,toUpper,
    by dsimp [C,donorBase];omega,by omega,?_⟩
  intro c cp cheap admitted j bound
  rw [clock] at bound
  exact no_forward_endpoint price (w:=1) (by simpa using row) cp cheap admitted j bound

end CollatzConjecture.SparseReturnUpperEndpoint
