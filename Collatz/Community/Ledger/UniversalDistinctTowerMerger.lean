import Collatz.Community.Ledger.DistinctTowerCycleProgressions
import Collatz.Community.Ledger.EarlierSparseGateCycleRelay
import Mathlib
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Payments at both original ranks for every fixed odd ternary unit

Fix an odd cofactor not divisible by three, a delay, and any starting grade.
Higher grades have ordinary adjacent and gap-three tower mergers at genuine sparse
parents and at actual parents on each of the three native rows. Each sparse
parent is constructed at the required price after selecting the cofactor.
The two ongoing universal ranked convergence conditions remain open.

The budget clock tracks the bit length of the available physical budget
for a witness at each grade. A cofactor can pay four consecutive original
comparisons together. The rank and marked request definitions are those
of PhysicalBinaryRank. The row-zero survival certificate in
EarlierSparseGateCycleRelay supplies the sparse parents.
-/

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function
open PhysicalBinaryRank (EarlierSparse threeDen threeCap threeCovered)
open NativeThreeTowerPayments (ceiling)

/-- Clock bounds in the actual budget U. Every pair of visits is distinct
through the first bound; the certified common clock is in a ten-step interval. -/
def BudgetClock (U s x y : ℕ) : Prop :=
  (∀ i ≤ U.size-s-38, ∀ j ≤ U.size-s-38, shortcutStep^[i] x ≠ shortcutStep^[j] y) ∧
  ∃ k, U.size-s-14 ≤ k ∧ k ≤ U.size-s-5 ∧ shortcutStep^[k] x = shortcutStep^[k] y

private theorem select_laps {U s base : ℕ} (room : s+base+5 ≤ U.size) :
    ∃ h, 4*(2^s*(3*2^(base+10*h))) ≤ U ∧
      U.size-s-14 ≤ base+10*h ∧ base+10*h ≤ U.size-s-5 := by
  let h := (U.size-s-base-5)/10
  have e : s+base+10*h+4 < U.size := by dsimp [h];omega
  have bound := Nat.lt_size.mp e
  have coef : 4*(2^s*(3*2^(base+10*h))) ≤ 2^(s+base+10*h+4) := by
    rw [show s+base+10*h+4=s+(base+10*h)+4 by omega,pow_add,pow_add]
    norm_num
    ring_nf
    omega
  exact ⟨h,coef.trans bound,by dsimp [h];omega,by dsimp [h];omega⟩

private theorem adjacent_budget_clock {s h U w : ℕ} (paid : AdjacentPaid s h w)
    (lo : U.size-s-14 ≤ 59+10*h) (hi : 59+10*h ≤ U.size-s-5) :
    BudgetClock U s (3^(s+2)*w-1) (3^(s+3)*w-1) := by
  obtain ⟨_,_,_,_,apart,meet⟩ := paid
  exact ⟨fun i il j jl => apart i (by omega) j (by omega),59+10*h,lo,hi,meet⟩

private theorem gap_budget_clock {s h U w : ℕ} (paid : DelayedPaid s h w)
    (lo : U.size-s-14 ≤ 48+10*h) (hi : 48+10*h ≤ U.size-s-5) :
    BudgetClock U s (3^s*w-1) (3^(s+3)*w-1) := by
  obtain ⟨_,_,_,apart,meet⟩ := paid
  exact ⟨fun i il j jl => apart i (by omega) j (by omega),48+10*h,lo,hi,meet⟩

/-- At every affordable grade, the delay for some unmarked adjacent comparison
tracks the bit length of the sparse budget, with explicit additive constants. -/
theorem sparse_adjacent_budget_clock {s B : ℕ} (room : s+64 ≤ (B/2).size) :
    ∃ w, Odd w ∧ w%3=1 ∧ (3^s*w)%4=1 ∧ B/4 < 2^s*w ∧ 2*(2^s*w) ≤ B ∧
      ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w)) ∧
      BudgetClock (B/2) s (3^(s+2)*w-1) (3^(s+3)*w-1) := by
  obtain ⟨h,enough,lo,hi⟩ := select_laps (base:=59) (by omega : s+59+5 ≤ (B/2).size)
  obtain ⟨w,wl,wh,unmarked,paid⟩ := sparse_delayed_adjacent enough
  exact ⟨w,paid.1,paid.2.1,paid.2.2.1,wl,wh,unmarked,adjacent_budget_clock paid lo hi⟩

theorem three_adjacent_budget_clock {s B : ℕ} (room : s+64 ≤ (ceiling B).size) :
    ∃ w, Odd w ∧ w%3=1 ∧ (3^s*w)%4=1 ∧ ceiling B/2 < 2^s*w ∧
      threeDen B*(2^s*w) ≤ threeCap B ∧ ¬threeCovered B (2^s*w) ∧
      BudgetClock (ceiling B) s (3^(s+2)*w-1) (3^(s+3)*w-1) := by
  obtain ⟨h,enough,lo,hi⟩ := select_laps (base:=59) (by omega : s+59+5 ≤ (ceiling B).size)
  obtain ⟨w,wl,wh,unmarked,paid⟩ := three_delayed_adjacent (B:=B) enough
  exact ⟨w,paid.1,paid.2.1,paid.2.2.1,wl,wh,unmarked,adjacent_budget_clock paid lo hi⟩

theorem sparse_gap_budget_clock {s B : ℕ} (grade : 1 ≤ s) (room : s+53 ≤ (B/2).size) :
    ∃ w, Odd w ∧ w%3=1 ∧ (3^s*w)%4=1 ∧ B/4 < 2^s*w ∧ 2*(2^s*w) ≤ B ∧
      ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w)) ∧
      BudgetClock (B/2) s (3^s*w-1) (3^(s+3)*w-1) := by
  obtain ⟨h,enough,lo,hi⟩ := select_laps (base:=48) (by omega : s+48+5 ≤ (B/2).size)
  obtain ⟨w,wl,wh,unmarked,paid⟩ := sparse_delayed_gap grade enough
  exact ⟨w,paid.1,paid.2.1,paid.2.2.1,wl,wh,unmarked,gap_budget_clock paid lo hi⟩

theorem three_gap_budget_clock {s B : ℕ} (grade : 1 ≤ s) (room : s+53 ≤ (ceiling B).size) :
    ∃ w, Odd w ∧ w%3=1 ∧ (3^s*w)%4=1 ∧ ceiling B/2 < 2^s*w ∧
      threeDen B*(2^s*w) ≤ threeCap B ∧ ¬threeCovered B (2^s*w) ∧
      BudgetClock (ceiling B) s (3^s*w-1) (3^(s+3)*w-1) := by
  obtain ⟨h,enough,lo,hi⟩ := select_laps (base:=48) (by omega : s+48+5 ≤ (ceiling B).size)
  obtain ⟨w,wl,wh,unmarked,paid⟩ := three_delayed_gap (B:=B) grade enough
  exact ⟨w,paid.1,paid.2.1,paid.2.2.1,wl,wh,unmarked,gap_budget_clock paid lo hi⟩

#print axioms sparse_adjacent_budget_clock
#print axioms three_adjacent_budget_clock
#print axioms sparse_gap_budget_clock
#print axioms three_gap_budget_clock
end CollatzConjecture.UniversalDistinctTowerMerger

/-!
# Four consecutive original tower edges on one cofactor

The signed adjacent anchor in DistinctTowerCycleProgressions has four
aligned upper values at the same 44-step clock. Their perturbation slopes
also agree after including the factors 3, 9, 27 and 81. The first edge
keeps its certified arbitrary delay. The other three share the
synchronized bounded-clock landing. The two nonfree comparisons
use the same cofactor and fit the same original parent budget.
-/
namespace CollatzConjecture.SimultaneousTowerChain
open Function
open UniversalDistinctTowerMerger (AdjacentPaid adjacent_tower_progression tower_of_adjacent_paid)
open PhysicalBinaryRank (Tower EarlierSparse threeDen threeCap threeCovered)
open NativeThreeTowerPayments (ceiling affordable_iff)
open UniversalDistinctTowerMerger (place_progression)
open private profile_of_double from Collatz.Community.Ledger.PhysicalBinaryRank
open private ceiling_floor from Collatz.Community.Ledger.NativeThreeTowerPayments

private def anchor (j : Fin 4) : ℤ := -(3:ℤ)^(j.val+1)*68377-1163

set_option maxRecDepth 10000 in
private theorem anchor_trace (j : Fin 4) :
    (shortcutRationalNumeratorStep 1163)^[44] (anchor j) = -3875 ∧
      shortcutRationalOddCount 1163 44 (anchor j)+(j.val+1)=26 := by
  fin_cases j <;> decide +kernel

private theorem upper_value {c h a : ℕ} (cp : 0 < c)
    (lift : 1163*c+68377=2^(44+10*h)*a) (j : Fin 4) :
    1163 * (shortcutStep^[44] (3^(j.val+1)*c-1):ℤ) =
      -3875 + 2^(10*h)*(3^26*(a:ℤ)) := by
  have start :
      (1163:ℤ)*((3^(j.val+1)*c-1:ℕ):ℤ) =
        anchor j + 2^(44+10*h)*((3^(j.val+1)*a:ℕ):ℤ) := by
    have p : 1≤ 3^(j.val+1)*c := Nat.succ_le_of_lt (by positivity)
    rw [Nat.cast_sub p]
    push_cast
    have e : (1163:ℤ)*(c:ℤ)+68377=2^(44+10*h)*(a:ℤ) := by exact_mod_cast lift
    unfold anchor
    rw [show (2:ℤ)^(44+10*h)*(3^(j.val+1)*(a:ℤ))=
      3^(j.val+1)*(2^(44+10*h)*(a:ℤ)) by ring,←e]
    ring
  have trace := anchor_trace j
  have land := shortcutRational_lift_numerator (by decide : (1163:ℤ)%2=1) start trace.1 rfl
  push_cast at land
  rw [show (3:ℤ)^shortcutRationalOddCount 1163 44 (anchor j)*
      (3^(j.val+1)*(a:ℤ)) = 3^26*(a:ℤ) by rw [←mul_assoc,←pow_add,trace.2]] at land
  exact land

/-- All four upper arms have the very same 44-step landing. -/
theorem four_upper_meet {c h a : ℕ} (cp : 0 < c)
    (lift : 1163*c+68377=2^(44+10*h)*a) (j : Fin 4) :
    shortcutStep^[44] (3^(j.val+1)*c-1)=shortcutStep^[44] (3*c-1) := by
  have here := upper_value cp lift j
  have first := upper_value cp lift (0:Fin 4)
  change 1163*(shortcutStep^[44] (3*c-1):ℤ)=_ at first
  exact_mod_cast (show (shortcutStep^[44] (3^(j.val+1)*c-1):ℤ)=
    (shortcutStep^[44] (3*c-1):ℤ) by omega)

/-- The first edge retains the delay certificate and the four upper
values synchronize at clock 44. -/
def ChainPaid (s h w : ℕ) : Prop :=
  AdjacentPaid s h w ∧
    ∀ j : Fin 4, shortcutStep^[44] (3^(s+3+j.val)*w-1)=shortcutStep^[44] (3^(s+3)*w-1)

theorem chain_phases {s h w : ℕ} (paid : ChainPaid s h w) :
    (3^s*w)%4=1 ∧ (3^(s+1)*w)%4=3 ∧ (3^(s+2)*w)%4=1 ∧ (3^(s+3)*w)%4=3 := by
  have first := paid.1.2.2.1
  have step (k : ℕ) : 3^(s+k)*w=3^k*(3^s*w) := by rw [pow_add];ring
  refine ⟨first,?_,?_,?_⟩ <;> rw [step,Nat.mul_mod,first] <;> decide

theorem four_tower_labels {s h w : ℕ} (paid : ChainPaid s h w)
    {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ j≤ 3, Tower P (s+j) w := by
  intro j hj
  by_cases first : j=0
  · subst j
    exact tower_of_adjacent_paid paid.1 inv
  · have a := paid.2 ⟨j-1,by omega⟩
    have b := paid.2 ⟨j,by omega⟩
    dsimp only at a b
    rw [show s+3+(j-1)=s+j+2 by omega] at a
    rw [show s+3+j=s+j+3 by omega] at b
    have left := OneFamilyChainEndToEnd.label_iterate inv 44 (3^(s+j+2)*w-1)
    have right := OneFamilyChainEndToEnd.label_iterate inv 44 (3^(s+j+3)*w-1)
    rw [a] at left
    rw [b] at right
    exact left.trans right.symm

private theorem chain_in_window {s h U : ℕ}
    (large : 4*(2^(s+3)*(3*2^(59+10*h)))≤ U) :
    ∃ w, U/2< 2^(s+3)*w ∧ 2^(s+3)*w≤ U ∧ ChainPaid s h w := by
  obtain ⟨r,rlt,all⟩ := adjacent_tower_progression s h
  obtain ⟨k,lo,hi⟩ := place_progression (by positivity) rlt large
  let w := r+3*2^(59+10*h)*k
  obtain ⟨wp,odd,unit,phase,a,lift,_,meet⟩ := all k
  let c := 3^(s+2)*w
  have cp : 0< c := by dsimp [c];positivity
  change 1163*c+68377=2^(44+10*h)*a at lift
  have upper : 3^(s+3)*w=3*c := by
    dsimp [c]
    rw [show s+3=(s+2)+1 by omega,pow_succ]
    ring
  have first : 1163*(c-1)+69540=2^(44+10*h)*a := by omega
  have second : 1163*(3*c-1)+206294=2^(44+10*h)*(3*a) := by
    calc
      _ = 3*(1163*c+68377) := by omega
      _ = _ := by rw [lift];ring
  have eight : (c-1)%8=4 := by
    have fe : 2^(44+10*h)*a=8*(2^(41+10*h)*a) := by
      rw [show 44+10*h=3+(41+10*h) by omega,pow_add]
      ring
    rw [fe] at first
    omega
  refine ⟨w,lo,hi,⟨⟨odd,unit,phase,eight,?_,meet⟩,?_⟩⟩
  · intro i il j jl
    rw [upper]
    exact DistinctTowerPhaseSeparation.adjacent_no_early first second il jl
  · intro j
    rw [upper,show 3^(s+3+j.val)*w=3^(j.val+1)*c by
      dsimp [c];rw [show s+3+j.val=(j.val+1)+(s+2) by omega,pow_add];ring]
    exact four_upper_meet cp lift j

private theorem price_range {s j w : ℕ} (hj : j≤ 3) :
    2^(s+j)*w≤ 2^(s+3)*w ∧ 2^(s+3)*w≤ 8*(2^(s+j)*w) := by
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      2^(s+3)*w ≤ 2^((s+j)+3)*w :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 8*(2^(s+j)*w) := by rw [pow_add];ring

private theorem no_earlier {e w B : ℕ} (unit : w%3=1) :
    ¬EarlierSparse B (2^e*w) := by
  intro marked
  have profile := profile_of_double marked.1
  cases e with
  | zero => simp only [pow_zero,one_mul] at profile;omega
  | succ e => rw [pow_succ,show 2^e*2*w=2*(2^e*w) by ring] at profile;omega

/-- The largest edge determines placement. All four prices fit the same
literal sparse budget and all four fail its original coverage predicate. -/
theorem sparse_chain {s h B : ℕ}
    (large : 4*(2^(s+3)*(3*2^(59+10*h)))≤ B/2) :
    ∃ w, ChainPaid s h w ∧ B/4< 2^(s+3)*w ∧ ∀ j≤ 3,
      2*(2^(s+j)*w)≤ B ∧
      ¬(196609*(8*(2^(s+j)*w)-1)≤ B ∨ EarlierSparse B (2^(s+j)*w)) := by
  obtain ⟨w,lo,hi,pay⟩ := chain_in_window large
  have big : B/4< 2^(s+3)*w := by omega
  have unit := pay.1.2.1
  have wp : 0< w := by omega
  refine ⟨w,pay,big,?_⟩
  intro j hj
  obtain ⟨up,dn⟩ := price_range (s:=s) (w:=w) hj
  have pos : 0< 2^(s+j)*w := by positivity
  refine ⟨by omega,?_⟩
  rintro (cash|old)
  · omega
  · exact no_earlier unit old

/-- The same cofactor and its four edge prices fit the unchanged native
Three budget, with no edge paid by the 1024 interval. -/
theorem three_chain {s h B : ℕ}
    (large : 4*(2^(s+3)*(3*2^(59+10*h)))≤ ceiling B) :
    ∃ w, ChainPaid s h w ∧ ceiling B/2< 2^(s+3)*w ∧ ∀ j≤ 3,
      threeDen B*(2^(s+j)*w)≤ threeCap B ∧ ¬threeCovered B (2^(s+j)*w) := by
  obtain ⟨w,lo,hi,pay⟩ := chain_in_window large
  have floor := ceiling_floor B
  have unit := pay.1.2.1
  have wp : 0< w := by omega
  refine ⟨w,pay,lo,?_⟩
  intro j hj
  obtain ⟨up,dn⟩ := price_range (s:=s) (w:=w) hj
  have pos : 0< 2^(s+j)*w := by positivity
  exact ⟨affordable_iff.mpr (up.trans hi),by unfold threeCovered;omega⟩

#print axioms four_upper_meet
#print axioms chain_phases
#print axioms four_tower_labels
#print axioms sparse_chain
#print axioms three_chain
end CollatzConjecture.SimultaneousTowerChain

/-!
# Genuine sparse parents for upper-half binary indices

For each sufficiently large binary index u, construct a genuine sparse
parent whose unchanged budget places u in its upper half. This allows
a preassigned growing cofactor or grade to be used at an actual sparse
parent. Residual4 membership is a separate condition.
-/
namespace CollatzConjecture.SparseBudgetParents

open TriplingMersenneSupport (S)
open private row_zero_stays drops_false from Collatz.Community.Ledger.EarlierSparseGateCycleRelay

private theorem parent_coordinates {h m : ℕ} (deep : 2 ≤ h)
    (phase : m ≡ 464*71^h [MOD 81]) :
    ∃ B, 3*B+2=8^h*m ∧ B%432=154 := by
  have inverse : (8:ℕ)^h*71^h ≡ 1 [MOD 81] := by
    simpa only [mul_pow,one_pow] using (show 8*71 ≡ 1 [MOD 81] by decide).pow h
  have oddPart : 8^h*m ≡ 464 [MOD 81] := calc
    _ ≡ 8^h*(464*71^h) [MOD 81] := phase.mul_left _
    _ = 464*(8^h*71^h) := by ring
    _ ≡ 464*1 [MOD 81] := inverse.mul_left _
    _ = 464 := by decide
  have fac : 16 ∣ 8^h*m := dvd_mul_of_dvd_left
    (dvd_trans (by decide : 16 ∣ (8:ℕ)^2) (pow_dvd_pow 8 deep)) _
  have evenPart : 8^h*m ≡ 464 [MOD 16] := by
    change (8^h*m)%16=0
    exact Nat.mod_eq_zero_of_dvd fac
  have total : 8^h*m % 1296=464 := Nat.mod_lcm evenPart oddPart
  exact ⟨(8^h*m-2)/3,by omega,by omega⟩

private theorem choose_scale {X : ℕ} (large : 160*8^80 ≤ X) :
    ∃ h, 80 ≤ h ∧ 160*8^h ≤ X ∧ X < 1280*8^h := by
  let n := X/160
  have big : 8^80 ≤ n := by dsimp [n];omega
  have pos : n ≠ 0 := by omega
  let h := Nat.log 8 n
  have deep : 80 ≤ h := (Nat.le_log_iff_pow_le (by decide) pos).mpr big
  have lo : 8^h ≤ X/160 := Nat.pow_log_le_self 8 pos
  have hi : X/160 < 8^h*8 := by
    simpa only [h,n,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1< 8) n
  exact ⟨h,deep,by omega,by omega⟩

/-- The row-zero survival certificate supplies a sparse parent even when
the binary index is prescribed before selecting the parent. -/
theorem exists_sparse_parent {u : ℕ} (large : 160*8^80 ≤ 6*u+2) :
    ∃ B, S B ∧ 2*u ≤ B ∧ B < 4*u := by
  let X := 6*u+2
  obtain ⟨h,deep,low,high⟩ := choose_scale large
  let p := 8^h
  have pp : 0 < p := Nat.pow_pos (by decide)
  change 160*p ≤ X at low
  change X < 1280*p at high
  let q := X/p
  have floor : p*q ≤ X := Nat.mul_div_le _ _
  have next : X < p*(q+1) := Nat.lt_mul_div_succ _ pp
  have qlo : 160 ≤ q := (Nat.le_div_iff_mul_le pp).mpr low
  have qhi : q < 1280 := (Nat.div_lt_iff_lt_mul pp).mpr high
  let a := q+1
  let r := 464*71^h%81
  let m := a + ((r+81-a%81)%81)
  have rlt : r< 81 := Nat.mod_lt _ (by decide)
  have alt : a%81< 81 := Nat.mod_lt _ (by decide)
  have phase : m ≡ 464*71^h [MOD 81] := by
    change (a+((r+81-a%81)%81))%81=r
    omega
  have mb : a ≤ m ∧ m ≤ q+81 := by dsimp [m,a];omega
  obtain ⟨B,form,modB⟩ := parent_coordinates (h:=h) (by omega) phase
  change 3*B+2=p*m at form
  have start := (Nat.mul_le_mul_left p mb.1)
  have last := Nat.mul_le_mul_left p mb.2
  change p*(q+1) ≤ p*m at start
  rw [show p*(q+81) = p*q+81*p by ring] at last
  have upper : p*m ≤ X+81*p := last.trans (Nat.add_le_add_right floor _)
  have bounds : 2*u ≤ B ∧ B < 4*u := by dsimp [X] at *;omega
  have mlo : 149 ≤ m := by dsimp [a] at mb;omega
  have mhi : m ≤ 1445 := by omega
  have pos : 154 ≤ B := by omega
  have stays := row_zero_stays deep mlo mhi form pos
  refine ⟨B,?_,bounds⟩
  apply TriplingMersenneSupport.sparse_of_row_zero
  all_goals first | exact drops_false _ _ _ stays | exact pos | omega

#print axioms exists_sparse_parent
end CollatzConjecture.SparseBudgetParents


namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function
open PhysicalBinaryRank (Tower EarlierSparse threeDen threeCap threeCovered)
open TriplingNineStackedThree (Bottom)
open TriplingMersenneSupport (S)
open private profile_of_double from Collatz.Community.Ledger.PhysicalBinaryRank

/-- Prescribe the cofactor before all the budgets and prescribe the delay
before the grade. One ordinary merger then pays the same unmarked adjacent
comparison at a genuine sparse parent and at actual parents on all three
native rows. The sparse parent is certified in S. -/
theorem fixed_odd_unit_all_original_wallets {w : ℕ} (odd : Odd w) (unit : w%3 ≠ 0)
    (h H : ℕ) :
    ∃ s > H, ∃ clock, (clock=59+10*h ∨ clock=60+10*h) ∧ (3^s*w)%4=1 ∧
      (∀ i ≤ 35+10*h, ∀ j ≤ 35+10*h,
        shortcutStep^[i] (3^(s+2)*w-1) ≠ shortcutStep^[j] (3^(s+3)*w-1)) ∧
      shortcutStep^[clock] (3^(s+2)*w-1)=shortcutStep^[clock] (3^(s+3)*w-1) ∧
      (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Tower P s w) ∧
      (∃ B, S B ∧ B/4 < 2^s*w ∧ 2*(2^s*w) ≤ B ∧
        ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w))) ∧
      ∃ b224 b303 b314, b224%288=244 ∧ b303%144=91 ∧ b314%288=82 ∧
        b224 < 4*(2^s*w)+288 ∧ b303 < (2^s*w+1)/2+144 ∧ b314 < 2*(2^s*w)+288 ∧
        ∀ B ∈ [b224,b303,b314], Bottom B ∧ threeDen B*(2^s*w) ≤ threeCap B ∧
          ¬threeCovered B (2^s*w) := by
  obtain ⟨s,hs,clock,timing,phase,early,meet,native⟩ :=
    fixed_odd_unit_native_adjacent odd unit h (max H 250)
  have grade : 250 ≤ s := by omega
  have wp : 0 < w := by omega
  have exp : (2:ℕ)^250 ≤ 2^s := Nat.pow_le_pow_right (by decide) grade
  have big : (2:ℕ)^250 ≤ 2^s*w := exp.trans (Nat.le_mul_of_pos_right _ wp)
  have fixed : 160*8^80 ≤ (2:ℕ)^250 := by decide
  obtain ⟨B,live,fee,upper⟩ :=
    SparseBudgetParents.exists_sparse_parent (u:=2^s*w) (by omega)
  have unpaid : ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w)) := by
    rintro (cost|gate)
    · omega
    · have prof := profile_of_double gate.1
      obtain ⟨v,hv⟩ := (show 2 ∣ 2^s from pow_dvd_pow 2 (by omega : 1 ≤ s))
      rw [hv,mul_assoc] at prof
      omega
  refine ⟨s,by omega,clock,timing,phase,early,meet,?_,⟨B,live,by omega,fee,unpaid⟩,native⟩
  intro P inv
  have lower := OneFamilyChainEndToEnd.label_iterate inv clock (3^(s+2)*w-1)
  rw [meet] at lower
  exact lower.trans (OneFamilyChainEndToEnd.label_iterate inv clock (3^(s+3)*w-1)).symm

#print axioms fixed_odd_unit_all_original_wallets
end CollatzConjecture.UniversalDistinctTowerMerger

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function
open private lowStep lowOdds lowOdds_add direct_cycles
  from Collatz.Community.Ledger.DistinctTowerCycleProgressions

/-- The dyadic exit condition has the matching odd-denominator component. -/
theorem gap_complement_exit_congruence {c h a : ℕ}
    (lift : 1163*c+814709=2^(46+10*h)*a)
    (dyadic : 3^(4+7*h)*a ≡ exitResidue [MOD 32768]) :
    3^(4+7*h)*a ≡ exitResidue [MOD exitModulus] := by
  have step : (2:ℕ)^10 ≡ 3^7 [MOD 1163] := by decide
  have cycle : (2:ℕ)^(10*h) ≡ 3^(7*h) [MOD 1163] := by
    rw [pow_mul,pow_mul]
    exact step.pow h
  have input : (2:ℕ)^(46+10*h)*a ≡ 814709 [MOD 1163] := by
    rw [←lift]
    change (1163*c+814709)%1163=814709%1163
    rw [Nat.mul_add_mod_self_left]
  have compat : (3:ℕ)^4*814709 ≡ 2^46*exitResidue [MOD 1163] := by decide
  have shifted : 2^46*(3^(4+7*h)*a) ≡ 2^46*exitResidue [MOD 1163] := calc
    _ = (2:ℕ)^46*(3^(7*h)*a)*3^4 := by rw [pow_add];ring
    _ ≡ 2^46*(2^(10*h)*a)*3^4 [MOD 1163] :=
      ((cycle.symm.mul_right a).mul_left (2^46)).mul_right (3^4)
    _ = 2^(46+10*h)*a*3^4 := by rw [pow_add];ring
    _ ≡ 814709*3^4 [MOD 1163] := input.mul_right (3^4)
    _ = 3^4*814709 := Nat.mul_comm _ _
    _ ≡ _ [MOD 1163] := compat
  have oddMod : 3^(4+7*h)*a ≡ exitResidue [MOD 1163] :=
    Nat.ModEq.cancel_left_of_coprime (by decide) shifted
  have merged := Nat.mod_lcm oddMod dyadic
  simpa only [show Nat.lcm 1163 32768=exitModulus by decide] using merged

set_option maxRecDepth 10000 in
private theorem gap_complement_pair {c h a : ℕ} (cp : 0< c)
    (lift : 1163*c+814709=2^(46+10*h)*a) :
    1163*shortcutStep^[46+10*h] (c-1)+4637=3^23*(3^(4+7*h)*a) ∧
      1163*shortcutStep^[46+10*h] (27*c-1)+3875=3^21*(3^(4+7*h)*a) := by
  have lin : (1163:ℤ)*(c:ℤ)+814709=2^(46+10*h)*(a:ℤ) := by exact_mod_cast lift
  have lx : (1163:ℤ)*((c-1:ℕ):ℤ)=(-815872)+2^(46+10*h)*(a:ℤ) := by
    rw [Nat.cast_sub cp,←lin]
    push_cast
    ring
  have ly : (1163:ℤ)*((27*c-1:ℕ):ℤ)=(-21998306)+2^(46+10*h)*((27*a:ℕ):ℤ) := by
    rw [Nat.cast_sub (by omega : 1≤ 27*c)]
    push_cast
    rw [show (2:ℤ)^(46+10*h)*(27*(a:ℤ)) = 27*(2^(46+10*h)*(a:ℤ)) by ring,←lin]
    ring
  have lstart : lowStep^[46] (-815872)=-4637 ∧ lowOdds 46 (-815872)=27 := by decide +kernel
  have rstart : lowStep^[46] (-21998306)=-3875 ∧ lowOdds 46 (-21998306)=22 := by decide +kernel
  obtain ⟨left,leftOdds⟩ := direct_cycles (-4637) (Or.inl rfl) h
  obtain ⟨right,rightOdds⟩ := direct_cycles (-3875) (Or.inr rfl) h
  have x := shortcutRational_lift_numerator (D:=1163) (H:=0) (by decide)
    (by simpa only [add_zero] using lx)
    (show lowStep^[46+10*h] (-815872)=-4637 by
      rw [Nat.add_comm,iterate_add_apply,lstart.1,left])
    (show lowOdds (46+10*h) (-815872)=27+7*h by
      rw [lowOdds_add,lstart.1,lstart.2,leftOdds])
  have y := shortcutRational_lift_numerator (D:=1163) (H:=0) (by decide)
    (by simpa only [add_zero] using ly)
    (show lowStep^[46+10*h] (-21998306)=-3875 by
      rw [Nat.add_comm,iterate_add_apply,rstart.1,right])
    (show lowOdds (46+10*h) (-21998306)=22+7*h by
      rw [lowOdds_add,rstart.1,rstart.2,rightOdds])
  simp only [pow_zero,one_mul] at x y
  push_cast at y
  have receiptL : (3:ℤ)^(27+7*h)*(a:ℤ)=3^23*(3^(4+7*h)*(a:ℤ)) := by
    rw [show 27+7*h=23+(4+7*h) by omega,pow_add]
    ring
  have receiptR : (3:ℤ)^(22+7*h)*(27*(a:ℤ))=3^21*(3^(4+7*h)*(a:ℤ)) := by
    rw [show 22+7*h=18+(4+7*h) by omega,pow_add]
    ring
  rw [receiptL] at x
  rw [receiptR] at y
  have lo : (1163:ℤ)*(shortcutStep^[46+10*h] (c-1):ℤ)+4637=3^23*(3^(4+7*h)*(a:ℤ)) := by
    omega
  have hi : (1163:ℤ)*(shortcutStep^[46+10*h] (27*c-1):ℤ)+3875=3^21*(3^(4+7*h)*(a:ℤ)) := by
    omega
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

/-- The original gap-three arms share the same ordinary tail as the two
established phases, now at one common physical clock. -/
theorem gap_complement_merge {c h a : ℕ} (cp : 0< c)
    (lift : 1163*c+814709=2^(46+10*h)*a)
    (exit : 3^(4+7*h)*a ≡ exitResidue [MOD exitModulus]) :
    shortcutStep^[61+10*h] (c-1)=shortcutStep^[61+10*h] (27*c-1) := by
  obtain ⟨left,right⟩ := gap_complement_pair cp lift
  rw [show 61+10*h=15+(46+10*h) by omega,
    iterate_add_apply shortcutStep 15 (46+10*h),
    iterate_add_apply shortcutStep 15 (46+10*h)]
  exact exit_tail_merge left right exit

/-- The lift forces the complementary crest phase before any odd run. -/
theorem gap_complement_crest_phase {c h a : ℕ} (lift : 1163*c+814709=2^(46+10*h)*a) : c%8=1 := by
  have binary : 8 ∣ (2:ℕ)^(46+10*h) := pow_dvd_pow 2 (show 3≤ 46+10*h by omega)
  have zero : (1163*c+814709)%8=0 := Nat.mod_eq_zero_of_dvd
    (lift ▸ dvd_mul_of_dvd_left binary a)
  rw [Nat.add_mod,Nat.mul_mod,show (1163:ℕ)%8=3 by decide,
    show (814709:ℕ)%8=5 by decide] at zero
  omega

/-- The single binary address yields the integral lift, full exit residue,
and the normalized crest residue needed for fixed-cofactor exponent lifting. -/
theorem gap_complement_lift_of_dyadic {c h : ℕ}
    (address : 3^(4+7*h)*(1163*c+814709) ≡ 2^(46+10*h)*exitResidue [MOD 2^(61+10*h)]) :
    ∃ a, 1163*c+814709=2^(46+10*h)*a ∧
      3^(4+7*h)*a ≡ exitResidue [MOD exitModulus] ∧ c%8=1 := by
  let n := 46+10*h
  let G := 3^(4+7*h)
  have modulus : (2:ℕ)^(61+10*h)=2^n*32768 := by
    dsimp [n]
    rw [show 61+10*h=(46+10*h)+15 by omega,pow_add]
    rfl
  change G*(1163*c+814709) ≡ 2^n*exitResidue [MOD 2^(61+10*h)] at address
  rw [modulus] at address
  have div : 2^n ∣ G*(1163*c+814709) :=
    (address.dvd_iff (dvd_mul_right (2^n) 32768)).mpr (dvd_mul_right _ _)
  have odd : G.Coprime 2 := (by decide : Nat.Coprime 3 2).pow_left _
  obtain ⟨a,eq⟩ := (odd.pow_right n).symm.dvd_of_dvd_mul_left div
  have dyadic : G*a ≡ exitResidue [MOD 32768] := by
    rw [eq,show G*(2^n*a)=2^n*(G*a) by ring] at address
    exact Nat.ModEq.mul_left_cancel' (by positivity) address
  exact ⟨a,eq,gap_complement_exit_congruence (h:=h) eq dyadic,gap_complement_crest_phase (h:=h) eq⟩

end CollatzConjecture.UniversalDistinctTowerMerger

namespace CollatzConjecture.DistinctTowerPhaseSeparation

open Function
open private F finite_separation residue
  from Collatz.Community.Ledger.DistinctTowerCycleProgressions

private def gapComplementLeft : List ℤ := [-815872, -407936, -203968, -101984, -50992, -25496, -12748, -6374, -3187, -4199, -5717, -7994, -3997, -5414, -2707, -3479, -4637]
private def gapComplementRight : List ℤ := [-21998306, -10999153, -16498148, -8249074, -4124537, -6186224, -3093112, -1546556, -773278, -386639, -579377, -868484, -434242, -217121, -325100, -162550, -81275, -121331, -181415, -271541, -406730, -203365, -304466, -152233, -227768, -113884, -56942, -28471, -42125, -62606, -31303, -46373, -68978, -34489, -51152, -25576, -12788, -6394, -3197, -4214, -2107, -2579, -3287, -4349, -5942, -2971, -3875, -5231, -7265, -10316, -5158]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem gap_complement_separated (i j : ℕ) :
    (F^[i] (-815872))%512 ≠ (F^[j] (-21998306))%512 :=
  finite_separation (l:=gapComplementLeft) (r:=gapComplementRight)
    (by decide) (by decide) (by decide) (by decide) (by decide) i j

theorem gap_complement_no_early {x y a b h i j : ℕ}
    (lo : 1163*x+815872=2^(46+10*h)*a)
    (hi : 1163*y+21998306=2^(46+10*h)*b)
    (li : i≤ 37+10*h) (rj : j≤ 37+10*h) : shortcutStep^[i] x ≠ shortcutStep^[j] y := by
  have l : 1163*(x:ℤ)+815872=2^(46+10*h)*(a:ℤ) := by exact_mod_cast lo
  have r : 1163*(y:ℤ)+21998306=2^(46+10*h)*(b:ℤ) := by exact_mod_cast hi
  rw [show 46+10*h=37+10*h+9 by omega] at l r
  have lx := @residue x (37+10*h) i a (-815872) li (by omega)
  have ry := @residue y (37+10*h) j b (-21998306) rj (by omega)
  intro meeting
  rw [meeting] at lx
  exact gap_complement_separated i j (lx.symm.trans ry)

end CollatzConjecture.DistinctTowerPhaseSeparation

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function

/-- Every pair of visits to the two physical arms in the prescribed interval
has a different signed dyadic residue, even at unequal clocks. -/
theorem gap_complement_no_early_meeting {c h a : ℕ} (cp : 0< c)
    (lift : 1163*c+814709=2^(46+10*h)*a) {i j : ℕ} (li : i≤ 37+10*h) (rj : j≤ 37+10*h) :
    shortcutStep^[i] (c-1) ≠ shortcutStep^[j] (27*c-1) := by
  have lo : 1163*(c-1)+815872=2^(46+10*h)*a := by omega
  have hi : 1163*(27*c-1)+21998306=2^(46+10*h)*(27*a) := by
    rw [show (2:ℕ)^(46+10*h)*(27*a)=27*(2^(46+10*h)*a) by ring,←lift]
    omega
  exact DistinctTowerPhaseSeparation.gap_complement_no_early lo hi li rj

#print axioms gap_complement_exit_congruence
#print axioms gap_complement_lift_of_dyadic
#print axioms gap_complement_merge
#print axioms gap_complement_no_early_meeting
end CollatzConjecture.UniversalDistinctTowerMerger

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function
open PhysicalBinaryRank (threeDen threeCap threeCovered)
open TriplingNineStackedThree (Bottom)
open private fixed_lift_progression from Collatz.Community.Ledger.DistinctTowerCycleProgressions

/-- The complementary signed anchor pays a full progression of grades
with the cofactor fixed in the other nonfree mod-eight phase. -/
theorem fixed_complement_gap_three_grades {e w : ℕ} (phase : (3^e*w)%8=1) (h : ℕ) :
    ∃ k₀< 2^(58+10*h), ∀ j : ℕ,
      let s := 2*(k₀+2^(58+10*h)*j)+e
      (3^s*w)%8=1 ∧
        (∀ i ≤ 37+10*h, ∀ j ≤ 37+10*h,
          shortcutStep^[i] (3^(s+2)*w-1) ≠ shortcutStep^[j] (3^(s+5)*w-1)) ∧
        shortcutStep^[61+10*h] (3^(s+2)*w-1)=shortcutStep^[61+10*h] (3^(s+5)*w-1) := by
  let K := 1163*(3^(e+2)*w)
  have wp : 0< w := by by_contra! hn; simp [show w=0 by omega] at phase
  have odd : w%2=1 := by
    have lhs : (3^e*w)%2=1 := by omega
    have three : (3:ℕ)^e ≡ 1 [MOD 2] := by
      simpa only [one_pow] using (show 3 ≡ 1 [MOD 2] by decide).pow e
    rw [Nat.mul_mod,show (3:ℕ)^e%2=1 from three,one_mul,Nat.mod_mod] at lhs
    exact lhs
  have copW : w.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)
  have cop : K.Coprime 2 :=
    (by decide : Nat.Coprime 1163 2).mul_left (((by decide : Nat.Coprime 3 2).pow_left (e+2)).mul_left copW)
  have coef : (K+814709)%8=0 := by
    have shape : K=10467*(3^e*w) := by dsimp [K];rw [pow_add];ring
    rw [shape,Nat.add_mod,Nat.mul_mod,phase]
  obtain ⟨k₀,lo,all⟩ := fixed_lift_progression (N:=46+10*h) cop
    ((by decide : Nat.Coprime 3 2).pow_left (4+7*h)) coef (by omega)
  have shape : 46+10*h+12=58+10*h := by omega
  rw [shape] at lo all
  refine ⟨k₀,lo,?_⟩
  intro j
  let k := k₀+2^(58+10*h)*j
  let s := 2*k+e
  let c := 3^(s+2)*w
  obtain ⟨a,raw,dyadic⟩ := all j
  change K*9^k+814709=2^(46+10*h)*a at raw
  have eqn : K*9^k=1163*c := by
    dsimp [K,c,s]
    rw [show 2*k+e+2=2*k+(e+2) by omega,pow_add 3 (2*k) (e+2),pow_mul 3 2 k]
    ring
  rw [eqn] at raw
  have cp : 0< c := by dsimp [c];positivity
  have exit := gap_complement_exit_congruence (h:=h) raw dyadic
  have upper : 27*c=3^(s+5)*w := by
    dsimp [c];rw [show s+5=(s+2)+3 by omega,pow_add];ring
  have meet := gap_complement_merge cp raw exit
  rw [upper] at meet
  have crest := gap_complement_crest_phase (h:=h) raw
  have original : (3^s*w)%8=1 := by
    rw [show c=9*(3^s*w) by dsimp [c];rw [pow_add];ring] at crest
    omega
  refine ⟨original,?_,meet⟩
  intro i il j' jl
  rw [←upper]
  exact gap_complement_no_early_meeting cp raw il jl

/-- A prescribed odd ternary unit has arbitrarily high actual gap-three
grades on each native Three row. Both nonfree mod-eight phases admit a
delay prescribed independently of the lower grade cutoff. -/
theorem fixed_odd_unit_native_gap_three {w : ℕ} (odd : Odd w) (unit : w%3≠0)
    (h H : ℕ) :
    ∃ s>H, 2≤ s ∧ Odd w ∧ w%3≠0 ∧ ∃ clock,
      (clock=48+10*h ∨ clock=61+10*h) ∧ (3^s*w)%4=1 ∧
      (∀ i ≤ 24+10*h, ∀ j ≤ 24+10*h,
        shortcutStep^[i] (3^s*w-1) ≠ shortcutStep^[j] (3^(s+3)*w-1)) ∧
      shortcutStep^[clock] (3^s*w-1)=shortcutStep^[clock] (3^(s+3)*w-1) ∧
      ∃ b224 b303 b314, b224%288=244 ∧ b303%144=91 ∧ b314%288=82 ∧
        b224< 4*(2^s*w)+288 ∧ b303< (2^s*w+1)/2+144 ∧ b314< 2*(2^s*w)+288 ∧
        ∀ B ∈ [b224,b303,b314], Bottom B ∧
          threeDen B*(2^s*w)≤ threeCap B ∧ ¬threeCovered B (2^s*w) := by
  have parity := Nat.odd_iff.mp odd
  have wp : 0< w := by omega
  have witness : ∃ r>H, ∃ clock,
      (clock=48+10*h ∨ clock=61+10*h) ∧ (3^r*w)%4=1 ∧
      (∀ i ≤ 24+10*h, ∀ j ≤ 24+10*h,
        shortcutStep^[i] (3^(r+2)*w-1) ≠ shortcutStep^[j] (3^(r+5)*w-1)) ∧
      shortcutStep^[clock] (3^(r+2)*w-1)=shortcutStep^[clock] (3^(r+5)*w-1) := by
    by_cases old : w%8=5 ∨ w%8=7
    · obtain ⟨e,phase⟩ : ∃ e : ℕ, (3^e*w)%8=5 := by
        rcases old with five|seven
        · exact ⟨0,by simpa using five⟩
        · refine ⟨1,?_⟩
          rw [pow_one,Nat.mul_mod,seven]
      obtain ⟨k,_,all⟩ := fixed_gap_three_grades phase h
      let r := 2*(k+2^(45+10*h)*(H+1))+e
      have le : H+1≤ 2^(45+10*h)*(H+1) := Nat.le_mul_of_pos_left _ (by positivity)
      have big : H< r := by dsimp [r];omega
      obtain ⟨eight,early,meet⟩ := all (H+1)
      change (3^r*w)%8=5 at eight
      exact ⟨r,big,48+10*h,Or.inl rfl,by omega,early,meet⟩
    · have comp : w%8=1 ∨ w%8=3 := by omega
      obtain ⟨e,phase⟩ : ∃ e : ℕ, (3^e*w)%8=1 := by
        rcases comp with one|three
        · exact ⟨0,by simpa using one⟩
        · refine ⟨1,?_⟩
          rw [pow_one,Nat.mul_mod,three]
      obtain ⟨k,_,all⟩ := fixed_complement_gap_three_grades phase h
      let r := 2*(k+2^(58+10*h)*(H+1))+e
      have le : H+1≤ 2^(58+10*h)*(H+1) := Nat.le_mul_of_pos_left _ (by positivity)
      have big : H< r := by dsimp [r];omega
      obtain ⟨eight,early,meet⟩ := all (H+1)
      change (3^r*w)%8=1 at eight
      refine ⟨r,big,61+10*h,Or.inr rfl,by omega,?_,meet⟩
      intro i il j jl
      exact early i (by omega) j (by omega)
  obtain ⟨r,big,clock,timing,phase,early,meet⟩ := witness
  have shifted : (3^(r+2)*w)%4=1 := by
    rw [show 3^(r+2)*w=9*(3^r*w) by rw [pow_add];ring,Nat.mul_mod,phase]
  exact ⟨r+2,by omega,by omega,odd,unit,clock,timing,shifted,early,meet,
    three_wallets_for_index (by positivity)⟩

#print axioms fixed_complement_gap_three_grades
#print axioms fixed_odd_unit_native_gap_three

end CollatzConjecture.UniversalDistinctTowerMerger


namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function
open PhysicalBinaryRank (EarlierSparse threeDen threeCap threeCovered)
open TriplingNineStackedThree (Bottom)
open TriplingMersenneSupport (S)
open private profile_of_double from Collatz.Community.Ledger.PhysicalBinaryRank

/-- Prescribe the cofactor before all the budgets and prescribe the delay
before the grade. One ordinary merger then pays the same unmarked gap-three
comparison at a genuine sparse parent and at actual parents on all three
native rows. The sparse parent is certified in S. -/
theorem fixed_odd_unit_gap_three_all_original_wallets {w : ℕ} (odd : Odd w) (unit : w%3 ≠ 0)
    (h H : ℕ) :
    ∃ s > H, 2≤ s ∧ Odd w ∧ w%3≠0 ∧ ∃ clock, (clock=48+10*h ∨ clock=61+10*h) ∧ (3^s*w)%4=1 ∧
      (∀ i ≤ 24+10*h, ∀ j ≤ 24+10*h,
        shortcutStep^[i] (3^s*w-1) ≠ shortcutStep^[j] (3^(s+3)*w-1)) ∧
      shortcutStep^[clock] (3^s*w-1)=shortcutStep^[clock] (3^(s+3)*w-1) ∧
      (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → SameCofactorTowerGap.Gap P s 3 w) ∧
      (∃ B, S B ∧ B/4 < 2^s*w ∧ 2*(2^s*w) ≤ B ∧
        ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w))) ∧
      ∃ b224 b303 b314, b224%288=244 ∧ b303%144=91 ∧ b314%288=82 ∧
        b224 < 4*(2^s*w)+288 ∧ b303 < (2^s*w+1)/2+144 ∧ b314 < 2*(2^s*w)+288 ∧
        ∀ B ∈ [b224,b303,b314], Bottom B ∧ threeDen B*(2^s*w) ≤ threeCap B ∧
          ¬threeCovered B (2^s*w) := by
  obtain ⟨s,hs,two,ow,uw,clock,timing,phase,early,meet,native⟩ :=
    fixed_odd_unit_native_gap_three odd unit h (max H 250)
  have grade : 250 ≤ s := by omega
  have wp : 0 < w := by omega
  have exp : (2:ℕ)^250 ≤ 2^s := Nat.pow_le_pow_right (by decide) grade
  have big : (2:ℕ)^250 ≤ 2^s*w := exp.trans (Nat.le_mul_of_pos_right _ wp)
  have fixed : 160*8^80 ≤ (2:ℕ)^250 := by decide
  obtain ⟨B,live,fee,upper⟩ :=
    SparseBudgetParents.exists_sparse_parent (u:=2^s*w) (by omega)
  have unpaid : ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w)) := by
    rintro (cost|gate)
    · omega
    · have prof := profile_of_double gate.1
      obtain ⟨v,hv⟩ := (show 2 ∣ 2^s from pow_dvd_pow 2 (by omega : 1 ≤ s))
      rw [hv,mul_assoc] at prof
      omega
  refine ⟨s,by omega,two,ow,uw,clock,timing,phase,early,meet,?_,⟨B,live,by omega,fee,unpaid⟩,native⟩
  intro P inv
  have lower := OneFamilyChainEndToEnd.label_iterate inv clock (3^s*w-1)
  rw [meet] at lower
  exact lower.trans (OneFamilyChainEndToEnd.label_iterate inv clock (3^(s+3)*w-1)).symm

#print axioms fixed_odd_unit_gap_three_all_original_wallets
end CollatzConjecture.UniversalDistinctTowerMerger
