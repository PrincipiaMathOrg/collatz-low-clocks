import Collatz.Community.Ledger.RestrictedTroughObstruction
import Collatz.Community.Ledger.TwoRise570Discharge
import Collatz.Community.Ledger.Native134High
import Collatz.Community.Ledger.Native113Profile80
import Collatz.Community.Ledger.Native113MarkedBounded
import Collatz.Community.Ledger.Native113Convolutions00
import Collatz.Community.Ledger.Native113Convolutions01
import Collatz.Community.Ledger.Native113Convolutions02
import Collatz.Community.Ledger.Native113Scalar
import Collatz.Community.Ledger.Native113ProfilesA
import Collatz.Community.Ledger.Native113ProfilesB
import Collatz.Community.Ledger.Cap169ProfileCore
import Collatz.Community.Ledger.Native113PhysicalPair
import Collatz.Community.Ledger.ActualTrueTroughBridge
import Collatz.Community.Ledger.HeavyExponentDefect

/-! Native113 integration bundle, GPT-6.1-Sol.
Original C4/row/physical/profile/marked/lattice authors retain all credit.
Only imports and outer section/module boundaries are reorganized; each
original declaration/proof body is retained unchanged and separately hashed.
This changes no mathematical hypothesis, definition, finite data or checker.
Final canonical server checks, not this source generation, establish validity.
-/

set_option Elab.async false

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native113Inputs
section

/-! Smaller113 native integration of C4's public115 argument.
Original row, profile, physical-growth, marked-population, lattice and
cycle authors retain all mathematical/source credit. GPT-6.1-Sol.
Only dependency selection and exact data regeneration are new here.
Frozen smaller certificate SHA256: 245e5bc1dd3cd77abd9fdc178f3074a00b0112d6ec5ff20ddbf5bb30cf17e023.
No native or mathematical count claim until the final source passes.
-/
namespace CollatzConjecture.Native113Inputs
open Finset HeavyCyclic ActualTrueTrough
set_option autoImplicit false
def grid : List (ℕ × ℕ × ℕ) := [(2,76,84),(2,85,91),(2,220,226),(2,354,362),(2,570,577),(3,134,144)]
theorem rows (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a ∈ w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (s : Fin (heavy w).card) :
    ∀ R∈grid,∀ j : ℕ,height w s j ≤ (R.2.1:ℝ) →
      (∑ i ∈ range R.1,rise w s (j+i)) ≤ R.2.2 := by
  intro R hR j hh
  simp only [grid,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Paper206DischargedRows.proved_rows w ha hd hi (2,76,84) (by decide) s j hh
  · exact Paper206DischargedRows.proved_rows w ha hd hi (2,85,91) (by decide) s j hh
  · exact Paper206DischargedRows.proved_rows w ha hd hi (2,220,226) (by decide) s j hh
  · exact Paper206DischargedRows.proved_rows w ha hd hi (2,354,362) (by decide) s j hh
  · simpa [sum_range_succ] using Paper206Rise570.actual_row w ha hd hi s j hh
  · exact Native134Actual.actual w ha hd hi s j hh
#print axioms rows
end CollatzConjecture.Native113Inputs

end
-- END Collatz.Community.Ledger.Native113Inputs

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native113Data80
section

namespace CollatzConjecture.Native113Data80
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem convolutionChecked :
    Native113MarkedBounded.convolutionValid 112 bounds D C=true := by
  have hparts : List.range 120 = List.range' 0 10 ++ List.range' 10 10 ++ List.range' 20 10 ++ List.range' 30 10 ++ List.range' 40 10 ++ List.range' 50 10 ++ List.range' 60 10 ++ List.range' 70 10 ++ List.range' 80 10 ++ List.range' 90 10 ++ List.range' 100 10 ++ List.range' 110 10 := by decide +kernel
  have hfull : (List.range 120).all (Cap169Marked.convolutionRow bounds D C)=true := by
    rw [hparts]
    simp only [List.all_append,convolutionPart00,convolutionPart01,convolutionPart02,convolutionPart03,convolutionPart04,convolutionPart05,convolutionPart06,convolutionPart07,convolutionPart08,convolutionPart09,convolutionPart10,convolutionPart11,Bool.and_self]
  unfold Native113MarkedBounded.convolutionValid
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  rw [List.all_eq_true] at hfull ⊢
  intro n hn
  exact hfull n (List.mem_range.mpr (by have := List.mem_range.mp hn;omega))
#print axioms convolutionChecked
end CollatzConjecture.Native113Data80

end
-- END Collatz.Community.Ledger.Native113Data80

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native113Budget
section

/-! Smaller113 native integration of C4's public115 argument.
Original row, profile, physical-growth, marked-population, lattice and
cycle authors retain all mathematical/source credit. GPT-6.1-Sol.
Only dependency selection and exact data regeneration are new here.
Frozen smaller certificate SHA256: 245e5bc1dd3cd77abd9fdc178f3074a00b0112d6ec5ff20ddbf5bb30cf17e023.
No native or mathematical count claim until the final source passes.
-/
namespace CollatzConjecture.Native113Budget
open Finset Cap169Profile Cap169Lattice
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem total345 : (∑ j ∈ range 112,value Native113Data345.bounds j) ≤ 2514683946566970442525*scale := by decide +kernel
#print axioms total345
theorem total81 : (∑ j ∈ range 112,value Native113Data81.bounds j) ≤ 177567311181232433980*scale := by decide +kernel
#print axioms total81
theorem total75 : (∑ j ∈ range 112,value Native113Data75.bounds j) ≤ 175550886821170773288*scale := by decide +kernel
#print axioms total75
theorem total72 : (∑ j ∈ range 112,value Native113Data72.bounds j) ≤ 174951636659672278510*scale := by decide +kernel
#print axioms total72
theorem total73 : (∑ j ∈ range 112,value Native113Data73.bounds j) ≤ 175151386713505110103*scale := by decide +kernel
#print axioms total73
theorem total74 : (∑ j ∈ range 112,value Native113Data74.bounds j) ≤ 175351136767337941696*scale := by decide +kernel
#print axioms total74
theorem total80 : (∑ j ∈ range 112,value Native113Data80.bounds j) ≤ 177367561127399602387*scale := by decide +kernel
#print axioms total80
theorem marked104 : 112*80*scale+value Native113Data80.C 104 ≤ 12543080336175560534*scale := by decide +kernel
#print axioms marked104
theorem marked88 : 112*80*scale+value Native113Data80.C 88 ≤ 29427848483574342*scale := by decide +kernel
#print axioms marked88
theorem marked96 : 112*80*scale+value Native113Data80.C 96 ≤ 607549066043781453*scale := by decide +kernel
#print axioms marked96
theorem marked80 : 112*80*scale+value Native113Data80.C 80 ≤ 1425396424345128*scale := by decide +kernel
#print axioms marked80
theorem marked48 : 112*80*scale+value Native113Data80.C 48 ≤ 7845892438*scale := by decide +kernel
#print axioms marked48
theorem small345 : 2514683946566970442525 < threshold .p43 := by decide +kernel
#print axioms small345
theorem clock345 : (112:ℚ) < gap .p43*((2:ℚ)^81-1) := by decide +kernel
#print axioms clock345
theorem small81 : 177567311181232433980 < threshold .p41 := by decide +kernel
#print axioms small81
theorem clock81 : (112:ℚ) < gap .p41*((2:ℚ)^75-1) := by decide +kernel
#print axioms clock81
theorem cell71_small : 174951636659672278510 < threshold .p41 := by decide +kernel
#print axioms cell71_small
theorem cell71_count0 : (112:ℚ)/(2:ℚ)^71-(104+1)*(1/(2:ℚ)^71-1/(2:ℚ)^80) < gap .p41 := by decide +kernel
#print axioms cell71_count0
theorem cell71_marked_small0 : 12543080336175560534 < threshold .p39 := by decide +kernel
#print axioms cell71_marked_small0
theorem cell71_count1 : (112:ℚ)/(2:ℚ)^71-(88+1)*(1/(2:ℚ)^71-1/(2:ℚ)^80) < gap .p39 := by decide +kernel
#print axioms cell71_count1
theorem cell71_marked_small1 : 29427848483574342 < threshold .p35 := by decide +kernel
#print axioms cell71_marked_small1
theorem floor71 : (112:ℚ) < gap .p35*(2:ℚ)^71 := by decide +kernel
#print axioms floor71
theorem cell72_small : 175151386713505110103 < threshold .p41 := by decide +kernel
#print axioms cell72_small
theorem cell72_count0 : (112:ℚ)/(2:ℚ)^72-(96+1)*(1/(2:ℚ)^72-1/(2:ℚ)^80) < gap .p41 := by decide +kernel
#print axioms cell72_count0
theorem cell72_marked_small0 : 607549066043781453 < threshold .p35 := by decide +kernel
#print axioms cell72_marked_small0
theorem floor72 : (112:ℚ) < gap .p35*(2:ℚ)^72 := by decide +kernel
#print axioms floor72
theorem cell73_small : 175351136767337941696 < threshold .p41 := by decide +kernel
#print axioms cell73_small
theorem cell73_count0 : (112:ℚ)/(2:ℚ)^73-(80+1)*(1/(2:ℚ)^73-1/(2:ℚ)^80) < gap .p41 := by decide +kernel
#print axioms cell73_count0
theorem cell73_marked_small0 : 1425396424345128 < threshold .p35 := by decide +kernel
#print axioms cell73_marked_small0
theorem floor73 : (112:ℚ) < gap .p35*(2:ℚ)^73 := by decide +kernel
#print axioms floor73
theorem cell74_small : 175550886821170773288 < threshold .p41 := by decide +kernel
#print axioms cell74_small
theorem cell74_count0 : (112:ℚ)/(2:ℚ)^74-(48+1)*(1/(2:ℚ)^74-1/(2:ℚ)^80) < gap .p41 := by decide +kernel
#print axioms cell74_count0
theorem cell74_marked_small0 : 7845892438 < threshold .p35 := by decide +kernel
#print axioms cell74_marked_small0
theorem floor74 : (112:ℚ) < gap .p35*(2:ℚ)^74 := by decide +kernel
#print axioms floor74
end CollatzConjecture.Native113Budget

end
-- END Collatz.Community.Ledger.Native113Budget

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Cap169ProfileActual
section

/-!
Actual-cycle meaning of the candidate170 profile certificates. The
transport rule is supplied internally by the completed cap169 theorem.
Only actual natural-window bounds and finite convergence below2^71
remain as nonstructural inputs. Original dynamics, exact-clock, scalar,
fixed-bracket and table authors retain all credits. GPT-6.1-Sol.
-/
namespace CollatzConjecture.Cap169ProfileActual
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open CompleteRunNormalization Cap169Profile
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section

def NaturalRows (w : List ℕ) [NeZero (heavy w).card]
    (s : Fin (heavy w).card) (grid : List Row) : Prop :=
  ∀ R ∈ grid,∀ j,height w s j ≤ (R.2.1:ℝ) →
    (∑ k ∈ range R.1,rise w s (j+k)) ≤ R.2.2

theorem delta_le_slope : delta ≤ (Cap169Profile.slope:ℝ)/scale := by
  exact delta_bounds.2.trans (by norm_num [deltaHi,Cap169Profile.slope,scale])

theorem theta_le_slope : theta ≤ (Cap169Profile.slope:ℝ)/scale := by
  simpa only [theta,Real.logb,delta] using delta_le_slope

theorem gain_exact (d : ℕ) :
    (gainDen d:ℝ)*((13/10:ℝ)*(73/50:ℝ)^d)=(gainNum d:ℝ) := by
  simp only [gainDen,gainNum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow]
  field_simp

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a ∈ w,0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

/-- All scalar rules are consequences of actual dynamics, the listed
natural rows, and the new unconditional cap169 transport. -/
theorem rules
    (verified : ∀ n : ℕ,0 < n → n < 2^71 → ReachesOne n)
    (hne : cycleRoot w ≠ 1) (hc : (heavy w).card ≤ 169)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k)
    (grid : List Row) (hr : NaturalRows w s grid) :
    Rules (fun j => (scale:ℝ)*height w s j) grid := by
  refine ⟨?_,?_,?_⟩
  · intro j
    have hp : 0 ≤ height w s j := (actualClock_pos w hd _).le
    have hh := (height_step w ha hd hi s j).trans
      (mul_le_mul_of_nonneg_right delta_le_slope hp)
    have h1 : (scale:ℝ)*height w s (j+1) ≤ (Cap169Profile.slope:ℝ)*height w s j := by
      calc
        _ ≤ (scale:ℝ)*((Cap169Profile.slope:ℝ)/scale*height w s j) :=
          mul_le_mul_of_nonneg_left hh scale_pos.le
        _ = _ := by field_simp [ne_of_gt scale_pos]
    convert mul_le_mul_of_nonneg_left h1 scale_pos.le using 1; ring
  · intro r N B hmem j hstart
    have hH : height w s j ≤ (N:ℝ) := by
      have hh : (scale:ℝ)*height w s j ≤ (scale:ℝ)*(N:ℝ) := by
        simpa only [Nat.cast_mul,mul_comm] using hstart
      exact (mul_le_mul_iff_right₀ scale_pos).mp hh
    have hsum := hr (r,N,B) hmem j hH
    have hw := TwoRiseWindowInputs.exact_window_of_unwrapped_sum w ha hd hi
      verified hne s j r B hsum
    have htheta : (scale:ℝ)*theta ≤ (Cap169Profile.slope:ℝ) :=
      by simpa only [mul_comm] using (le_div_iff₀ scale_pos).mp theta_le_slope
    have hslope : scale ≤ Cap169Profile.slope := by norm_num [scale,Cap169Profile.slope]
    have hcoeff : (scale:ℝ)*(theta-1) ≤ ((Cap169Profile.slope-scale:ℕ):ℝ) := by
      rw [Nat.cast_sub hslope]
      linarith
    have hB := mul_le_mul_of_nonneg_right hcoeff (show (0:ℝ) ≤ B by positivity)
    have he : ExactHeightWindow.consumerError r=err r := rfl
    have hmul := mul_le_mul_of_nonneg_left hw scale_pos.le
    rw [he] at hmul
    norm_num [scale,Cap169Profile.slope,Nat.cast_add,Nat.cast_mul] at hmul hB ⊢
    nlinarith
  · intro i d
    have hg := ActualCap169Envelope.transport w ha hd hi hne hc s hs i d
    have hf : (scale:ℝ)*ActualCap169Envelope.restartFloor ≤ (restart:ℝ) := by
      norm_num [scale,restart,ActualCap169Envelope.restartFloor]
    have hmax : (scale:ℝ)*max (height w s i) ActualCap169Envelope.restartFloor ≤
        max ((scale:ℝ)*height w s i) (restart:ℝ) := by
      rw [mul_max_of_nonneg _ _ scale_pos.le]
      exact max_le_max le_rfl hf
    calc
      _ ≤ (gainDen d:ℝ)*((scale:ℝ)*
          ((13/10:ℝ)*(73/50:ℝ)^d*max (height w s i) ActualCap169Envelope.restartFloor)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg scale_pos.le)
          (gainDen_pos d).le
      _ = ((gainDen d:ℝ)*((13/10:ℝ)*(73/50:ℝ)^d))*
          ((scale:ℝ)*max (height w s i) ActualCap169Envelope.restartFloor) := by ring
      _ = (gainNum d:ℝ)*((scale:ℝ)*max (height w s i) ActualCap169Envelope.restartFloor) := by
        rw [gain_exact]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- A checked numerical profile bounds every actual height, without a
supplied Growth/envelope premise. -/
theorem heights
    (verified : ∀ n : ℕ,0 < n → n < 2^71 → ReachesOne n)
    (hne : cycleRoot w ≠ 1) (hc : (heavy w).card ≤ 169)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k)
    (grid : List Row) (hr : NaturalRows w s grid)
    (root : ℕ) (bounds : Array ℕ) (steps : Array Step)
    (hv : valid grid root bounds steps=true) (hroot : height w s 0 ≤ (root:ℝ)) :
    ∀ n,n ≤ 169 → (scale:ℝ)*height w s n ≤ (value bounds n:ℝ) := by
  apply Cap169Profile.replay grid root bounds steps hv
    (fun j => (scale:ℝ)*height w s j)
    (rules w ha hd hi verified hne hc s hs grid hr)
  simpa only [Nat.cast_mul,mul_comm] using
    mul_le_mul_of_nonneg_left hroot scale_pos.le

/-- A profile may restart at every heavy phase. The least phase fixes the
chronological trough coordinates, and need not be the new starting point. -/
theorem heights_from
    (verified : ∀ n : ℕ,0 < n → n < 2^71 → ReachesOne n)
    (hne : cycleRoot w ≠ 1) (hc : (heavy w).card ≤ 169)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k)
    (grid : List Row) (hr : NaturalRows w s grid)
    (root : ℕ) (bounds : Array ℕ) (steps : Array Step)
    (hv : valid grid root bounds steps=true) (t : ℕ)
    (hroot : height w s t ≤ (root:ℝ)) :
    ∀ n,n ≤ 169 → (scale:ℝ)*height w s (t+n) ≤ (value bounds n:ℝ) := by
  apply Cap169Profile.replay grid root bounds steps hv
    (fun j => (scale:ℝ)*height w s (t+j))
    (rules_shift (fun j => (scale:ℝ)*height w s j) grid
      (rules w ha hd hi verified hne hc s hs grid hr) t)
  simpa only [Nat.add_zero,Nat.cast_mul,mul_comm] using
    mul_le_mul_of_nonneg_left hroot scale_pos.le

/-- Checked sum certificates give bounds on the actual odd period. -/
theorem period
    (verified : ∀ n : ℕ,0 < n → n < 2^71 → ReachesOne n)
    (hne : cycleRoot w ≠ 1) (hc : (heavy w).card ≤ 169)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k)
    (grid : List Row) (hr : NaturalRows w s grid)
    (root : ℕ) (bounds : Array ℕ) (steps : Array Step)
    (hv : valid grid root bounds steps=true) (hroot : height w s 0 ≤ (root:ℝ))
    (K : ℕ) (ht : totalValid bounds K=true) :
    (w.length:ℝ) ≤ K := by
  have h0 : (scale:ℝ)*height w s 0 ≤ (root*scale:ℕ) := by
    simpa only [Nat.cast_mul,mul_comm] using mul_le_mul_of_nonneg_left hroot scale_pos.le
  have hsum := Cap169Profile.sum_le grid root bounds steps hv K ht
    (fun j => (scale:ℝ)*height w s j)
    (rules w ha hd hi verified hne hc s hs grid hr) h0
    (fun j => mul_nonneg scale_pos.le (actualClock_pos w hd _).le) (heavy w).card hc
  have hsum' : (scale:ℝ)*(∑ j ∈ range (heavy w).card,height w s j) ≤ (scale:ℝ)*(K:ℝ) := by
    simpa only [mul_sum,Nat.cast_mul,mul_comm] using hsum
  exact (ActualCap169Envelope.period_le_profile w ha hd hi s (height w s)
    (fun _ _ => le_rfl)).trans ((mul_le_mul_iff_right₀ scale_pos).mp hsum')

#print axioms rules
#print axioms heights
#print axioms heights_from
#print axioms period
end
end CollatzConjecture.Cap169ProfileActual

end
-- END Collatz.Community.Ledger.Cap169ProfileActual

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.KnownRowsActualBudget
section

/-!
The existing actual profile and marked-population arguments with an explicit
heavy-count cap M≤169. Original transport, profile, exact-clock, population
and cycle arithmetic authors retain credit. No new numerical row or Growth
premise is introduced. Finite profile checks remain generic inputs here;
the final consumer supplies closed kernel proofs of every such input.
-/
namespace CollatzConjecture.KnownRowsActualBudget
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open Cap169Profile Cap169ProfileActual Cap169Marked
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section
variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a ∈ w,0<a) (hd : 0<cycleDenominator w)
variable (hi : (cycleRoot w).den=1)
include ha hd hi

theorem period (M : ℕ) (hM : M≤169)
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (hne : cycleRoot w≠1) (hc : (heavy w).card≤M)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s≤endpoint w k)
    (grid : List Row) (hr : NaturalRows w s grid)
    (root : ℕ) (bounds : Array ℕ) (steps : Array Step)
    (hv : valid grid root bounds steps=true) (hroot : height w s 0≤(root:ℝ))
    (K : ℕ) (ht : (∑ j ∈ range M,value bounds j)≤K*scale) :
    (w.length:ℝ)≤K := by
  have hc169 : (heavy w).card≤169 := hc.trans hM
  have h0 : (scale:ℝ)*height w s 0≤(root*scale:ℕ) := by
    simpa only [Nat.cast_mul,mul_comm] using mul_le_mul_of_nonneg_left hroot scale_pos.le
  have hsum := KnownRowsProfileCore.sum_le_cap grid root bounds steps hv
    (fun j => (scale:ℝ)*height w s j)
    (rules w ha hd hi verified hne hc169 s hs grid hr) h0
    (fun j => mul_nonneg scale_pos.le (actualClock_pos w hd _).le)
    M hM K ht (heavy w).card hc
  have hsum' : (scale:ℝ)*(∑ j ∈ range (heavy w).card,height w s j)≤
      (scale:ℝ)*(K:ℝ) := by
    simpa only [mul_sum,Nat.cast_mul,mul_comm] using hsum
  exact (ActualCap169Envelope.period_le_profile w ha hd hi s (height w s)
    (fun _ _ => le_rfl)).trans ((mul_le_mul_iff_right₀ scale_pos).mp hsum')

theorem marked_period (M : ℕ) (hM : M≤169)
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (hne : cycleRoot w≠1) (hc : (heavy w).card≤M)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s≤endpoint w k)
    (grid : List Row) (hr : NaturalRows w s grid)
    (root : ℕ) (bounds : Array ℕ) (steps : Array Step)
    (hv : valid grid root bounds steps=true) (hroot : height w s 0≤(root:ℝ))
    (D C : Array ℕ) (hconv : convolutionValid bounds D C=true)
    (u : ℕ) (hu : highCount (height w s) (root:ℝ) (heavy w).card≤u)
    (hu169 : u≤169) (K : ℕ)
    (hK : M*root*scale+value C u≤K*scale) :
    (w.length:ℝ)≤K := by
  have hc169 : (heavy w).card≤169 := hc.trans hM
  let X : ℕ → ℝ := fun j => (scale:ℝ)*height w s j
  let B : ℝ := (scale:ℝ)*(root:ℝ)
  have hprofile : ∀ t,X t≤B → ∀ j,j≤169 → X (t+j)≤(value bounds j:ℝ) := by
    intro t ht
    have hrt : height w s t≤(root:ℝ) := (mul_le_mul_iff_right₀ scale_pos).mp ht
    exact heights_from w ha hd hi verified hne hc169 s hs grid hr root bounds steps hv t hrt
  have hstart : X 0≤B := mul_le_mul_of_nonneg_left hroot scale_pos.le
  have hsum := marked_sum X B (by dsimp [B];positivity) bounds D C hconv hprofile hstart
    (heavy w).card hc169
  have hcount : highCount X B (heavy w).card=
      highCount (height w s) (root:ℝ) (heavy w).card :=
    highCount_scale (height w s) (root:ℝ) scale scale_pos (heavy w).card
  rw [hcount] at hsum
  have hCnat := convolution_mono bounds D C hconv _ u hu hu169
  have hCR : (value C (highCount (height w s) (root:ℝ) (heavy w).card):ℝ)≤
      (value C u:ℝ) := by exact_mod_cast hCnat
  have hB : ((heavy w).card:ℝ)*B≤((M*root*scale:ℕ):ℝ) := by
    have hnat := Nat.mul_le_mul_right (root*scale) hc
    have hreal : ((heavy w).card:ℝ)*((root*scale:ℕ):ℝ)≤
        ((M*(root*scale):ℕ):ℝ) := by exact_mod_cast hnat
    simpa only [B,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using hreal
  have hKR : ((M*root*scale:ℕ):ℝ)+(value C u:ℝ)≤((K*scale:ℕ):ℝ) := by
    exact_mod_cast hK
  have hbound : (∑ j ∈ range (heavy w).card,X j)≤((K*scale:ℕ):ℝ) := by linarith
  have hp := ActualCap169Envelope.period_le_profile w ha hd hi s (height w s)
    (fun _ _ => le_rfl)
  have hp' := mul_le_mul_of_nonneg_left hp scale_pos.le
  have hresult : (scale:ℝ)*(w.length:ℝ)≤(scale:ℝ)*(K:ℝ) := by
    dsimp [X] at hbound
    rw [←mul_sum] at hbound
    exact hp'.trans (by simpa only [Nat.cast_mul,mul_comm] using hbound)
  exact (mul_le_mul_iff_right₀ scale_pos).mp hresult

#check @period
#check @marked_period
#print axioms period
#print axioms marked_period
end
end CollatzConjecture.KnownRowsActualBudget

end
-- END Collatz.Community.Ledger.KnownRowsActualBudget

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native113MarkedActual
section

/-!
The existing actual profile and marked-population arguments with an explicit
heavy-count cap M≤169. Original transport, profile, exact-clock, population
and cycle arithmetic authors retain credit. No new numerical row or Growth
premise is introduced. Finite profile checks remain generic inputs here;
the final consumer supplies closed kernel proofs of every such input.
-/
namespace CollatzConjecture.Native113MarkedActual
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open Cap169Profile Cap169ProfileActual Cap169Marked
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section
variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a ∈ w,0<a) (hd : 0<cycleDenominator w)
variable (hi : (cycleRoot w).den=1)
include ha hd hi

theorem marked_period (M : ℕ) (hM : M≤169)
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (hne : cycleRoot w≠1) (hc : (heavy w).card≤M)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s≤endpoint w k)
    (grid : List Row) (hr : NaturalRows w s grid)
    (root : ℕ) (bounds : Array ℕ) (steps : Array Step)
    (hv : valid grid root bounds steps=true) (hroot : height w s 0≤(root:ℝ))
    (D C : Array ℕ) (hconv : Native113MarkedBounded.convolutionValid M bounds D C=true)
    (u : ℕ) (hu : highCount (height w s) (root:ℝ) (heavy w).card≤u)
    (huM : u≤M) (K : ℕ)
    (hK : M*root*scale+value C u≤K*scale) :
    (w.length:ℝ)≤K := by
  have hc169 : (heavy w).card≤169 := hc.trans hM
  let X : ℕ → ℝ := fun j => (scale:ℝ)*height w s j
  let B : ℝ := (scale:ℝ)*(root:ℝ)
  have hprofile : ∀ t,X t≤B → ∀ j,j≤M → X (t+j)≤(value bounds j:ℝ) := by
    intro t ht
    have hrt : height w s t≤(root:ℝ) := (mul_le_mul_iff_right₀ scale_pos).mp ht
    exact fun j hj => heights_from w ha hd hi verified hne hc169 s hs grid hr root bounds steps hv t hrt j (hj.trans hM)
  have hstart : X 0≤B := mul_le_mul_of_nonneg_left hroot scale_pos.le
  have hsum := Native113MarkedBounded.marked_sum M X B (by dsimp [B];positivity) bounds D C hconv hprofile hstart
    (heavy w).card hc
  have hcount : highCount X B (heavy w).card=
      highCount (height w s) (root:ℝ) (heavy w).card :=
    highCount_scale (height w s) (root:ℝ) scale scale_pos (heavy w).card
  rw [hcount] at hsum
  have hCnat := Native113MarkedBounded.convolution_mono M bounds D C hconv _ u hu huM
  have hCR : (value C (highCount (height w s) (root:ℝ) (heavy w).card):ℝ)≤
      (value C u:ℝ) := by exact_mod_cast hCnat
  have hB : ((heavy w).card:ℝ)*B≤((M*root*scale:ℕ):ℝ) := by
    have hnat := Nat.mul_le_mul_right (root*scale) hc
    have hreal : ((heavy w).card:ℝ)*((root*scale:ℕ):ℝ)≤
        ((M*(root*scale):ℕ):ℝ) := by exact_mod_cast hnat
    simpa only [B,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using hreal
  have hKR : ((M*root*scale:ℕ):ℝ)+(value C u:ℝ)≤((K*scale:ℕ):ℝ) := by
    exact_mod_cast hK
  have hbound : (∑ j ∈ range (heavy w).card,X j)≤((K*scale:ℕ):ℝ) := by linarith
  have hp := ActualCap169Envelope.period_le_profile w ha hd hi s (height w s)
    (fun _ _ => le_rfl)
  have hp' := mul_le_mul_of_nonneg_left hp scale_pos.le
  have hresult : (scale:ℝ)*(w.length:ℝ)≤(scale:ℝ)*(K:ℝ) := by
    dsimp [X] at hbound
    rw [←mul_sum] at hbound
    exact hp'.trans (by simpa only [Nat.cast_mul,mul_comm] using hbound)
  exact (mul_le_mul_iff_right₀ scale_pos).mp hresult

#print axioms marked_period
#check @marked_period
end
end CollatzConjecture.Native113MarkedActual

end
-- END Collatz.Community.Ledger.Native113MarkedActual

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Cap169GapPopulation
section
/- Local replay adaptation: import-only; original source SHA256 01ace9b77d783e9b93aab47ff13f51d171937912a4a72f04d979bf256407624f.
 All mathematical declarations and proof bodies are preserved. No canonical replacement claim. -/

/-!
Actual-cycle logarithmic gaps, least-height bootstrap, and high-population
counting. These are the interfaces used by the five candidate170 floor
cells. Standard cycle/defect/logarithm authors retain their proofs;
fixed-bracket/population authors retain the counting idea. GPT-6.1-Sol.
-/
namespace CollatzConjecture.Cap169GapPopulation
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open Cap169Lattice Cap169Marked
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 25000
noncomputable section

def defect (w : List ℕ) : ℝ := (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3

theorem weighted_sum (X : ℕ → ℝ) (B u v : ℝ) (n : ℕ) :
    (∑ j ∈ range n,if B < X j then v else u)=
      (n:ℝ)*u-(highCount X B n:ℝ)*(u-v) := by
  classical
  induction n with
  | zero => simp [highCount]
  | succ n ih =>
    rw [sum_range_succ,ih]
    simp only [highCount,sum_range_succ,Nat.cast_add,Nat.cast_one]
    split_ifs <;> push_cast <;> ring

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a ∈ w,0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

omit ha hd hi in
theorem word_pos : 0 < w.length := by
  have h := List.countP_le_length (p:=fun a : ℕ => decide (2 ≤ a)) (l:=w)
  have hp := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
  rw [card_heavy] at hp
  omega

omit [NeZero (heavy w).card] in
theorem defect_nonneg : 0 ≤ defect w := by
  rw [defect,defect_eq_sum_cost w ha hd hi]
  exact sum_nonneg (fun i _ => actualCost_nonneg w hd i)

theorem actual_gap (p : Bracket) (hK : w.length < threshold p) : (gap p:ℝ) ≤ defect w :=
  gap_le p w.length w.sum (word_pos w) hK (defect_nonneg w ha hd hi)

theorem initial_clock
    (hne : cycleRoot w ≠ 1) (hc : (heavy w).card ≤ 169)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k) :
    height w s 0 ≤ 345 := by
  have hk := word_pos w
  have hp := defect_nonneg w ha hd hi
  have hsmall : w.length < 2^334 := by
    by_contra! hlarge
    have hh := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hlarge
    have hc' := HeavyExponentDefect.valleyCount_le_heavy w ha
    have hcc := hc
    rw [card_heavy] at hcc
    omega
  have hbr := hsmall.trans_le (show 2^334 ≤ Logs23.qBr' by norm_num [Logs23.qBr'])
  have hlo := Logs23.bridge_value_thm.trans (Logs23.bridge_gap_thm w.length (w.sum:ℤ) hk hbr)
  simp only [Int.cast_natCast] at hlo
  change (1:ℝ)/10^101 ≤ |defect w| at hlo
  rw [abs_of_nonneg hp] at hlo
  have hn : (0:ℝ) < endpoint w s := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hs
  change defect w ≤ (heavy w).card/(endpoint w s:ℝ) at hmass
  have hcount : ((heavy w).card:ℝ) ≤ 169 := by exact_mod_cast hc
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hcount
  have hN : endpoint w s < 2^345 := by
    have hNreal : (endpoint w s:ℝ) < (2:ℝ)^345 := by
      have h1 := mul_le_mul_of_nonneg_right hlo hn.le
      have hscale : (endpoint w s:ℝ) ≤ 169*10^101 := by nlinarith [h1,hmul]
      exact hscale.trans_lt (by norm_num)
    exact_mod_cast hNreal
  simpa only [height,phase,Nat.cast_zero,Nat.cast_ofNat,add_zero] using
    clock_le_nat w s (H:=345) (by omega)

theorem clock_from_gap (p : Bracket) (hK : w.length < threshold p)
    (hc : (heavy w).card ≤ 169)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k)
    (B : ℕ) (hnum : (169:ℚ) < gap p*((2:ℚ)^B-1)) :
    height w s 0 ≤ (B:ℝ) := by
  have hg := actual_gap w ha hd hi p hK
  have hp : (0:ℝ) < (gap p:ℝ) := Rat.cast_pos.mpr (signs p).2.2.1
  have hn : (0:ℝ) < endpoint w s := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hs
  change defect w ≤ (heavy w).card/(endpoint w s:ℝ) at hmass
  have hcount : ((heavy w).card:ℝ) ≤ 169 := by exact_mod_cast hc
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hcount
  have hgap := mul_le_mul_of_nonneg_right hg hn.le
  have hnumR : (169:ℝ) < (gap p:ℝ)*((2:ℝ)^B-1) := by exact_mod_cast hnum
  have hN : endpoint w s < 2^B := by
    have hNR : (endpoint w s:ℝ) < (2:ℝ)^B := by nlinarith
    exact_mod_cast hNR
  simpa only [height,phase,Nat.cast_zero,add_zero] using
    clock_le_nat w s (H:=B) (by omega)

theorem floor_contradiction (p : Bracket) (hK : w.length < threshold p)
    (hc : (heavy w).card ≤ 169)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k)
    (b : ℕ) (hfloor : 2^b ≤ endpoint w s)
    (hnum : (169:ℚ) < gap p*(2:ℚ)^b) : False := by
  have hg := actual_gap w ha hd hi p hK
  have hp : (0:ℝ) < (gap p:ℝ) := Rat.cast_pos.mpr (signs p).2.2.1
  have hn : (0:ℝ) < endpoint w s := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hs
  change defect w ≤ (heavy w).card/(endpoint w s:ℝ) at hmass
  have hcount : ((heavy w).card:ℝ) ≤ 169 := by exact_mod_cast hc
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hcount
  have hgap := mul_le_mul_of_nonneg_right hg hn.le
  have hfloorR : (2:ℝ)^b ≤ (endpoint w s:ℝ) := by exact_mod_cast hfloor
  have hfloor' := mul_le_mul_of_nonneg_left hfloorR hp.le
  have hnumR : (169:ℝ) < (gap p:ℝ)*(2:ℝ)^b := by exact_mod_cast hnum
  linarith

omit ha hd hi in
theorem endpoint_lt_of_clock (s : Fin (heavy w).card) (B : ℕ)
    (h : height w s 0 ≤ (B:ℝ)) : endpoint w s < 2^B := by
  have hh : actualClock w s ≤ (B:ℝ) := by
    simpa only [height,phase,Nat.cast_zero,add_zero] using h
  have he : (2:ℝ)^(actualClock w s)=(endpoint w s:ℝ)+1 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hh
  rw [he,Real.rpow_natCast] at hp
  have hNR : (endpoint w s:ℝ) < (2:ℝ)^B := by linarith
  exact_mod_cast hNR

theorem high_count_le
    (p : Bracket) (hK : w.length < threshold p)
    (hc : (heavy w).card ≤ 169)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k)
    (b B u : ℕ) (hbB : b ≤ B) (hfloor : 2^b ≤ endpoint w s)
    (hnum : (169:ℚ)/(2:ℚ)^b-((u+1:ℕ):ℚ)*(1/(2:ℚ)^b-1/(2:ℚ)^B) < gap p) :
    highCount (height w s) (B:ℝ) (heavy w).card ≤ u := by
  classical
  have hcost (j : ℕ) : actualCost w (phase w s j) ≤
      if (B:ℝ) < height w s j then 1/(2:ℝ)^B else 1/(2:ℝ)^b := by
    by_cases hhigh : (B:ℝ) < height w s j
    · rw [ite_eq_left hhigh]
      have hf : 2^B ≤ endpoint w (phase w s j) := by
        by_contra! hn
        have hh := clock_le_nat w (phase w s j) (H:=B) (by omega)
        exact (not_le_of_gt hhigh) hh
      exact (actual_cost_le_inverse w hd _).trans
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hf))
    · rw [ite_eq_right hhigh]
      have hf : 2^b ≤ endpoint w (phase w s j) := hfloor.trans (hs _)
      exact (actual_cost_le_inverse w hd _).trans
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hf))
  have hsum : defect w ≤ (∑ j ∈ range (heavy w).card,
      if (B:ℝ) < height w s j then 1/(2:ℝ)^B else 1/(2:ℝ)^b) := by
    rw [defect,defect_eq_sum_cost w ha hd hi]
    change (∑ i,actualCost w i) ≤ _
    rw [cyclic_sum_split (actualCost w) s (le_rfl : (heavy w).card ≤ (heavy w).card)]
    simp only [Nat.sub_self,range_zero,sum_empty,add_zero]
    exact sum_le_sum (fun j _ => hcost j)
  rw [weighted_sum] at hsum
  have hdiff : 0 ≤ 1/(2:ℝ)^b-1/(2:ℝ)^B := by
    have hh := one_div_le_one_div_of_le (show (0:ℝ) < 2^b by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hbB)
    linarith
  have hnumR : (169:ℝ)/(2:ℝ)^b-((u+1:ℕ):ℝ)*(1/(2:ℝ)^b-1/(2:ℝ)^B) < (gap p:ℝ) :=
    by
      have hh := (Rat.cast_lt (K:=ℝ)).mpr hnum
      norm_num only [Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,
        Rat.cast_natCast,Rat.cast_ofNat] at hh
      exact hh
  have hg := actual_gap w ha hd hi p hK
  by_contra! hbad
  have hbadR : ((u+1:ℕ):ℝ) ≤ (highCount (height w s) (B:ℝ) (heavy w).card:ℝ) :=
    by exact_mod_cast hbad
  have hq := mul_le_mul_of_nonneg_right hbadR hdiff
  have hmR : ((heavy w).card:ℝ) ≤ 169 := by exact_mod_cast hc
  have hm := mul_le_mul_of_nonneg_right hmR (show (0:ℝ) ≤ 1/(2:ℝ)^b by positivity)
  rw [show (169:ℝ)/(2:ℝ)^b=169*(1/(2:ℝ)^b) by ring] at hnumR
  linarith

#print axioms actual_gap
#print axioms initial_clock
#print axioms clock_from_gap
#print axioms high_count_le
end
end CollatzConjecture.Cap169GapPopulation

end
-- END Collatz.Community.Ledger.Cap169GapPopulation

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.KnownRowsPopulation
section

/-!
The existing fixed-gap population argument with its heavy-count coefficient
made explicit. Original logarithmic-gap, least-height, population and cycle
arithmetic authors retain all proofs and credit. No new numerical row,
Growth estimate or logarithmic lower-bound assumption is introduced.
-/
namespace CollatzConjecture.KnownRowsPopulation
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open Cap169Lattice Cap169Marked Cap169GapPopulation
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section
variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a ∈ w,0<a) (hd : 0<cycleDenominator w)
variable (hi : (cycleRoot w).den=1)
include ha hd hi

theorem clock_from_gap (M : ℕ) (p : Bracket) (hK : w.length < threshold p)
    (hc : (heavy w).card ≤ M)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k)
    (B : ℕ) (hnum : (M:ℚ) < gap p*((2:ℚ)^B-1)) :
    height w s 0 ≤ (B:ℝ) := by
  have hg := actual_gap w ha hd hi p hK
  have hp : (0:ℝ) < (gap p:ℝ) := Rat.cast_pos.mpr (signs p).2.2.1
  have hn : (0:ℝ) < endpoint w s := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hs
  change defect w ≤ (heavy w).card/(endpoint w s:ℝ) at hmass
  have hcount : ((heavy w).card:ℝ) ≤ M := by exact_mod_cast hc
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hcount
  have hgap := mul_le_mul_of_nonneg_right hg hn.le
  have hnumR : (M:ℝ) < (gap p:ℝ)*((2:ℝ)^B-1) := by exact_mod_cast hnum
  have hN : endpoint w s < 2^B := by
    have hNR : (endpoint w s:ℝ) < (2:ℝ)^B := by nlinarith
    exact_mod_cast hNR
  simpa only [height,phase,Nat.cast_zero,add_zero] using
    clock_le_nat w s (H:=B) (by omega)

theorem floor_contradiction (M : ℕ) (p : Bracket) (hK : w.length < threshold p)
    (hc : (heavy w).card ≤ M)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k)
    (b : ℕ) (hfloor : 2^b ≤ endpoint w s)
    (hnum : (M:ℚ) < gap p*(2:ℚ)^b) : False := by
  have hg := actual_gap w ha hd hi p hK
  have hp : (0:ℝ) < (gap p:ℝ) := Rat.cast_pos.mpr (signs p).2.2.1
  have hn : (0:ℝ) < endpoint w s := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hs
  change defect w ≤ (heavy w).card/(endpoint w s:ℝ) at hmass
  have hcount : ((heavy w).card:ℝ) ≤ M := by exact_mod_cast hc
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hcount
  have hgap := mul_le_mul_of_nonneg_right hg hn.le
  have hfloorR : (2:ℝ)^b ≤ (endpoint w s:ℝ) := by exact_mod_cast hfloor
  have hfloor' := mul_le_mul_of_nonneg_left hfloorR hp.le
  have hnumR : (M:ℝ) < (gap p:ℝ)*(2:ℝ)^b := by exact_mod_cast hnum
  linarith

theorem high_count_le (M : ℕ)
    (p : Bracket) (hK : w.length < threshold p)
    (hc : (heavy w).card ≤ M)
    (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s ≤ endpoint w k)
    (b B u : ℕ) (hbB : b ≤ B) (hfloor : 2^b ≤ endpoint w s)
    (hnum : (M:ℚ)/(2:ℚ)^b-((u+1:ℕ):ℚ)*(1/(2:ℚ)^b-1/(2:ℚ)^B) < gap p) :
    highCount (height w s) (B:ℝ) (heavy w).card ≤ u := by
  classical
  have hcost (j : ℕ) : actualCost w (phase w s j) ≤
      if (B:ℝ) < height w s j then 1/(2:ℝ)^B else 1/(2:ℝ)^b := by
    by_cases hhigh : (B:ℝ) < height w s j
    · rw [ite_eq_left hhigh]
      have hf : 2^B ≤ endpoint w (phase w s j) := by
        by_contra! hn
        have hh := clock_le_nat w (phase w s j) (H:=B) (by omega)
        exact (not_le_of_gt hhigh) hh
      exact (actual_cost_le_inverse w hd _).trans
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hf))
    · rw [ite_eq_right hhigh]
      have hf : 2^b ≤ endpoint w (phase w s j) := hfloor.trans (hs _)
      exact (actual_cost_le_inverse w hd _).trans
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hf))
  have hsum : defect w ≤ (∑ j ∈ range (heavy w).card,
      if (B:ℝ) < height w s j then 1/(2:ℝ)^B else 1/(2:ℝ)^b) := by
    rw [defect,defect_eq_sum_cost w ha hd hi]
    change (∑ i,actualCost w i) ≤ _
    rw [cyclic_sum_split (actualCost w) s (le_rfl : (heavy w).card ≤ (heavy w).card)]
    simp only [Nat.sub_self,range_zero,sum_empty,add_zero]
    exact sum_le_sum (fun j _ => hcost j)
  rw [weighted_sum] at hsum
  have hdiff : 0 ≤ 1/(2:ℝ)^b-1/(2:ℝ)^B := by
    have hh := one_div_le_one_div_of_le (show (0:ℝ) < 2^b by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hbB)
    linarith
  have hnumR : (M:ℝ)/(2:ℝ)^b-((u+1:ℕ):ℝ)*(1/(2:ℝ)^b-1/(2:ℝ)^B) < (gap p:ℝ) :=
    by
      have hh := (Rat.cast_lt (K:=ℝ)).mpr hnum
      norm_num only [Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,
        Rat.cast_natCast,Rat.cast_ofNat] at hh
      exact hh
  have hg := actual_gap w ha hd hi p hK
  by_contra! hbad
  have hbadR : ((u+1:ℕ):ℝ) ≤ (highCount (height w s) (B:ℝ) (heavy w).card:ℝ) :=
    by exact_mod_cast hbad
  have hq := mul_le_mul_of_nonneg_right hbadR hdiff
  have hmR : ((heavy w).card:ℝ) ≤ M := by exact_mod_cast hc
  have hm := mul_le_mul_of_nonneg_right hmR (show (0:ℝ) ≤ 1/(2:ℝ)^b by positivity)
  rw [show (M:ℝ)/(2:ℝ)^b=M*(1/(2:ℝ)^b) by ring] at hnumR
  linarith
#check @clock_from_gap
#check @floor_contradiction
#check @high_count_le
#print axioms clock_from_gap
#print axioms floor_contradiction
#print axioms high_count_le
end
end CollatzConjecture.KnownRowsPopulation

end
-- END Collatz.Community.Ledger.KnownRowsPopulation

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native113Final
section

/-! Smaller113 native integration of C4's public115 argument.
Original row, profile, physical-growth, marked-population, lattice and
cycle authors retain all mathematical/source credit. GPT-6.1-Sol.
Only dependency selection and exact data regeneration are new here.
Frozen smaller certificate SHA256: 245e5bc1dd3cd77abd9fdc178f3074a00b0112d6ec5ff20ddbf5bb30cf17e023.
No native or mathematical count claim until the final source passes.
-/
/-!
Actual-cycle marked-population composition using six previously proved rise
rows. The existing profile, marked convolution, exact-height, verified-floor,
finite-cap Growth and logarithmic-bracket authors retain their proofs and
credit. This module introduces no new row estimate or Growth assumption.
The only nonstructural premise of the final113 theorem is convergence below
2^71. The cap112 proof uses all four endpoint floor cells71 through74.
-/
namespace CollatzConjecture.Native113Final
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open Cap169Profile Cap169ProfileActual Cap169Marked Cap169Lattice
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
noncomputable section

theorem natural_rows (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a ∈ w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (s : Fin (heavy w).card) :
    NaturalRows w s Native113.knownRows := by
  simpa only [NaturalRows,Native113.knownRows,Native113Inputs.grid] using
    Native113Inputs.rows w ha hd hi s

theorem below (w : List ℕ) (K : ℕ) (p : Bracket)
    (h : (w.length:ℝ)≤(K:ℝ)) (hK : K<threshold p) : w.length<threshold p := by
  have hh : w.length≤K := by exact_mod_cast h
  omega

section Actual
variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a ∈ w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
variable (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
variable (hne : cycleRoot w≠1) (hc : (heavy w).card≤112)
variable (s : Fin (heavy w).card) (hs : ∀ k,endpoint w s≤endpoint w k)
include ha hd hi verified hne hc hs

theorem period345 (hroot : height w s 0≤345) : (w.length:ℝ)≤2514683946566970442525 :=
  KnownRowsActualBudget.period w ha hd hi 112 (by decide) verified hne hc s hs
    Native113.knownRows (natural_rows w ha hd hi s)
    345 Native113Data345.bounds Native113Data345.steps Native113Data345.checked
    hroot 2514683946566970442525 Native113Budget.total345

theorem period81 (hroot : height w s 0≤81) : (w.length:ℝ)≤177567311181232433980 :=
  KnownRowsActualBudget.period w ha hd hi 112 (by decide) verified hne hc s hs
    Native113.knownRows (natural_rows w ha hd hi s)
    81 Native113Data81.bounds Native113Data81.steps Native113Data81.checked
    hroot 177567311181232433980 Native113Budget.total81

theorem period75 (hroot : height w s 0≤75) : (w.length:ℝ)≤175550886821170773288 :=
  KnownRowsActualBudget.period w ha hd hi 112 (by decide) verified hne hc s hs
    Native113.knownRows (natural_rows w ha hd hi s)
    75 Native113Data75.bounds Native113Data75.steps Native113Data75.checked
    hroot 175550886821170773288 Native113Budget.total75

theorem period72 (hroot : height w s 0≤72) : (w.length:ℝ)≤174951636659672278510 :=
  KnownRowsActualBudget.period w ha hd hi 112 (by decide) verified hne hc s hs
    Native113.knownRows (natural_rows w ha hd hi s)
    72 Native113Data72.bounds Native113Data72.steps Native113Data72.checked
    hroot 174951636659672278510 Native113Budget.total72

theorem period73 (hroot : height w s 0≤73) : (w.length:ℝ)≤175151386713505110103 :=
  KnownRowsActualBudget.period w ha hd hi 112 (by decide) verified hne hc s hs
    Native113.knownRows (natural_rows w ha hd hi s)
    73 Native113Data73.bounds Native113Data73.steps Native113Data73.checked
    hroot 175151386713505110103 Native113Budget.total73

theorem period74 (hroot : height w s 0≤74) : (w.length:ℝ)≤175351136767337941696 :=
  KnownRowsActualBudget.period w ha hd hi 112 (by decide) verified hne hc s hs
    Native113.knownRows (natural_rows w ha hd hi s)
    74 Native113Data74.bounds Native113Data74.steps Native113Data74.checked
    hroot 175351136767337941696 Native113Budget.total74

theorem marked80 (hroot : height w s 0≤80) (u K : ℕ)
    (hu : highCount (height w s) (80:ℝ) (heavy w).card≤u) (hu112 : u≤112)
    (hK : 112*80*scale+value Native113Data80.C u≤K*scale) :
    (w.length:ℝ)≤K :=
  Native113MarkedActual.marked_period w ha hd hi 112 (by decide) verified hne hc s hs
    Native113.knownRows (natural_rows w ha hd hi s)
    80 Native113Data80.bounds Native113Data80.steps Native113Data80.checked
    hroot Native113Data80.D Native113Data80.C Native113Data80.convolutionChecked
    u hu hu112 K hK

theorem root_le75 : height w s 0≤75 := by
  have hc169 : (heavy w).card≤169 := hc.trans (by decide)
  have h345 := Cap169GapPopulation.initial_clock w ha hd hi hne hc169 s hs
  have k43 := below w 2514683946566970442525 .p43
    (period345 w ha hd hi verified hne hc s hs h345) Native113Budget.small345
  have h81 := KnownRowsPopulation.clock_from_gap w ha hd hi 112 .p43 k43 hc s hs 81
    Native113Budget.clock345
  have k41 := below w 177567311181232433980 .p41
    (period81 w ha hd hi verified hne hc s hs h81) Native113Budget.small81
  exact KnownRowsPopulation.clock_from_gap w ha hd hi 112 .p41 k41 hc s hs 75
    Native113Budget.clock81

theorem cell71 (hfloor : 2^71≤endpoint w s)
    (hclock : height w s 0≤72) : False := by
  have k0 := below w 174951636659672278510 .p41
    (period72 w ha hd hi verified hne hc s hs hclock) Native113Budget.cell71_small
  have h80 : height w s 0≤80 := hclock.trans (by norm_num)
  have hu0 := KnownRowsPopulation.high_count_le w ha hd hi 112 .p41 k0 hc s hs
    71 80 104 (by decide) hfloor (by simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using Native113Budget.cell71_count0)
  have k1 := below w 12543080336175560534 .p39
    (marked80 w ha hd hi verified hne hc s hs h80 104 12543080336175560534 hu0 (by decide)
      Native113Budget.marked104) Native113Budget.cell71_marked_small0
  have hu1 := KnownRowsPopulation.high_count_le w ha hd hi 112 .p39 k1 hc s hs
    71 80 88 (by decide) hfloor (by simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using Native113Budget.cell71_count1)
  have k2 := below w 29427848483574342 .p35
    (marked80 w ha hd hi verified hne hc s hs h80 88 29427848483574342 hu1 (by decide)
      Native113Budget.marked88) Native113Budget.cell71_marked_small1
  exact KnownRowsPopulation.floor_contradiction w ha hd hi 112 .p35 k2 hc s hs
    71 hfloor Native113Budget.floor71

theorem cell72 (hfloor : 2^72≤endpoint w s)
    (hclock : height w s 0≤73) : False := by
  have k0 := below w 175151386713505110103 .p41
    (period73 w ha hd hi verified hne hc s hs hclock) Native113Budget.cell72_small
  have h80 : height w s 0≤80 := hclock.trans (by norm_num)
  have hu0 := KnownRowsPopulation.high_count_le w ha hd hi 112 .p41 k0 hc s hs
    72 80 96 (by decide) hfloor (by simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using Native113Budget.cell72_count0)
  have k1 := below w 607549066043781453 .p35
    (marked80 w ha hd hi verified hne hc s hs h80 96 607549066043781453 hu0 (by decide)
      Native113Budget.marked96) Native113Budget.cell72_marked_small0
  exact KnownRowsPopulation.floor_contradiction w ha hd hi 112 .p35 k1 hc s hs
    72 hfloor Native113Budget.floor72

theorem cell73 (hfloor : 2^73≤endpoint w s)
    (hclock : height w s 0≤74) : False := by
  have k0 := below w 175351136767337941696 .p41
    (period74 w ha hd hi verified hne hc s hs hclock) Native113Budget.cell73_small
  have h80 : height w s 0≤80 := hclock.trans (by norm_num)
  have hu0 := KnownRowsPopulation.high_count_le w ha hd hi 112 .p41 k0 hc s hs
    73 80 80 (by decide) hfloor (by simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using Native113Budget.cell73_count0)
  have k1 := below w 1425396424345128 .p35
    (marked80 w ha hd hi verified hne hc s hs h80 80 1425396424345128 hu0 (by decide)
      Native113Budget.marked80) Native113Budget.cell73_marked_small0
  exact KnownRowsPopulation.floor_contradiction w ha hd hi 112 .p35 k1 hc s hs
    73 hfloor Native113Budget.floor73

theorem cell74 (hfloor : 2^74≤endpoint w s)
    (hclock : height w s 0≤75) : False := by
  have k0 := below w 175550886821170773288 .p41
    (period75 w ha hd hi verified hne hc s hs hclock) Native113Budget.cell74_small
  have h80 : height w s 0≤80 := hclock.trans (by norm_num)
  have hu0 := KnownRowsPopulation.high_count_le w ha hd hi 112 .p41 k0 hc s hs
    74 80 48 (by decide) hfloor (by simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using Native113Budget.cell74_count0)
  have k1 := below w 7845892438 .p35
    (marked80 w ha hd hi verified hne hc s hs h80 48 7845892438 hu0 (by decide)
      Native113Budget.marked48) Native113Budget.cell74_marked_small0
  exact KnownRowsPopulation.floor_contradiction w ha hd hi 112 .p35 k1 hc s hs
    74 hfloor Native113Budget.floor74

end Actual

/-- Every nontrivial positive integral cycle has at least113 heavy exponents,
assuming only the stated finite convergence range. -/
theorem at_least_113
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) (ha : ∀ a ∈ w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    113≤w.countP (fun a => decide (2≤a)) := by
  classical
  have htwelve := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
  have hpos : 0<(heavy w).card := by rw [card_heavy];omega
  let : NeZero (heavy w).card := ⟨by omega⟩
  by_contra! hbad
  have hc : (heavy w).card≤112 := by rw [card_heavy];omega
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image Finset.univ (endpoint w) Finset.univ_nonempty
  have hs' : ∀ k,endpoint w s≤endpoint w k := fun k => hs k (by simp)
  have h75 := root_le75 w ha hd hi verified hne hc s hs'
  have hN75 := Cap169GapPopulation.endpoint_lt_of_clock w s 75 h75
  have hN71 : 2^71≤endpoint w s :=
    ExactHeightWindow.phase_floor_of_verified w ha hd hi verified hne s
  have clock (B : ℕ) (hN : endpoint w s<2^B) : height w s 0≤(B:ℝ) := by
    simpa only [height,phase,Nat.cast_zero,add_zero] using clock_le_nat w s (H:=B) (by omega)
  by_cases h72 : endpoint w s<2^72
  · exact cell71 w ha hd hi verified hne hc s hs' hN71 (clock 72 h72)
  by_cases h73 : endpoint w s<2^73
  · exact cell72 w ha hd hi verified hne hc s hs' (by omega) (clock 73 h73)
  by_cases h74 : endpoint w s<2^74
  · exact cell73 w ha hd hi verified hne hc s hs' (by omega) (clock 74 h74)
  exact cell74 w ha hd hi verified hne hc s hs' (by omega) (clock 75 hN75)

#check @at_least_113
#print axioms natural_rows
#print axioms root_le75
#print axioms cell71
#print axioms cell72
#print axioms cell73
#print axioms cell74
#print axioms at_least_113
end
end CollatzConjecture.Native113Final

end
-- END Collatz.Community.Ledger.Native113Final
