import Collatz.Community.Ledger.OriginalSeparatedRunHeights
import Collatz.Community.Ledger.OriginalTransientUpstreamArrivalPeak

/-! # A smaller ordinary partner at the fourth upper step

One arithmetic parent class contains every compatible nonterminal of the
328-step reduction. A single explicit physical start below three quarters
of its parent lands at the fourth upper iterate. The exact height of its
170-step path is attained at step 153.
-/
namespace CollatzConjecture.OriginalFourthUpperPartner

open Function
open OriginalSinglePairReduction (upper)
open OriginalSeparatedRunHeights (Bounded)
open OriginalTransientUpperCycleChart (Edge intercept)
open private check check_sound from Collatz.Community.Ledger.OriginalSeparatedRunHeights
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 14000
set_option exponentiation.threshold 1400

abbrev p0 : ℕ := 1959199051926246848646849979180905683533136776971274
abbrev stride : ℕ := 16*3^105
abbrev y0 : ℕ := 1463275484706747058891492433880648330825843030962023
abbrev d : ℕ := 512162078863250907250570055642823275455544521941547
abbrev h0 : ℕ := (8192*p0+22)/3
abbrev h1 : ℕ := 8192*(stride/3)
abbrev s3 : ℕ := (81*p0-2)/8
abbrev d3 : ℕ := 162*3^105
abbrev s4 : ℕ := (243*p0+2)/16
abbrev d4 : ℕ := 243*3^105

def parent (t : ℕ) := p0+stride*t
def donor (t : ℕ) := y0+2^170*t
def height (t : ℕ) := h0+h1*t

/-- The physical class uses four binary and 105 ternary digits. -/
theorem of_residues {P : ℕ} (phase : P%16=10) (ternary : P ≡ p0 [MOD 3^105]) :
    ∃ t, P=parent t := by
  have binary : P ≡ p0 [MOD 16] := phase.trans (by decide)
  have all:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime 16 (3^105))).mp ⟨binary,ternary⟩
  have raw : P%stride=p0 := Eq.trans all (Nat.mod_eq_of_lt (by decide +kernel : p0<stride))
  exact ⟨P/stride,by simpa only [parent,raw] using (Nat.mod_add_div P stride).symm⟩

theorem of_edge {P C : ℕ} (edge : Edge P C) (phase : P%16=10) : ∃ t, P=parent t := by
  have pulse : 3^207*C ≡ 0 [MOD 3^105] :=
    Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow 3 (by decide : 105≤207)).mul_right C)
  have eqn : 2^328*P ≡ 2^328*p0 [MOD 3^105] := by
    rw [show 2^328*P=3^207*C+intercept from edge.symm]
    simpa using pulse.add (by decide +kernel : intercept ≡ 2^328*p0 [MOD 3^105])
  exact of_residues phase (Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow 105 328) eqn)

private theorem lift_at {n a step u base slope : ℕ} (cover : step=2^n*u)
    (constant : T^[n] a=base) (coefficient : shortcutSlope n a*u=slope) (t : ℕ) :
    T^[n] (a+step*t)=base+slope*t := by
  rw [cover,Nat.mul_assoc,shortcutIterate_add_pow,constant,←Nat.mul_assoc,coefficient]

private theorem upper_line (t : ℕ) : upper (parent t)=upper p0+(9*stride)*t := by
  have pos : 0<9*p0 := by decide +kernel
  unfold parent upper
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

theorem upper_three (t : ℕ) : T^[3] (upper (parent t))=s3+d3*t := by
  rw [upper_line]
  exact lift_at (u:=18*3^105) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem upper_four (t : ℕ) : T^[4] (upper (parent t))=s4+d4*t := by
  rw [upper_line]
  exact lift_at (u:=9*3^105) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem endpoint (t : ℕ) : T^[170] (donor t)=T^[4] (upper (parent t)) := by
  rw [upper_four]
  exact lift_at (u:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem peak_position (t : ℕ) : T^[153] (donor t)=height t :=
  lift_at (u:=2^17) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem bounded (t : ℕ) : Bounded (donor t) 170 (height t) :=
  check_sound (by decide +kernel : check h0 h1 170 y0 (2^170)=true) t

theorem arithmetic (t : ℕ) :
    0<donor t ∧ 4*donor t<3*parent t ∧ 3^105*donor t+d=2^166*parent t ∧
      3*height t=8192*parent t+22 ∧ height t<304*upper (parent t) := by
  rw [upper_line]
  dsimp only [donor,parent,height]
  have c1 : 4*y0<3*p0 := by decide +kernel
  have s1 : 4*2^170≤3*stride := by decide +kernel
  have c2 : 3^105*y0+d=2^166*p0 := by decide +kernel
  have s2 : 3^105*2^170=2^166*stride := by decide +kernel
  have c3 : 3*h0=8192*p0+22 := by decide +kernel
  have s3' : 3*h1=8192*stride := by decide +kernel
  have c4 : h0<304*upper p0 := by decide +kernel
  have s4' : h1≤304*(9*stride) := by decide +kernel
  have l1:=Nat.add_lt_add_of_lt_of_le c1 (Nat.mul_le_mul_right t s1)
  have l4:=Nat.add_lt_add_of_lt_of_le c4 (Nat.mul_le_mul_right t s4')
  refine ⟨Nat.add_pos_left (by decide : 0<y0) _,by linear_combination l1,?_,?_,by linear_combination l4⟩
  · linear_combination c2+t*s2
  · linear_combination c3+t*s3'

/-- Both arms have explicit representatives below the parent under
ordinary strong induction. The lower arm takes one halving. -/
theorem partners (t : ℕ) : ∃ x y, 0<x ∧ x<parent t ∧ 0<y ∧ 4*y<3*parent t ∧
    T (parent t)=x ∧ T^[170] y=T^[4] (upper (parent t)) := by
  have even : Even (parent t) := by
    rw [Nat.even_iff];unfold parent
    rw [Nat.add_mod,Nat.mul_mod,show p0%2=0 by decide,show stride%2=0 by decide];simp
  have large : 2≤parent t := (by decide : 2≤p0).trans (Nat.le_add_right ..)
  exact ⟨(parent t)/2,donor t,by omega,by omega,(arithmetic t).1,(arithmetic t).2.1,
    by rw [shortcutStep,ite_eq_left even],endpoint t⟩

#print axioms of_edge
#print axioms endpoint
#print axioms bounded
#print axioms partners
end CollatzConjecture.OriginalFourthUpperPartner
