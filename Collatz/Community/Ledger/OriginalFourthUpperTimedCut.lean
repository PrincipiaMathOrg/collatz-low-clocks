import Collatz.Community.Ledger.OriginalFourthUpperPartner
import Collatz.Community.Ledger.OriginalTimedAffineCut

/-! # One forced vertex for bounded meetings over a broader ternary class

Only 49 prescribed ternary digits and four binary digits are used here.
The single reverse certificate at the fourth upper step also excludes
all three previous steps and the initial upper value. Their ordinary
approach uses the opposite last predecessor of the fourth state.
-/
namespace CollatzConjecture.OriginalFourthUpperTimedCut

open Function
open OriginalSinglePairReduction (upper)
open OriginalSeparatedRunHeights (Bounded)
open private check check_sound from Collatz.Community.Ledger.OriginalSeparatedRunHeights
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1500

abbrev base : ℕ := 1308045617703205676251066
abbrev stride : ℕ := 16*3^49
abbrev w0 : ℕ := (8192*base+22)/3
abbrev w1 : ℕ := 8192*(stride/3)
private abbrev r3 : ℕ := (81*base-2)/8
private abbrev d3 : ℕ := 162*3^49
private abbrev r4 : ℕ := (243*base+2)/16
private abbrev d4 : ℕ := 243*3^49
private abbrev f0 : ℕ := 4*base-1
private abbrev f1 : ℕ := 4*stride
private abbrev c0 : ℕ := 512*upper base
private abbrev c1 : ℕ := 512*(9*stride)
def parent (t : ℕ) := base+stride*t
def vertex (t : ℕ) := w0+w1*t

theorem of_residues {P : ℕ} (binary : P%16=10) (ternary : P ≡ base [MOD 3^49]) : ∃ t, P=parent t := by
  have bin : P ≡ base [MOD 16] := binary.trans (by decide)
  have both:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime 16 (3^49))).mp ⟨bin,ternary⟩
  have raw : P%stride=base := Eq.trans both (Nat.mod_eq_of_lt (by decide +kernel))
  exact ⟨P/stride,by simpa only [parent,raw] using (Nat.mod_add_div P stride).symm⟩

private theorem upper_line (t : ℕ) : upper (parent t)=upper base+(9*stride)*t := by
  have pos : 0<9*base := by decide +kernel
  unfold parent upper
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

private theorem floor_line (t : ℕ) : 4*parent t-1=f0+f1*t := by
  have pos : 0<4*base := by decide +kernel
  unfold parent f0 f1
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

private theorem cap_line (t : ℕ) : 512*upper (parent t)=c0+c1*t := by rw [upper_line];unfold c0 c1;ring

private theorem to_three (t : ℕ) : T^[3] (upper (parent t))=r3+d3*t := by
  rw [upper_line]
  exact lift_at (u:=18*3^49) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

private theorem to_four (t : ℕ) : T^[4] (upper (parent t))=r4+d4*t := by
  rw [upper_line]
  exact lift_at (u:=9*3^49) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem identity (t : ℕ) : 3*vertex t=8192*parent t+22 := by
  unfold vertex parent
  have c : 3*w0=8192*base+22 := by decide +kernel
  have s : 3*w1=8192*stride := by decide +kernel
  linear_combination c+t*s

private theorem last (t : ℕ) : T^[17] (vertex t)=T^[4] (upper (parent t)) ∧
    T^[16] (vertex t)≠T^[3] (upper (parent t)) := by
  rw [to_four,to_three]
  have penultimate : T^[16] (vertex t)=2*r4+(2*d4)*t :=
    lift_at (u:=w1/2^16) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  have unequal : r3+d3*t<2*r4+(2*d4)*t :=
    Nat.add_lt_add_of_lt_of_le (by decide +kernel) (Nat.mul_le_mul_right t (by decide +kernel))
  exact ⟨lift_at (u:=w1/2^17) (by decide +kernel) (by decide +kernel) (by decide +kernel) t,
    penultimate ▸ unequal.ne'⟩

private theorem header (t : ℕ) : Bounded (upper (parent t)) 4 (512*upper (parent t)) := by
  rw [cap_line,upper_line]
  exact check_sound (by decide +kernel : check c0 c1 4 (upper base) (9*stride)=true) t

private theorem tree : OriginalTimedAffineCut.inspect f0 f1 c0 c1 w0 w1 17 93 0 r4 d4=true := by decide +kernel

/-- The bound is a fixed cap of 512 times the upper start. A path can
attain many heights above the marked vertex and still be forced through
that integer at exactly the same clock before arrival. -/
theorem at_four {t y j : ℕ} (sm : y<4*parent t-1) (cap : Bounded y j (512*upper (parent t)))
    (hit : T^[j] y=T^[4] (upper (parent t))) : ∃ i, j=i+17 ∧ T^[i] y=vertex t := by
  rw [floor_line] at sm
  rw [cap_line] at cap
  rw [to_four] at hit
  exact OriginalTimedAffineCut.sound tree sm cap hit

private theorem before_four {t y j s : ℕ} (sm : y<4*parent t-1) (cap : Bounded y j (512*upper (parent t)))
    (clock : s<4) (hit : T^[j] y=T^[s] (upper (parent t))) : False := by
  let r:=4-s
  have four : r+s=4 := by dsimp only [r];omega
  have walk : T^[r+j] y=T^[4] (upper (parent t)) := by rw [iterate_add_apply,hit,←iterate_add_apply,four]
  have extended : Bounded y (r+j) (512*upper (parent t)) := by
    intro a scope
    by_cases le : a ≤ j
    · exact cap a le
    · rw [show a=(a-j)+j by omega,iterate_add_apply,hit,←iterate_add_apply]
      exact header t _ (by omega)
  obtain ⟨i,when,mark⟩:=at_four sm extended walk
  have head : T^[16+i] y=T^[3] (upper (parent t)) := by
    rw [show 16+i=(3-s)+j by omega,iterate_add_apply,hit,←iterate_add_apply,show 3-s+s=3 by omega]
  rw [iterate_add_apply,mark] at head
  exact (last t).2 head

/-- One ordinary return equation characterizes every bounded direct
meeting with the first five upper states, even at an unbounded lower clock. -/
theorem contact_iff {t y j s : ℕ} (sm : y<4*parent t-1) (cap : Bounded y j (512*upper (parent t)))
    (clock : s ≤ 4) : T^[j] y=T^[s] (upper (parent t)) ↔ s=4 ∧ ∃ i, j=i+17 ∧ T^[i] y=vertex t := by
  constructor
  · intro hit
    have eqn : s=4 := by by_contra! h;exact before_four sm cap (by omega) hit
    subst s
    exact ⟨rfl,at_four sm cap hit⟩
  · rintro ⟨rfl,i,rfl,mark⟩
    rw [Nat.add_comm i 17,iterate_add_apply,mark,(last t).1]

theorem direct {t j s : ℕ} (cap : Bounded (parent t) j (512*upper (parent t))) (clock : s ≤ 4) :
    T^[j] (parent t)=T^[s] (upper (parent t)) ↔
      s=4 ∧ ∃ i, j=i+17 ∧ T^[i] (parent t)=vertex t := by
  have big : 2 ≤ parent t := (by decide : 2 ≤ base).trans (Nat.le_add_right ..)
  exact contact_iff (by omega) cap clock

#print axioms at_four
#print axioms contact_iff
#print axioms direct
end CollatzConjecture.OriginalFourthUpperTimedCut
