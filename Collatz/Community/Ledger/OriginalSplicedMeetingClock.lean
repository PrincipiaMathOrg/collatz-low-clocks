import Collatz.Community.Ledger.OriginalTransientUpperCycleChart
import Collatz.Community.Ledger.OriginalRepeatingMeetingExact

/-! # Arbitrarily delayed first meetings on extendible row-zero cylinders

The 301-step contact and the 328-step return have the same four-bit
input requirement. Each return shifts both the contact and its last
unequal prefix by 328 steps. At clock 334 the raw child reaches the
sixth raw parent iterate, which keeps the entire joined prefix live.
-/
namespace CollatzConjecture.OriginalSplicedMeetingClock

open Function
open OriginalTransientUpperCycleChart (mass den intercept Edge Phase)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalSinglePairReduction (upper)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1800

def clock (k : ℕ) := 328*k+301

structure Physical (k Z : ℕ) : Prop where
  head : ∀ i≤clock k+2, rowSource Z≤T^[i] (rowSource Z)
  meeting : T^[clock k] Z=T^[clock k] (upper Z)
  apart : T^[clock k-1] Z≠T^[clock k-1] (upper Z)
  depth : 2^(328*k+4)∣mass Z

private theorem low {Z : ℕ} (ph : Phase Z) : Z%16=10 := by
  have base : 16∣mass 10 := by decide +kernel
  have eqn : den*Z+intercept ≡ den*10+intercept [MOD 16] :=
    (Nat.modEq_zero_iff_dvd.mpr ph).trans (Nat.modEq_zero_iff_dvd.mpr base).symm
  exact Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime 16 den)
    (Nat.ModEq.add_right_cancel' intercept eqn)

private theorem prephase {k Z : ℕ} (p : Physical k Z) : Phase Z :=
  (pow_dvd_pow 2 (by omega : 4≤328*k+4)).trans p.depth

/-- One binary digit selection for the full 328-letter inverse return.
The new parameter ranges over a complete binary cylinder, including its
least positive representative. -/
private theorem extend (f b : ℕ) :
    ∃ c<2^(328+f), ∀ {Z : ℕ}, Z≡c [MOD 2^(328+f)] →
      ∃ P, Edge P Z ∧ P≡b [MOD 2^f] := by
  obtain ⟨c,small,sel⟩:=linear_class (p:=2^(328+f)) (a:=3^207) (b:=intercept) (t:=2^328*b)
    (by positivity) ((by decide : Nat.Coprime 2 3).pow ..)
  refine ⟨c,small,fun {Z} near=>?_⟩
  have full : 3^207*Z+intercept≡2^328*b [MOD 2^(328+f)] := by
    simpa only [Nat.add_comm intercept] using (sel Z).mpr near
  have reduced := full.of_dvd (pow_dvd_pow 2 (by omega : 328≤328+f))
  have div := Nat.modEq_zero_iff_dvd.mp (reduced.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)))
  obtain ⟨P,eqn⟩:=div
  rw [eqn,pow_add] at full
  exact ⟨P,eqn,Nat.ModEq.mul_left_cancel' (by positivity : 2^328≠0) full⟩

private theorem returns {k P Z : ℕ} (ph : Physical k P) (edge : Edge P Z) : Physical (k+1) Z := by
  have p4:=prephase ph
  have lower := edge.lower p4
  have upperHit := edge.upper p4
  have raw := edge.source_return p4
  have next : clock (k+1)=328+clock k := by simp [clock,Nat.mul_succ];omega
  have le : Z≤P := by
    have more : 2^328*Z≤3^207*Z := Nat.mul_le_mul_right Z (by decide +kernel)
    have add : 3^207*Z≤3^207*Z+intercept := Nat.le_add_right ..
    rw [show 3^207*Z+intercept=2^328*P from edge] at add
    exact Nat.le_of_mul_le_mul_left (more.trans add) (by positivity : 0<2^328)
  have paired (s : ℕ) (room : 4 ≤ s) :
      T^[328+s] Z=T^[s] P ∧ T^[328+s] (upper Z)=T^[s] (upper P) := by
    constructor
    · rw [Nat.add_comm 328 s,iterate_add_apply,lower]
    · rw [show 328+s=(s-4)+332 by omega, iterate_add_apply,upperHit,←iterate_add_apply,
        Nat.sub_add_cancel room]
  have wide : 5≤clock k := by unfold clock;omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    by_cases short : i≤334
    · exact edge.source_head p4 i short
    · have shape : i=(i-334)+334 := by omega
      rw [shape,iterate_add_apply,raw,←iterate_add_apply]
      have inherited:=ph.head ((i-334)+6) (by omega)
      have start : rowSource Z≤rowSource P := by unfold rowSource;omega
      exact start.trans inherited
  · obtain ⟨left,right⟩:=paired (clock k) (by omega)
    rw [next,left,right,ph.meeting]
  · obtain ⟨left,right⟩:=paired (clock k-1) (by omega)
    rw [next,show 328+clock k-1=328+(clock k-1) by omega,left,right]
    exact ph.apart
  · have deeper:=edge.deeper ph.depth
    have times : 328*(k+1)+4=(328*k+4)+328 := by rw [Nat.mul_succ]
    exact times ▸ deeper

/-- One residue for each requested number of laps. Its clock is always
the *first* simultaneous contact; its row-zero prefix is nonfalling
through the raw clock two steps later. -/
theorem cylinder (k : ℕ) :
    ∃ b, 0<b ∧ b<2^(clock k) ∧ b%16=10 ∧
      ∀ {Z : ℕ}, Z≡b [MOD 2^(clock k)] → Physical k Z := by
  induction k with
  | zero =>
    refine ⟨OriginalRepeatingMeetingChart.seed,by decide +kernel,by decide +kernel,
      by decide +kernel,fun {Z} ph=>?_⟩
    have orig : OriginalRepeatingMeetingChart.Phase Z := ph
    have small : Z≡10 [MOD 16] := (ph.of_dvd (show 16∣2^(clock 0) by decide +kernel)).trans
      (by decide +kernel)
    have d : 16∣mass Z := Nat.modEq_zero_iff_dvd.mp
      (((small.mul_left den).add_right intercept).trans (by decide +kernel))
    exact ⟨OriginalRepeatingMeetingChart.source_head orig,OriginalRepeatingMeetingChart.meeting orig,
      OriginalRepeatingMeetingExact.apart orig,d⟩
  | succ k ih =>
    obtain ⟨b,_,_,_,old⟩:=ih
    obtain ⟨c,small,step⟩:=extend (clock k) b
    have n : clock (k+1)=328+clock k := by rw [clock,clock,Nat.mul_succ];omega
    have build {Z : ℕ} (near : Z≡c [MOD 2^(clock (k+1))]) : Physical (k+1) Z := by
      obtain ⟨P,edge,phase⟩:=step (n ▸ near)
      exact returns (old phase) edge
    have ph := prephase (build (Z:=c) Nat.ModEq.rfl)
    exact ⟨c,OriginalTransientUpperCycleChart.phase_pos ph,n ▸ small,low ph,fun h=>build h⟩

/-- Before its stated clock an input on the cylinder has no synchronous
meeting, even one very early in a lap. -/
theorem Physical.first {k Z : ℕ} (p : Physical k Z) {i : ℕ} (early : i<clock k) :
    T^[i] Z≠T^[i] (upper Z) := by
  intro hit
  have lifted:=congrArg (T^[(clock k-1)-i]) hit
  rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel (by omega)] at lifted
  exact p.apart lifted

/-- The signed 328-cycle separates independently chosen clocks while
21 binary digits remain. This part has no lower bound on the input size. -/
theorem Physical.square {k Z H : ℕ} (p : Physical k Z) (room : H+21≤328*k+4) :
    ∀ i≤H, ∀ j≤H, T^[i] Z≠T^[j] (upper Z) :=
  OriginalTransientUpperCycleChart.no_meeting (OriginalTransientUpperCycleChart.phase_pos (prephase p))
    ((pow_dvd_pow 2 room).trans p.depth)

/-- If an entire row-zero cylinder stays nonfalling, none of its homogeneous
slopes can dip below one. Translating the input by one sufficiently large
multiple of the period removes the affine constant. -/
private theorem rates_of_head {Z h i : ℕ} (zp : 0<Z) (early : i≤h+2)
    (floor : ∀ v : ℕ, rowSource (Z+2^h*v)≤T^[i] (rowSource (Z+2^h*v))) :
    2^i ≤ shortcutSlope i (rowSource Z) := by
  let x:=rowSource Z
  let f:=2^(h+2-i)
  let v:=T^[i] x+1
  have pos : 0<f := by dsimp only [f];positivity
  have split : 2^(h+2)=2^i*f := by dsimp only [f];rw [←pow_add];congr 1;omega
  have arg : rowSource (Z+2^h*v)=x+2^i*(f*v) := by
    change 4*(Z+2^h*v)-1=(4*Z-1)+2^i*(f*v)
    have product : 4*(2^h*v)=2^i*(f*v) := by
      rw [←Nat.mul_assoc,show 4*2^h=2^(h+2) by rw [pow_add];ring,split];ring
    rw [Nat.mul_add,product];omega
  have bound:=floor v
  rw [arg,shortcutIterate_add_pow] at bound
  by_contra! less
  have price:=Nat.mul_le_mul_right (f*v) (show shortcutSlope i x+1≤2^i from less)
  rw [Nat.add_mul,Nat.one_mul] at price
  have ample : T^[i] x < f*v :=
    (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left v pos)
  omega

theorem cylinder_rates (k : ℕ) :
    ∃ b, 0<b ∧ b<2^(clock k) ∧ b%16=10 ∧
      ∀ {Z : ℕ}, Z≡b [MOD 2^(clock k)] →
        Physical k Z ∧ ∀ i≤clock k+2, 2^i≤3^(shortcutOddCount i (rowSource Z)) := by
  obtain ⟨b,positive,small,ten,good⟩:=cylinder k
  refine ⟨b,positive,small,ten,fun {Z} near=>⟨good near,fun i early=>?_⟩⟩
  have zp:=OriginalTransientUpperCycleChart.phase_pos (prephase (good near))
  rw [←shortcutSlope_eq_three_pow]
  apply rates_of_head zp early
  intro v
  have same : Z+2^(clock k)*v≡Z [MOD 2^(clock k)] := Nat.add_mul_mod_self_left ..
  exact (good (same.trans near)).head i early

#print axioms cylinder
#print axioms cylinder_rates
#print axioms Physical.first
#print axioms Physical.square
end CollatzConjecture.OriginalSplicedMeetingClock
