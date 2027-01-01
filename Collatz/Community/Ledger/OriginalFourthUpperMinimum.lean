import Collatz.Community.Ledger.OriginalFourthUpperPartner
import Collatz.Community.Ledger.OriginalAffineExcursionFloor

/-! # The first upper step admitting a smaller source and its exact height

Among all clocks and all positive starts below the raw source, a bounded
path first reaches the upper orbit at step four. The least admissible
height there is (8192 P+22)/3. Every first arrival at that height passes
the same physical integer exactly seventeen steps before the meeting.
-/
namespace CollatzConjecture.OriginalFourthUpperMinimum

open Function
open OriginalFourthUpperPartner
open OriginalSinglePairReduction (upper)
open OriginalSeparatedRunHeights (Bounded)
open OriginalAffineExcursionFloor (inspect sound)
open private upper_line lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
open private check check_sound from Collatz.Community.Ledger.OriginalSeparatedRunHeights
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1400

private abbrev floor0 : ℕ := 4*p0-1
private abbrev floor1 : ℕ := 4*stride
private abbrev high0 : ℕ := 512*upper p0+1
private abbrev high1 : ℕ := 512*(9*stride)

private theorem floor_line (t : ℕ) : 4*parent t-1=floor0+floor1*t := by
  have hp : 0<4*p0 := by decide +kernel
  unfold parent floor0 floor1
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

private theorem high_line (t : ℕ) : high0+high1*t=512*upper (parent t)+1 := by
  rw [upper_line];unfold high0 high1;ring

private theorem third_check : inspect floor0 floor1 high0 high1 92 s3 d3=true := by decide +kernel
private theorem fourth_check : inspect floor0 floor1 h0 h1 90 s4 d4=true := by decide +kernel

private theorem header (t : ℕ) : Bounded (upper (parent t)) 3 (2*upper (parent t)) := by
  have cap:=check_sound (by decide +kernel :
    check (2*upper p0) (2*(9*stride)) 3 (upper p0) (9*stride)=true) t
  rw [upper_line]
  simpa only [Nat.mul_add,Nat.mul_assoc] using cap

/-- Any smaller start meeting one of the first four upper states must
make a high excursion, even if its own clock is arbitrarily late. -/
theorem early {t y j s : ℕ} (small : y<4*parent t-1) (clock : s<4)
    (hit : T^[j] y=T^[s] (upper (parent t))) :
    ∃ i ≤ j, j ≤ i+92 ∧ 512*upper (parent t)<T^[i] y := by
  let r:=3-s
  have three : r+s=3 := by dsimp only [r];omega
  have walk : T^[r+j] y=s3+d3*t := by
    rw [iterate_add_apply,hit,←iterate_add_apply,three,upper_three]
  rw [floor_line] at small
  obtain ⟨i,scope,near,peak⟩:=sound third_check small walk
  rw [high_line] at peak
  have before : i ≤ j := by
    by_contra! later
    have eqn : i=(i-j)+j := by omega
    have beyond : (i-j)+s ≤ 3 := by omega
    have cap:=header t _ beyond
    rw [eqn,iterate_add_apply,hit,←iterate_add_apply] at peak
    omega
  exact ⟨i,before,by omega,by omega⟩

/-- This lower bound applies to every donor and every incoming clock. -/
theorem fourth {t y j : ℕ} (small : y<4*parent t-1) (hit : T^[j] y=T^[4] (upper (parent t))) :
    ∃ i ≤ j, j ≤ i+90 ∧ height t ≤ T^[i] y := by
  rw [floor_line] at small
  rw [upper_four] at hit
  exact sound fourth_check small hit

def Admits (t s ceiling : ℕ) : Prop := ∃ y j, 0<y ∧ y<4*parent t-1 ∧
  Bounded y j ceiling ∧ T^[j] y=T^[s] (upper (parent t))

/-- Exact minimax over the whole ordinary inverse tree, including all
positive starts below the raw source and all path lengths. -/
theorem minimum (t ceiling : ℕ) : Admits t 4 ceiling ↔ height t ≤ ceiling := by
  constructor
  · rintro ⟨y,j,yp,small,cap,hit⟩
    obtain ⟨i,scope,_,peak⟩:=fourth small hit
    exact peak.trans (cap i scope)
  · intro bound
    have stats:=arithmetic t
    exact ⟨donor t,170,stats.1,by omega,fun i le=>(bounded t i le).trans bound,endpoint t⟩

/-- Every cap from the sharp minimum to 512 times the initial upper
value has exactly the same first accessible upper clock. -/
theorem first_iff {t ceiling s : ℕ} (available : height t ≤ ceiling)
    (cap : ceiling ≤ 512*upper (parent t)) (clock : s ≤ 4) : Admits t s ceiling ↔ s=4 := by
  refine ⟨?_,fun eqn=>eqn ▸ (minimum t ceiling).mpr available⟩
  rintro ⟨y,j,yp,sm,money,hit⟩
  by_contra! shorter
  obtain ⟨i,le,_,exp⟩:=early sm (by omega : s<4) hit
  exact exp.not_ge ((money _ le).trans cap)

private theorem before_check : ∀ i : Fin 17,
    s4<T^[i.val] h0 ∧ d4 ≤ shortcutSlope i.val h0*(h1/2^i.val) := by decide +kernel

private theorem suffix (t : ℕ) : T^[17] (height t)=T^[4] (upper (parent t)) ∧
    ∀ i<17, T^[4] (upper (parent t))<T^[i] (height t) := by
  refine ⟨?_,?_⟩
  · rw [←peak_position,←iterate_add_apply]
    exact endpoint t
  · intro i short
    have div : 2^i∣h1 := (pow_dvd_pow 2 (by omega : i ≤ 17)).trans (by decide +kernel)
    have repr : h1=2^i*(h1/2^i) := (Nat.mul_div_cancel' div).symm
    have checks:=before_check ⟨i,short⟩
    rw [upper_four,show T^[i] (height t)=T^[i] h0+(shortcutSlope i h0*(h1/2^i))*t
      from lift_at repr rfl rfl t]
    exact Nat.add_lt_add_of_lt_of_le checks.1 (Nat.mul_le_mul_right t checks.2)

/-- Every path attaining the minimum visits exactly the same integer.
On a first arrival, the final seventeen ordinary steps are forced. -/
theorem bottleneck {t y j : ℕ} (small : y<4*parent t-1)
    (cap : Bounded y j (height t)) (hit : T^[j] y=T^[4] (upper (parent t)))
    (first : ∀ i<j, T^[i] y≠T^[4] (upper (parent t))) :
    ∃ i, j=i+17 ∧ T^[i] y=height t := by
  obtain ⟨i,within,_,peak⟩:=fourth small hit
  have exactPeak:=(cap i within).antisymm peak
  have lap:=suffix t
  have after : T^[17+i] y=T^[4] (upper (parent t)) := by rw [iterate_add_apply,exactPeak,lap.1]
  have last : j ≤ 17+i := by
    by_contra! earlyHit
    exact first _ earlyHit after
  have long : 17 ≤ j-i := by
    by_contra! short
    have gap:=lap.2 (j-i) short
    rw [←exactPeak,←iterate_add_apply,Nat.sub_add_cancel within,hit] at gap
    exact gap.false
  exact ⟨i,by omega,exactPeak⟩

#print axioms early
#print axioms minimum
#print axioms first_iff
#print axioms bottleneck
end CollatzConjecture.OriginalFourthUpperMinimum
