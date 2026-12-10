import Collatz.Community.Ledger.OriginalPairSparseInheritance
import Collatz.Community.Ledger.OriginalSparseGapMeetingRealization
import Mathlib.Tactic.Primality.Lucas

/-! # Full original sparse survival for the smaller signed-wall comparison

On a ternary refinement of the negative-center return, the profile-ten
child is incident to a named paper request. Its source follows 63 fixed
ordinary steps and then enters an all-odd run long enough to survive the
rest of its full binary observation horizon.
-/
namespace CollatzConjecture.OriginalSignedWallChildSurvival

open Function FullHorizonOccupancy
open TriplingOneFamilySparseRequests (RequestRay source parent drops sparse_of_request)
open TriplingMersenneSupport (paperRequests S)
open private odd_slope from Collatz.Community.Ledger.OriginalSparseGapMeetingRealization
open private from_chunk from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private drops_false_iff_stays from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
local notation "T" => shortcutStep

def row : RequestRay := ⟨608103,497664,32837626,26873856⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem row_mem : row∈paperRequests :=
  from_chunk 166 8 (by decide +kernel) (by decide +kernel)

private abbrev Q : ℕ := 7625597484987
private abbrev P : ℕ := 10542738392771
private abbrev R : ℕ := 7878045777478627175

private theorem linear {Y t x W : ℕ} (form : Q*Y+P=9223372036854775808*W)
    (coords : Y=R+9223372036854775808*t) (hit : x=93459073520950639208+109418989131512359209*t) :
    x+1=14348907*W := by
  dsimp only [Q,P,R] at form coords
  linarith only [form,coords,hit]

private theorem entrance {Y W : ℕ} (form : Q*Y+P=2^63*W) :
    (∀ i≤63, 2^i ≤ shortcutSlope i Y) ∧ shortcutSlope 63 Y=3^42 ∧ T^[63] Y+1=14348907*W := by
  have zero : Q*Y+P ≡ 0 [MOD 2^63] := Nat.modEq_zero_iff_dvd.mpr ⟨W,form⟩
  have ref : Q*R+P ≡ 0 [MOD 2^63] := by decide +kernel
  have phase : Y ≡ R [MOD 2^63] := Nat.ModEq.cancel_left_of_coprime (by decide +kernel)
    (Nat.ModEq.add_right_cancel' P (zero.trans ref.symm))
  have coords : Y=R+2^63*(Y/2^63) := by
    have h:=Nat.mod_add_div Y (2^63)
    have m : Y%(2^63)=R := phase
    omega
  have tested : ∀ i : Fin 64, 2^i.val ≤ shortcutSlope i.val R := by decide +kernel
  have gain : shortcutSlope 63 R=109418989131512359209 := by decide +kernel
  have endpoint := shortcutIterate_add_pow 63 R (Y/2^63)
  rw [←coords,show T^[63] R=93459073520950639208 by decide +kernel,gain] at endpoint
  refine ⟨?_,(slope_eq_of_modEq phase).trans gain,linear form coords endpoint⟩
  intro i cap
  rw [slope_eq_of_modEq (phase.of_dvd (pow_dvd_pow 2 cap))]
  exact tested ⟨i,by omega⟩

/-- The fixed entrance and n consecutive odd steps pay for the stated
window on the actual source. -/
theorem source_window {Y n J w : ℕ} (form : Q*Y+P=2^63*(2^n*w))
    (reserve : 2^(63+n+J)≤3^42*3^n) : ∀ i≤63+n+J, Y≤T^[i] Y := by
  obtain ⟨pref,gain,endpoint⟩:=entrance form
  have div : 2^n∣T^[63] Y+1 := ⟨14348907*w,endpoint.trans (by ring)⟩
  have oddpart (i : ℕ) (short : i≤n) : shortcutSlope i (T^[63] Y)=3^i :=
    odd_slope (allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 short).trans div))
  intro i cap
  apply prefix_no_drop (Nat.ModEq.refl Y)
  by_cases pre : i≤63
  · exact pref i pre
  by_cases mid : i≤63+n
  · let j:=i-63
    rw [show i=63+j by dsimp only [j];omega,pow_add,shortcutSlope_add,oddpart j (by dsimp only [j];omega)]
    exact Nat.mul_le_mul (pref 63 le_rfl) (Nat.pow_le_pow_left (by decide) j)
  · let j:=i-(63+n)
    have en : shortcutSlope (63+n) Y=3^42*3^n := by rw [shortcutSlope_add,gain,oddpart n le_rfl]
    have mono : 3^42*3^n ≤ shortcutSlope i Y := by
      rw [←en,show i=(63+n)+j by dsimp only [j];omega,shortcutSlope_add (63+n) j]
      exact Nat.le_mul_of_pos_right _ (shortcutSlope_pos j _)
    exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) cap).trans (reserve.trans mono)

theorem source_survives {Y n J w : ℕ} (yp : 0<Y) (form : Q*Y+P=2^63*(2^n*w))
    (cofactor : w≤2^J) (reserve : 2^(63+n+J)≤3^42*3^n) :
    drops Y (Nat.size Y) Y=false := by
  have size : Nat.size Y≤63+n+J := by
    apply Nat.size_le.mpr
    rw [pow_add (2:ℕ) (63+n) J,pow_add (2:ℕ) 63 n]
    have lt : Y<2^63*2^n*w := by rw [Nat.mul_assoc,←form];dsimp only [Q,P];omega
    exact lt.trans_le (Nat.mul_le_mul_left _ cofactor)
  apply (drops_false_iff_stays Y (Nat.size Y) Y yp).mpr
  exact fun i cap => source_window form reserve i (cap.trans size)

private theorem half_scale (r : ℕ) : 2^(r+r/2)≤3^r := by
  let k:=r/2
  let b:=r%2
  have a : r=2*k+b := by dsimp only [k,b];omega
  have t : r+r/2=3*k+b := by dsimp only [k,b];omega
  rw [t,a,pow_add,pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2^3≤3^2) k)
    (Nat.pow_le_pow_left (by decide) b)

theorem reserve {d : ℕ} (deep : 244≤d) :
    2^(63+(d-26)+d/2) ≤ 3^42*3^(d-26) := by
  let r:=d-244
  have a : 63+(d-26)+d/2=403+(r+r/2) := by dsimp only [r];omega
  have b : 42+(d-26)=260+r := by dsimp only [r];omega
  rw [←pow_add,b,a,pow_add (2:ℕ) 403 _,pow_add (3:ℕ) 260 _]
  exact Nat.mul_le_mul (by decide +kernel) (half_scale r)

private theorem source_exponent (d : ℕ) (deep : 244≤d) : 37+d=63+(d-26) := by omega

set_option maxHeartbeats 1000000 in
theorem source_coordinates {B C d w : ℕ} (deep : 244≤d) (wp : 0<w)
    (mass : B+6=2^d*w) (inc : 2^26*(B+6) ≡ 2264237915113009 [MOD 3^32])
    (price : 3^24*C+3009986450758=2^38*(B+6)) :
    ∃ t, C=parent row t ∧ Q*(source row t)+P=2^63*(2^(d-26)*w) := by
  have base : 2^52≤B+6 := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ((by decide : 52≤244).trans deep)).trans
    ((Nat.le_mul_of_pos_right _ wp).trans_eq mass.symm)
  have floor : 2264237915113009≤2^26*(B+6) := (by decide +kernel : 2264237915113009≤2^26*2^52).trans (Nat.mul_le_mul_left _ base)
  rw [show (3:ℕ)^32=1853020188851841 by decide +kernel] at inc
  obtain ⟨t,placement⟩:=(Nat.modEq_iff_exists_eq_add floor).mp inc.symm
  rw [show (2:ℕ)^26=67108864 by decide +kernel] at placement
  rw [show (3:ℕ)^24=282429536481 by decide +kernel,show (2:ℕ)^38=274877906944 by decide +kernel] at price
  have form : C=parent row t := by
    change C=32837626+26873856*t
    linarith only [placement,price]
  refine ⟨t,form,?_⟩
  have sourceEq : Q*(source row t)+P=2^37*(B+6) := by
    rw [show (2:ℕ)^37=137438953472 by decide +kernel]
    change 7625597484987*(608103+497664*t)+10542738392771=137438953472*(B+6)
    linarith only [placement]
  calc _ = 2^37*(2^d*w) := sourceEq.trans (by rw [mass])
       _ = 2^(37+d)*w := by rw [pow_add];ring
       _ = _ := by rw [source_exponent d deep,pow_add (2:ℕ) 63 (d-26)];ring

/-- On the full cone of cofactors the candidate passes the original paper test. -/
theorem child_survives {B C d w : ℕ} (deep : 244≤d) (wp : 0<w)
    (mass : B+6=2^d*w) (budget : w≤2^(d/2))
    (inc : 2^26*(B+6) ≡ 2264237915113009 [MOD 3^32])
    (price : 3^24*C+3009986450758=2^38*(B+6)) : S C := by
  obtain ⟨t,rfl,form⟩:=source_coordinates deep wp mass inc price
  apply sparse_of_request row_mem (by decide) (by change (32837626+26873856*t)%144=10;omega)
  exact source_survives (by change 0<608103+497664*t;omega) form budget (reserve deep)

/-- A 3-adic progression in the original exponent parameter. -/
def index (k : ℕ) := 1189374988268+2541865828329*k
def depth (k : ℕ) := 244+486*index k

private theorem residue :
    2^578036244298518 ≡ 2264237915113009 [MOD 1853020188851841] ∧
    2^1235346792567894 ≡ 1 [MOD 1853020188851841] := by
  simp only [Nat.ModEq,←Mathlib.Tactic.Primality.powMod_def]
  decide +kernel

theorem pure_incidence (k : ℕ) :
    2^26*2^(depth k) ≡ 2264237915113009 [MOD 3^32] := by
  have form : 26+depth k=578036244298518+1235346792567894*k := by dsimp only [depth,index];omega
  rw [←pow_add,form,show (3:ℕ)^32=1853020188851841 by decide +kernel]
  simpa only [one_pow,Nat.mul_one,←pow_mul,←pow_add] using residue.1.mul (residue.2.pow k)

#print axioms source_survives
#print axioms child_survives
#print axioms pure_incidence
end CollatzConjecture.OriginalSignedWallChildSurvival
