import Collatz.Ledger.TriplingRationalFiveCycle
import Collatz.Community.Ledger.TriplingProfile214UniformCofactor
import Collatz.Community.Ledger.TowerForkConstantCase
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Collatz.Community.Ledger.NativeThreeTowerPayments
import Collatz.Community.Ledger.RankedThreeGapWindow
/-!
# Delayed ordinary mergers at every original tower grade

The adjacent comparisons of PhysicalBinaryRank have genuinely delayed
ordinary mergers in every sufficiently large sparse or native Three
window, including grades zero and one. The gap-three comparisons in
RankedThreeGapWindow have the same property at all their interior grades.
Each witness is unmarked and charged at the unchanged original index.
Every fixed odd ternary unit also supports arbitrarily high grades with
arbitrarily delayed ordinary mergers on all three native rows.

The two signed 10-step cycles are those used in the Profile214 construction
FailedCofactorDistinctCycleMerger. The exact rational lift comes from
TriplingRationalFiveCycle. The nonfree phase and original price accounting
use TriplingProfile214UniformCofactor, NativeThreeTowerPayments, and
PhysicalBinaryRank. Both global window conditions remain open.
-/

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function

def anchorDenominator : ℕ := 22891329
def exitModulus : ℕ := 38109184
def exitResidue : ℕ := 19947876

private def sx : ℤ := -25067841
private def sy : ℤ := -57715521
private def cx : ℤ := -91270071
private def cy : ℤ := -76271625
private abbrev T := shortcutRationalNumeratorStep (anchorDenominator:ℤ)
private abbrev odds := shortcutRationalOddCount (anchorDenominator:ℤ)

private theorem odds_add_forward (D z : ℤ) (k l : ℕ) :
    shortcutRationalOddCount D (k+l) z = shortcutRationalOddCount D k z +
      shortcutRationalOddCount D l ((shortcutRationalNumeratorStep D)^[k] z) := by
  induction k generalizing z with
  | zero => simp [shortcutRationalOddCount]
  | succ k ih =>
    rw [Nat.succ_add,shortcutRationalOddCount,shortcutRationalOddCount,
      iterate_succ_apply,ih]
    omega

private theorem odds_add (j k : ℕ) (z : ℤ) :
    odds (j+k) z = odds k z+odds j (T^[k] z) := by
  rw [Nat.add_comm j k]
  exact odds_add_forward _ z k j

private theorem cycles (z : ℤ) (phase : z=cx ∨ z=cy) (h : ℕ) :
    T^[10*h] z=z ∧ odds (10*h) z=7*h := by
  have lap : T^[10] z=z ∧ odds 10 z=7 := by
    rcases phase with rfl | rfl <;> decide
  induction h with
  | zero => simp [shortcutRationalOddCount]
  | succ h ih =>
    rw [show 10*(h+1)=10*h+10 by omega,iterate_add_apply,odds_add,lap.1,lap.2,ih.1,ih.2]
    exact ⟨rfl,by omega⟩

private theorem phase_of_input {q h a : ℕ} (qp : 0< q)
    (lift : anchorDenominator*q+4251=2^(33+10*h)*a) :
    (anchorDenominator:ℤ)*((512*q-1:ℕ):ℤ)=sx+2^(42+10*h)*(a:ℤ) ∧
      (anchorDenominator:ℤ)*((8192*q-1:ℕ):ℤ)=sy+2^(46+10*h)*(a:ℤ) := by
  have e : (anchorDenominator:ℤ)*(q:ℤ)+4251=2^(33+10*h)*(a:ℤ) := by exact_mod_cast lift
  constructor
  · rw [Nat.cast_sub (by omega : 1 ≤ 512*q)]
    push_cast
    rw [show 42+10*h=9+(33+10*h) by omega,pow_add,mul_assoc,←e]
    unfold anchorDenominator sx
    ring
  · rw [Nat.cast_sub (by omega : 1 ≤ 8192*q)]
    push_cast
    rw [show 46+10*h=13+(33+10*h) by omega,pow_add,mul_assoc,←e]
    unfold anchorDenominator sy
    ring

set_option maxRecDepth 4096 in
private theorem lifted_pair {q h a : ℕ} (qp : 0< q) (lift : anchorDenominator*q+4251=2^(33+10*h)*a) :
    1163*shortcutStep^[42+10*h] (512*q-1)+4637=3^23*(3^(7*h)*a) ∧
      1163*shortcutStep^[46+10*h] (8192*q-1)+3875=3^21*(3^(7*h)*a) := by
  obtain ⟨lx,ly⟩ := phase_of_input qp lift
  obtain ⟨left,left_odds⟩ := cycles cx (Or.inl rfl) h
  obtain ⟨right,right_odds⟩ := cycles cy (Or.inr rfl) h
  have lstart : T^[42] sx=cx ∧ odds 42 sx=32 := by decide +kernel
  have rstart : T^[46] sy=cy ∧ odds 46 sy=30 := by decide +kernel
  have x := shortcutRational_lift_numerator (D:=(anchorDenominator:ℤ)) (H:=0) (by decide)
    (by simpa only [add_zero] using lx)
    (show T^[42+10*h] sx=cx by
      rw [Nat.add_comm,iterate_add_apply,lstart.1,left])
    (show odds (42+10*h) sx=32+7*h by
      rw [Nat.add_comm,odds_add,lstart.1,lstart.2,left_odds])
  have y := shortcutRational_lift_numerator (D:=(anchorDenominator:ℤ)) (H:=0) (by decide)
    (by simpa only [add_zero] using ly)
    (show T^[46+10*h] sy=cy by
      rw [Nat.add_comm,iterate_add_apply,rstart.1,right])
    (show odds (46+10*h) sy=30+7*h by
      rw [Nat.add_comm,odds_add,rstart.1,rstart.2,right_odds])
  simp only [pow_zero,one_mul,pow_add] at x y
  dsimp only [anchorDenominator,cx,cy] at x y
  norm_num at x y
  have lo : (1163:ℤ)*(shortcutStep^[42+10*h] (512*q-1):ℤ)+4637 =
      3^23*(3^(7*h)*(a:ℤ)) := by norm_num; nlinarith only [x]
  have hi : (1163:ℤ)*(shortcutStep^[46+10*h] (8192*q-1):ℤ)+3875 =
      3^21*(3^(7*h)*(a:ℤ)) := by norm_num; nlinarith only [y]
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

/-- The paired cycle and exit replay works at every positive cofactor
with the specified integral lift and exit residue. -/
theorem merge_of_lift {q h a : ℕ} (qp : 0< q)
    (lift : anchorDenominator*q+4251=2^(33+10*h)*a)
    (residue : 3^(7*h)*a ≡ exitResidue [MOD exitModulus]) :
    shortcutStep^[57+10*h] (512*q-1)=shortcutStep^[61+10*h] (8192*q-1) := by
  let b := 3^(7*h)*a
  let k := b/exitModulus
  have bmod : b%exitModulus=exitResidue := by
    change b%exitModulus=exitResidue%exitModulus at residue
    simpa only [show exitResidue%exitModulus=exitResidue by decide] using residue
  have euclid := Nat.mod_add_div b exitModulus
  rw [bmod] at euclid
  have bform : b=exitResidue+exitModulus*k := euclid.symm
  obtain ⟨left,right⟩ := lifted_pair qp lift
  change 1163*shortcutStep^[42+10*h] (512*q-1)+4637=3^23*b at left
  change 1163*shortcutStep^[46+10*h] (8192*q-1)+3875=3^21*b at right
  rw [bform] at left right
  unfold exitResidue exitModulus at left right
  norm_num at left right
  have L : shortcutStep^[42+10*h] (512*q-1)=1614751898097005+2^15*(3^23*k) := by
    norm_num
    omega
  have R : shortcutStep^[46+10*h] (8192*q-1)=179416877566331+2^15*(3^21*k) := by
    norm_num
    omega
  have leftExit : shortcutStep^[57+10*h] (512*q-1) =
      shortcutStep^[15] (shortcutStep^[42+10*h] (512*q-1)) := by
    simpa only [show 15+(42+10*h)=57+10*h by omega] using
      (iterate_add_apply shortcutStep 15 (42+10*h) (512*q-1))
  have rightExit : shortcutStep^[61+10*h] (8192*q-1) =
      shortcutStep^[15] (shortcutStep^[46+10*h] (8192*q-1)) := by
    simpa only [show 15+(46+10*h)=61+10*h by omega] using
      (iterate_add_apply shortcutStep 15 (46+10*h) (8192*q-1))
  rw [leftExit,rightExit,L,R,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 1614751898097005=107771679722234 by decide,
    show shortcutStep^[15] 179416877566331=107771679722234 by decide,
    show shortcutSlope 15 1614751898097005=2187 by decide,
    show shortcutSlope 15 179416877566331=19683 by decide]
  ring


private theorem linear_residue {m A B R : ℕ} (mp : 0< m) (cop : A.Coprime m) :
    ∃ r< m, A*r+B ≡ R [MOD m] := by
  let k := m.totient-1
  let I := A^k
  let b := m-B%m
  let r := (I*(b+R))%m
  have kt : k+1=m.totient := by have := Nat.totient_pos.mpr mp; dsimp [k]; omega
  have inv : A*I ≡ 1 [MOD m] := by
    dsimp only [I]
    rw [←pow_succ',kt]
    exact Nat.ModEq.pow_totient cop
  have zero : b+B ≡ 0 [MOD m] := by
    have bm : b+B%m=m := by have := Nat.mod_lt B mp; dsimp [b]; omega
    have bridge := (Nat.mod_modEq B m).symm.add_left b
    rw [bm] at bridge
    exact bridge.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m))
  have step : A*r ≡ b+R [MOD m] := by
    have h := (Nat.mod_modEq (I*(b+R)) m).mul_left A
    rw [←mul_assoc] at h
    simpa only [one_mul] using h.trans (inv.mul_right (b+R))
  have final := step.add_right B
  rw [show b+R+B=b+B+R by omega] at final
  refine ⟨r,Nat.mod_lt _ mp,?_⟩
  simpa only [zero_add] using final.trans (zero.add_right R)

private theorem exit_of_integral_lift {q h a : ℕ}
    (lift : anchorDenominator*q+4251=2^(33+10*h)*a)
    (dyadic : 3^(7*h)*a ≡ exitResidue [MOD 32768]) : 3^(7*h)*a ≡ exitResidue [MOD exitModulus] := by
  have step : (2:ℕ)^10 ≡ 3^7 [MOD 1163] := by decide
  have cycle : (2:ℕ)^(10*h) ≡ 3^(7*h) [MOD 1163] := by
    rw [pow_mul,pow_mul]
    exact step.pow h
  have equiv : (2:ℕ)^(33+10*h)*a ≡ 2^33*exitResidue [MOD 1163] := by
    rw [←lift]
    have zero : anchorDenominator*q ≡ 0 [MOD 1163] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide : 1163∣anchorDenominator) _)
    simpa only [zero_add] using
      (zero.add_right 4251).trans (by decide : 4251 ≡ 2^33*exitResidue [MOD 1163])
  have shifted : (2:ℕ)^33*(3^(7*h)*a) ≡ 2^33*exitResidue [MOD 1163] := by
    rw [pow_add,mul_assoc] at equiv
    exact ((cycle.mul_right a).mul_left (2^33)).symm.trans equiv
  have oddMod : 3^(7*h)*a ≡ exitResidue [MOD 1163] := by
    have canc := Nat.ModEq.cancel_left_div_gcd (by decide : 0< 1163) shifted
    simpa only [show Nat.gcd 1163 (2^33)=1 by decide, Nat.div_one] using canc
  have join := Nat.mod_lcm oddMod dyadic
  simpa only [show Nat.lcm 1163 32768=exitModulus by decide] using join

/-- At any grade offset and lap count, a full cofactor progression
survives both the dyadic exit congruence and the ternary-unit test. -/
theorem cofactor_progression (d h : ℕ) :
    ∃ w₀ < 3*2^(48+10*h), ∀ k : ℕ, let w := w₀+(3*2^(48+10*h))*k
      0< w ∧ Odd w ∧ w%3=1 ∧ (3^d*w)%4=1 ∧
        ∃ a, anchorDenominator*(3^d*w)+4251=2^(33+10*h)*a ∧ 3^(7*h)*a ≡ exitResidue [MOD exitModulus] := by
  let n := 33+10*h
  let m := 2^(48+10*h)
  let G := 3^(7*h)
  have mp : 0< m := by dsimp [m]; positivity
  have pow2 : m=2^n*32768 := by
    dsimp [m,n]
    rw [show 48+10*h=(33+10*h)+15 by omega,pow_add]
    rfl
  have gcdG : G.Coprime 2 := (by decide : Nat.Coprime 3 2).pow_left _
  have gcdCoef : (G*anchorDenominator*3^d).Coprime m :=
    ((gcdG.mul_left (by decide : Nat.Coprime anchorDenominator 2)).mul_left
        ((by decide : Nat.Coprime 3 2).pow_left d)).pow_right _
  obtain ⟨r,_,rt⟩ := linear_residue (A:=G*anchorDenominator*3^d) (B:=G*4251) (R:=2^n*exitResidue) mp gcdCoef
  have cop3 : m.Coprime 3 := (by decide : Nat.Coprime 2 3).pow_left _
  let z := Nat.chineseRemainder cop3 r 1
  let w₀ := z.val
  have wlt : w₀< m*3 := Nat.chineseRemainder_lt_mul cop3 r 1 mp.ne' (by decide)
  refine ⟨w₀,by simpa only [m,Nat.mul_comm] using wlt,?_⟩
  intro k
  let w := w₀+(3*m)*k
  change 0< w ∧ Odd w ∧ w%3=1 ∧ (3^d*w)%4=1 ∧ _
  have period : w ≡ w₀ [MOD 3*m] := by
    rw [show w=w₀+k*(3*m) by dsimp [w]; ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl w₀)
  have unit : w%3=1 := (period.of_dvd (dvd_mul_right 3 m)).trans z.prop.2
  have wp : 0< w := by omega
  have rmod : w ≡ r [MOD m] := (period.of_dvd (dvd_mul_left m 3)).trans z.prop.1
  have liftMod : G*(anchorDenominator*(3^d*w)+4251) ≡ 2^n*exitResidue [MOD m] := by
    simpa only [show G*(anchorDenominator*(3^d*w)+4251)=(G*anchorDenominator*3^d)*w+G*4251 by ring] using
      ((rmod.mul_left (G*anchorDenominator*3^d)).add_right (G*4251)).trans rt
  have div : 2^n ∣ G*(anchorDenominator*(3^d*w)+4251) :=
    (liftMod.dvd_iff (pow2 ▸ dvd_mul_right (2^n) 32768)).mpr (dvd_mul_right _ _)
  obtain ⟨a,eq⟩ := (gcdG.pow_right n).symm.dvd_of_dvd_mul_left div
  have dymod : G*a ≡ exitResidue [MOD 32768] := by
    rw [eq,pow2,show G*(2^n*a)=2^n*(G*a) by ring] at liftMod
    exact Nat.ModEq.mul_left_cancel' (by positivity) liftMod
  have q4 : (3^d*w)%4=1 := by
    have fq : 4 ∣ (2:ℕ)^n := pow_dvd_pow 2 (show 2≤ n by dsimp [n]; omega)
    have hz : (anchorDenominator*(3^d*w)+4251)%4=0 := Nat.mod_eq_zero_of_dvd
      (eq ▸ dvd_mul_of_dvd_left fq a)
    rw [Nat.add_mod,Nat.mul_mod, show anchorDenominator%4=1 by decide,show (4251:ℕ)%4=3 by decide] at hz
    omega
  have odd : Odd w := by
    have product : 3^d*w ≡ 1 [MOD 2] := by change (3^d*w)%2=1%2; omega
    have o : (3:ℕ)^d ≡ 1 [MOD 2] := by
      simpa only [one_pow] using (show 3 ≡ 1 [MOD 2] by decide).pow d
    apply Nat.odd_iff.mpr
    change w ≡ 1 [MOD 2]
    simpa only [one_mul] using (o.mul_right w).symm.trans product
  exact ⟨wp,odd,unit,q4,a,eq,exit_of_integral_lift eq dymod⟩

/-- The ordinary exit joins tower indices at grades `d+10` and
`d+13`, using the same clock on the two physical tower values. -/
theorem gap_three_merge {d h w a : ℕ} (wp : 0< w) (phase : (3^d*w)%4=1)
    (lift : anchorDenominator*(3^d*w)+4251=2^(33+10*h)*a)
    (residue : 3^(7*h)*a ≡ exitResidue [MOD exitModulus]) :
    shortcutStep^[48+10*h] (3^(d+10)*w-1) =
      shortcutStep^[48+10*h] (3^(d+13)*w-1) := by
  let q := 3^d*w
  have qp : 0< q := by dsimp [q]; positivity
  have meet := merge_of_lift qp lift residue
  have left := TowerForkConstantCase.odd_shift 9 q qp
  have right := TowerForkConstantCase.odd_shift 13 q qp
  rw [show 57+10*h=(48+10*h)+9 by omega,
    show 61+10*h=(48+10*h)+13 by omega,
    iterate_add_apply shortcutStep (48+10*h) 9,iterate_add_apply shortcutStep (48+10*h) 13,
    show 512*q-1=2^9*q-1 from rfl,show 8192*q-1=2^13*q-1 from rfl,left,right] at meet
  have near : (3^9*q)%4=3 := by
    change (3^9*(3^d*w))%4=3
    rw [Nat.mul_mod,phase]
    decide
  have p : 0 < 3^9*q := by positivity
  have e : 3^10*q-1=3*(3^9*q-1)+2 := by
    rw [show (3:ℕ)^10=3*3^9 from rfl]
    omega
  have free := TriplingProfile214UniformCofactor.crest_meeting (3^9*q-1) (by omega)
  rw [←e] at free
  have shifted := congrArg (fun x => shortcutStep^[46+10*h] x) free
  rw [←iterate_add_apply,←iterate_add_apply,
    show 46+10*h+2=48+10*h by omega] at shifted
  have z := shifted.symm.trans meet
  simpa only [q,pow_add,Nat.mul_assoc,Nat.mul_left_comm] using z

#print axioms merge_of_lift
#print axioms cofactor_progression
#print axioms gap_three_merge

end CollatzConjecture.UniversalDistinctTowerMerger

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function

open PhysicalBinaryRank (EarlierSparse threeDen threeCap threeCovered)
open private profile_of_double from Collatz.Community.Ledger.PhysicalBinaryRank
open private ceiling_floor from Collatz.Community.Ledger.NativeThreeTowerPayments
open NativeThreeTowerPayments (ceiling affordable_iff)

/-- Move a cofactor along a complete arithmetic progression into the
upper half of the stated physical wallet. -/
theorem place_progression {s U L r : ℕ} (lp : 0 < L) (small : r < L)
    (room : 4*(2^s*L) ≤ U) : ∃ k, U/2 < 2^s*(r+L*k) ∧ 2^s*(r+L*k) ≤ U := by
  let per := 2^s*L
  let k := U/2/per
  have pos : 0 < per := by dsimp [per];positivity
  have rem := Nat.mod_lt (U/2) pos
  have euclid : U/2%per+k*per=U/2 := by
    simpa only [k,Nat.mul_comm] using Nat.mod_add_div (U/2) per
  have off : 2^s*r < per := Nat.mul_lt_mul_of_pos_left small (by positivity)
  have moved : 2^s*(r+L*(k+1))=2^s*r+k*per+per := by dsimp [per];ring
  change 4*per ≤ U at room
  exact ⟨k+1,by omega,by omega⟩

private theorem sparse_uncovered {s w B : ℕ} (gs : 1 ≤ s) (lo : B/4 < 2^s*w) :
    ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w)) := by
  rintro (cheap|earlier)
  · omega
  · have prof := profile_of_double earlier.1
    obtain ⟨v,hv⟩ := (show 2 ∣ 2^s from pow_dvd_pow 2 gs)
    rw [hv,mul_assoc] at prof
    omega

end CollatzConjecture.UniversalDistinctTowerMerger

namespace CollatzConjecture.DistinctTowerPhaseSeparation
open Function

private abbrev F := shortcutRationalNumeratorStep (1163:ℤ)

private theorem stays {l : List ℤ} {z : ℤ} (start : z ∈ l)
    (closed : l.all (fun a => decide (F a ∈ l)) = true) (k : ℕ) : F^[k] z ∈ l := by
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [iterate_succ_apply']
    exact of_decide_eq_true ((List.all_eq_true.mp closed) _ ih)

private theorem finite_separation {l r : List ℤ} {z y : ℤ}
    (lp : z ∈ l) (rp : y ∈ r)
    (cl : l.all (fun x => decide (F x ∈ l)) = true)
    (cr : r.all (fun x => decide (F x ∈ r)) = true)
    (sep : l.all (fun x => r.all (fun u => decide (x%512 ≠ u%512))) = true) (i j : ℕ) :
    (F^[i] z)%512 ≠ (F^[j] y)%512 := by
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp sep _ (stays lp cl i)) _ (stays rp cr j))

private theorem residue {x K i v : ℕ} {z : ℤ} (small : i ≤ K)
    (start : 1163*(x:ℤ) = z+2^(K+9)*(v:ℤ)) :
    (1163*(shortcutStep^[i] x : ℤ))%512 = (F^[i] z)%512 := by
  have clock : K+9 = (i+9)+(K-i) := by omega
  have atI : 1163*(x:ℤ) = z+2^(i+9)*((2^(K-i)*v : ℕ):ℤ) := by
    rw [start,clock,pow_add]; push_cast;ring
  have out := shortcutRational_lift_numerator (by decide : (1163:ℤ)%2=1) atI rfl rfl
  change 1163*(shortcutStep^[i] x : ℤ) = F^[i] z + 512 * _ at out
  rw [out]
  omega

private def gapLeft : List ℤ := [-13916, -6958, -3479, -4637, -6374, -3187, -4199, -5717, -7994, -3997, -5414, -2707]
private def gapRight : List ℤ := [-345494, -172747, -258539, -387227, -580259, -869807, -1304129, -1955612, -977806, -488903, -732773, -1098578, -549289, -823352, -411676, -205838, -102919, -153797, -230114, -115057, -172004, -86002, -43001, -63920, -31960, -15980, -7990, -3995, -5411, -7535, -10721, -15500, -7750, -3875, -5231, -7265, -10316, -5158, -2579, -3287, -4349, -5942, -2971]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem gap_separated (i j : ℕ) :
    (F^[i] (-13916))%512 ≠ (F^[j] (-345494))%512 :=
  finite_separation (l:=gapLeft) (r:=gapRight)
    (by decide) (by decide) (by decide) (by decide) (by decide) i j

theorem gap_no_early {x y a b h i j : ℕ}
    (lo : 1163*x+13916 = 2^(33+10*h)*a)
    (hi : 1163*y+345494 = 2^(33+10*h)*b)
    (iBound : i ≤ 24+10*h) (jBound : j ≤ 24+10*h) :
    shortcutStep^[i] x ≠ shortcutStep^[j] y := by
  have l : 1163*(x:ℤ)+13916=2^(33+10*h)*(a:ℤ) := by exact_mod_cast lo
  have r : 1163*(y:ℤ)+345494=2^(33+10*h)*(b:ℤ) := by exact_mod_cast hi
  rw [show 33+10*h=24+10*h+9 by omega] at l r
  have lx := @residue x (24+10*h) i a (-13916) iBound (by omega)
  have ry := @residue y (24+10*h) j b (-345494) jBound (by omega)
  intro meeting
  rw [meeting] at lx
  exact gap_separated i j (lx.symm.trans ry)

private def adjacentLeft : List ℤ := [-69540, -34770, -17385, -25496, -12748, -6374, -3187, -4199, -5717, -7994, -3997, -5414, -2707, -3479, -4637]
private def adjacentRight : List ℤ := [-206294, -103147, -154139, -230627, -345359, -517457, -775604, -387802, -193901, -290270, -145135, -217121, -325100, -162550, -81275, -121331, -181415, -271541, -406730, -203365, -304466, -152233, -227768, -113884, -56942, -28471, -42125, -62606, -31303, -46373, -68978, -34489, -51152, -25576, -12788, -6394, -3197, -4214, -2107, -2579, -3287, -4349, -5942, -2971, -3875, -5231, -7265, -10316, -5158]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem adjacent_separated (i j : ℕ) :
    (F^[i] (-69540))%512 ≠ (F^[j] (-206294))%512 :=
  finite_separation (l:=adjacentLeft) (r:=adjacentRight)
    (by decide) (by decide) (by decide) (by decide) (by decide) i j

theorem adjacent_no_early {x y a b h i j : ℕ}
    (lo : 1163*x+69540 = 2^(44+10*h)*a)
    (hi : 1163*y+206294 = 2^(44+10*h)*b)
    (iBound : i ≤ 35+10*h) (jBound : j ≤ 35+10*h) :
    shortcutStep^[i] x ≠ shortcutStep^[j] y := by
  have l : 1163*(x:ℤ)+69540=2^(44+10*h)*(a:ℤ) := by exact_mod_cast lo
  have r : 1163*(y:ℤ)+206294=2^(44+10*h)*(b:ℤ) := by exact_mod_cast hi
  rw [show 44+10*h=35+10*h+9 by omega] at l r
  have lx := @residue x (35+10*h) i a (-69540) iBound (by omega)
  have ry := @residue y (35+10*h) j b (-206294) jBound (by omega)
  intro meeting
  rw [meeting] at lx
  exact adjacent_separated i j (lx.symm.trans ry)

end CollatzConjecture.DistinctTowerPhaseSeparation


namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function

private abbrev lowStep := shortcutRationalNumeratorStep 1163
private abbrev lowOdds := shortcutRationalOddCount 1163

private theorem lowOdds_add (z : ℤ) (j k : ℕ) :
    lowOdds (j+k) z = lowOdds j z + lowOdds k (lowStep^[j] z) :=
  odds_add_forward 1163 z j k

private theorem direct_cycles (z : ℤ) (phase : z=-4637 ∨ z=-3875) (h : ℕ) :
    lowStep^[10*h] z=z ∧ lowOdds (10*h) z=7*h := by
  have lap : lowStep^[10] z=z ∧ lowOdds 10 z=7 := by
    rcases phase with rfl | rfl <;> decide
  induction h with
  | zero => simp [shortcutRationalOddCount]
  | succ h ih =>
    rw [show 10*(h+1)=10*h+10 by omega,iterate_add_apply,
      Nat.add_comm (10*h) 10,lowOdds_add,lap.1,lap.2,ih.1,ih.2]
    exact ⟨rfl,by omega⟩

private theorem direct_phase {c h a : ℕ} (cp : 0< c)
    (lift : 1163*c+12753=2^(33+10*h)*(3*a)) :
    (1163:ℤ)*((c-1:ℕ):ℤ)=(-13916)+2^(33+10*h)*((3*a:ℕ):ℤ) ∧
      (1163:ℤ)*((27*c-1:ℕ):ℤ)=(-345494)+2^(33+10*h)*((81*a:ℕ):ℤ) := by
  have e : (1163:ℤ)*(c:ℤ)+12753=2^(33+10*h)*(3*(a:ℤ)) := by exact_mod_cast lift
  constructor
  · rw [Nat.cast_sub cp]
    push_cast
    rw [←e]
    ring
  · rw [Nat.cast_sub (by omega : 1≤ 27*c)]
    push_cast
    rw [show (2:ℤ)^(33+10*h)*(81*(a:ℤ)) =
      27*(2^(33+10*h)*(3*(a:ℤ))) by ring,←e]
    ring

set_option maxRecDepth 4096 in
private theorem direct_pair {c h a : ℕ} (cp : 0< c)
    (lift : 1163*c+12753=2^(33+10*h)*(3*a)) :
    1163*shortcutStep^[33+10*h] (c-1)+4637=3^23*(3^(7*h)*a) ∧
      1163*shortcutStep^[33+10*h] (27*c-1)+3875=3^21*(3^(7*h)*a) := by
  obtain ⟨lx,ly⟩ := direct_phase cp lift
  obtain ⟨left,leftOdds⟩ := direct_cycles (-4637) (Or.inl rfl) h
  obtain ⟨right,rightOdds⟩ := direct_cycles (-3875) (Or.inr rfl) h
  have lstart : lowStep^[33] (-13916)=-4637 ∧ lowOdds 33 (-13916)=22 := by decide +kernel
  have rstart : lowStep^[33] (-345494)=-3875 ∧ lowOdds 33 (-345494)=17 := by decide +kernel
  have x := shortcutRational_lift_numerator (D:=1163) (H:=0) (by decide)
    (by simpa only [add_zero] using lx)
    (show lowStep^[33+10*h] (-13916)=-4637 by
      rw [Nat.add_comm,iterate_add_apply,lstart.1,left])
    (show lowOdds (33+10*h) (-13916)=22+7*h by
      rw [lowOdds_add,lstart.1,lstart.2,leftOdds])
  have y := shortcutRational_lift_numerator (D:=1163) (H:=0) (by decide)
    (by simpa only [add_zero] using ly)
    (show lowStep^[33+10*h] (-345494)=-3875 by
      rw [Nat.add_comm,iterate_add_apply,rstart.1,right])
    (show lowOdds (33+10*h) (-345494)=17+7*h by
      rw [lowOdds_add,rstart.1,rstart.2,rightOdds])
  simp only [pow_zero,one_mul,pow_add] at x y
  push_cast at x y
  have lo : (1163:ℤ)*(shortcutStep^[33+10*h] (c-1):ℤ)+4637 =
      3^23*(3^(7*h)*(a:ℤ)) := by norm_num; nlinarith only [x]
  have hi : (1163:ℤ)*(shortcutStep^[33+10*h] (27*c-1):ℤ)+3875 =
      3^21*(3^(7*h)*(a:ℤ)) := by norm_num; nlinarith only [y]
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

/-- The common 15-step exit depends only on the two affine receipts
and the amplitude's exit residue. -/
theorem exit_tail_merge {b x y : ℕ}
    (left : 1163*x+4637=3^23*b) (right : 1163*y+3875=3^21*b)
    (exit : b ≡ exitResidue [MOD exitModulus]) :
    shortcutStep^[15] x=shortcutStep^[15] y := by
  let k := b/exitModulus
  have bmod : b%exitModulus=exitResidue := by
    change b%exitModulus=exitResidue%exitModulus at exit
    simpa only [show exitResidue%exitModulus=exitResidue by decide] using exit
  have euclid := Nat.mod_add_div b exitModulus
  rw [bmod] at euclid
  have bform : b=exitResidue+exitModulus*k := euclid.symm
  rw [bform] at left right
  unfold exitResidue exitModulus at left right
  norm_num at left right
  have L : x=1614751898097005+2^15*(3^23*k) := by
    norm_num
    omega
  have R : y=179416877566331+2^15*(3^21*k) := by
    norm_num
    omega
  rw [L,R,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 1614751898097005=107771679722234 by decide,
    show shortcutStep^[15] 179416877566331=107771679722234 by decide,
    show shortcutSlope 15 1614751898097005=2187 by decide,
    show shortcutSlope 15 179416877566331=19683 by decide]
  ring

/-- The direct signed anchors apply to the actual tower values even
when their crest has fewer than ten factors of three. -/
theorem direct_gap_three_merge {c h a : ℕ} (cp : 0< c)
    (lift : 1163*c+12753=2^(33+10*h)*(3*a))
    (exit : 3^(7*h)*a ≡ exitResidue [MOD exitModulus]) :
    shortcutStep^[48+10*h] (c-1)=shortcutStep^[48+10*h] (27*c-1) := by
  obtain ⟨left,right⟩ := direct_pair cp lift
  rw [show 48+10*h=15+(33+10*h) by omega,
    iterate_add_apply shortcutStep 15 (33+10*h),
    iterate_add_apply shortcutStep 15 (33+10*h)]
  exact exit_tail_merge left right exit

/-- Transferring the previously constructed dyadic cofactor class
preserves the complete exit congruence. A new ternary representative
then supplies the whole period for every positive grade. -/
theorem low_cofactor_progression (d h : ℕ) :
    ∃ w₀< 3*2^(48+10*h), ∀ k : ℕ, let w := w₀+(3*2^(48+10*h))*k
      0< w ∧ Odd w ∧ w%3=1 ∧ (3^(d+1)*w)%4=1 ∧
        ∃ a, 1163*(3^(d+1)*w)+12753=2^(33+10*h)*(3*a) ∧
          3^(7*h)*a ≡ exitResidue [MOD exitModulus] := by
  let n := 33+10*h
  let m := 2^(48+10*h)
  have mp : 0< m := by dsimp [m]; positivity
  have mm : m=2^n*32768 := by
    dsimp [m,n]
    rw [show 48+10*h=(33+10*h)+15 by omega,pow_add]
    rfl
  obtain ⟨r,_,all⟩ := cofactor_progression d h
  obtain ⟨_,_,_,rphase,b,blift,bexit⟩ := all 0
  simp only [mul_zero,add_zero] at rphase blift bexit
  let z := Nat.chineseRemainder ((by decide : Nat.Coprime 2 3).pow_left (48+10*h)) (3^9*r) 1
  let w₀ := z.val
  have wlt : w₀< m*3 := Nat.chineseRemainder_lt_mul _ _ _ mp.ne' (by decide)
  refine ⟨w₀,by simpa only [m,Nat.mul_comm] using wlt,?_⟩
  intro k
  let w := w₀+(3*m)*k
  change 0< w ∧ Odd w ∧ w%3=1 ∧ (3^(d+1)*w)%4=1 ∧ _
  have period : w ≡ w₀ [MOD 3*m] := by
    rw [show w=w₀+k*(3*m) by dsimp [w]; ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl w₀)
  have unit : w%3=1 := (period.of_dvd (dvd_mul_right 3 m)).trans z.prop.2
  have raw : w ≡ 3^9*r [MOD m] := (period.of_dvd (dvd_mul_left m 3)).trans z.prop.1
  have tr : 1163*(3^d*w)+4251 ≡ 2^n*b [MOD 2^n*exitModulus] := by
    have step := ((raw.mul_left (3^d)).mul_left' 1163).add_right 4251
    rw [mm,show 1163*(2^n*32768)=2^n*exitModulus by unfold exitModulus; ring,
      show 1163*(3^d*(3^9*r))+4251=anchorDenominator*(3^d*r)+4251 by
        unfold anchorDenominator; ring,
      blift] at step
    exact step
  have div : 2^n ∣ 1163*(3^d*w)+4251 :=
    (tr.dvd_iff (dvd_mul_right (2^n) exitModulus)).mpr (dvd_mul_right _ _)
  obtain ⟨a,eq⟩ := div
  have ab : a ≡ b [MOD exitModulus] := by
    rw [eq] at tr
    exact Nat.ModEq.mul_left_cancel' (by positivity) tr
  have lift : 1163*(3^(d+1)*w)+12753=2^n*(3*a) := by
    rw [show 1163*(3^(d+1)*w)+12753=3*(1163*(3^d*w)+4251) by rw [pow_succ]; ring,
      eq]
    ring
  have four : 4 ∣ m := pow_dvd_pow 2 (show 2 ≤ 48+10*h by omega)
  have phase : (3^(d+1)*w)%4=1 := by
    change 3^d*r ≡ 1 [MOD 4] at rphase
    change 3^(d+1)*w ≡ 1 [MOD 4]
    have scaled := (raw.of_dvd four).mul_left (3^(d+1))
    rw [show 3^(d+1)*(3^9*r)=3^10*(3^d*r) by rw [pow_succ]; ring] at scaled
    have p : (3:ℕ)^10 ≡ 1 [MOD 4] := by decide
    simpa only [mul_one,one_mul] using scaled.trans (p.mul rphase)
  have odd : Odd w := by
    have product : 3^(d+1)*w ≡ 1 [MOD 2] := by
      change (3^(d+1)*w)%2=1%2
      omega
    have o : (3:ℕ)^(d+1) ≡ 1 [MOD 2] := by
      simpa only [one_pow] using (show 3 ≡ 1 [MOD 2] by decide).pow (d+1)
    apply Nat.odd_iff.mpr
    change w ≡ 1 [MOD 2]
    simpa only [one_mul] using (o.mul_right w).symm.trans product
  exact ⟨by omega,odd,unit,phase,a,lift,(ab.mul_left (3^(7*h))).trans bexit⟩

#print axioms exit_tail_merge
#print axioms direct_gap_three_merge
#print axioms low_cofactor_progression

end CollatzConjecture.UniversalDistinctTowerMerger

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function
open PhysicalBinaryRank (EarlierSparse threeDen threeCap threeCovered)
open NativeThreeTowerPayments (ceiling affordable_iff)
open private ceiling_floor from Collatz.Community.Ledger.NativeThreeTowerPayments

/-- These are genuine delayed mergers of the equal-cofactor gap-three
query. The full rectangles of early clocks on the two arms are disjoint. -/
def DelayedPaid (s h w : ℕ) : Prop :=
  Odd w ∧ w%3=1 ∧ (3^s*w)%4=1 ∧
    (∀ i ≤ 24+10*h, ∀ j ≤ 24+10*h,
      shortcutStep^[i] (3^s*w-1) ≠ shortcutStep^[j] (3^(s+3)*w-1)) ∧
    shortcutStep^[48+10*h] (3^s*w-1)=shortcutStep^[48+10*h] (3^(s+3)*w-1)

theorem paid_gap_of_delayed {s h w : ℕ} (paid : DelayedPaid s h w)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    SameCofactorTowerGap.Gap P s 3 w := by
  obtain ⟨_,_,_,_,meet⟩ := paid
  have a := OneFamilyChainEndToEnd.label_iterate inv (48+10*h) (3^s*w-1)
  rw [meet] at a
  exact a.trans (OneFamilyChainEndToEnd.label_iterate inv (48+10*h) (3^(s+3)*w-1)).symm

theorem delayed_in_window {s h U : ℕ} (grade : 1 ≤ s)
    (large : 4*(2^s*(3*2^(48+10*h))) ≤ U) :
    ∃ w, U/2 < 2^s*w ∧ 2^s*w ≤ U ∧ DelayedPaid s h w := by
  let d := s-1
  have gs : d+1=s := by dsimp [d];omega
  obtain ⟨w₀,bound,all⟩ := low_cofactor_progression d h
  obtain ⟨k,lower,upper⟩ := place_progression (by positivity) bound large
  let w := w₀+3*2^(48+10*h)*k
  obtain ⟨wp,odd,unit,phase,a,lift,exit⟩ := all k
  change 1163*(3^(d+1)*w)+12753=2^(33+10*h)*(3*a) at lift
  change (3^(d+1)*w)%4=1 at phase
  rw [gs] at lift phase
  let c := 3^s*w
  have cp : 0 < c := Nat.mul_pos (Nat.pow_pos (by decide)) wp
  have meet := direct_gap_three_merge cp lift exit
  have arm : 3^(s+3)*w=27*c := by dsimp [c];rw [pow_add];ring
  have low : 1163*(c-1)+13916=2^(33+10*h)*(3*a) := by
    change 1163*c+12753=_ at lift
    omega
  have high : 1163*(27*c-1)+345494=2^(33+10*h)*(81*a) := by
    calc
      _ = 27*(1163*c+12753) := by omega
      _ = _ := by rw [lift];ring
  refine ⟨w,lower,upper,odd,unit,phase,?_,?_⟩
  · intro i hi j hj
    rw [arm]
    exact DistinctTowerPhaseSeparation.gap_no_early low high hi hj
  · rw [arm]
    exact meet

/-- An originally unmarked sparse query in every sufficiently large
budget at any positive grade and any chosen lap count. -/
theorem sparse_delayed_gap {s h B : ℕ} (grade : 1 ≤ s)
    (large : 4*(2^s*(3*2^(48+10*h))) ≤ B/2) :
    ∃ w, B/4 < 2^s*w ∧ 2*(2^s*w) ≤ B ∧
      ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w)) ∧ DelayedPaid s h w := by
  obtain ⟨w,lo,hi,pay⟩ := delayed_in_window grade large
  have high : B/4 < 2^s*w := by omega
  exact ⟨w,high,by omega,sparse_uncovered (by omega) high,pay⟩

/-- The same input-dependent physical merger fits all three original
native budgets, outside their earlier direct coverage. -/
theorem three_delayed_gap {s h B : ℕ} (grade : 1 ≤ s)
    (large : 4*(2^s*(3*2^(48+10*h))) ≤ ceiling B) :
    ∃ w, ceiling B/2 < 2^s*w ∧ threeDen B*(2^s*w) ≤ threeCap B ∧
      ¬threeCovered B (2^s*w) ∧ DelayedPaid s h w := by
  obtain ⟨w,lo,hi,pay⟩ := delayed_in_window grade large
  have floor := ceiling_floor B
  have fresh : ¬threeCovered B (2^s*w) := by unfold threeCovered;omega
  exact ⟨w,lo,affordable_iff.mpr hi,fresh,pay⟩

#print axioms delayed_in_window
#print axioms sparse_delayed_gap
#print axioms three_delayed_gap

end CollatzConjecture.UniversalDistinctTowerMerger

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function

private theorem adjacent_exit_congruence {c h a : ℕ}
    (lift : 1163*c+68377=2^(44+10*h)*a)
    (dyadic : 3^(5+7*h)*a ≡ exitResidue [MOD 32768]) :
    3^(5+7*h)*a ≡ exitResidue [MOD exitModulus] := by
  have step : (2:ℕ)^10 ≡ 3^7 [MOD 1163] := by decide
  have cycle : (2:ℕ)^(10*h) ≡ 3^(7*h) [MOD 1163] := by
    rw [pow_mul,pow_mul]
    exact step.pow h
  have input : (2:ℕ)^(44+10*h)*a ≡ 68377 [MOD 1163] := by
    rw [←lift]
    change (1163*c+68377)%1163=68377%1163
    rw [Nat.mul_add_mod_self_left]
  have compat : (3:ℕ)^5*68377 ≡ 2^44*exitResidue [MOD 1163] := by decide
  have shifted : 2^44*(3^(5+7*h)*a) ≡ 2^44*exitResidue [MOD 1163] := calc
    _ = (2:ℕ)^44*(3^(7*h)*a)*3^5 := by rw [pow_add];ring
    _ ≡ 2^44*(2^(10*h)*a)*3^5 [MOD 1163] :=
      ((cycle.symm.mul_right a).mul_left (2^44)).mul_right (3^5)
    _ = 2^(44+10*h)*a*3^5 := by rw [pow_add];ring
    _ ≡ 68377*3^5 [MOD 1163] := input.mul_right (3^5)
    _ = 3^5*68377 := Nat.mul_comm _ _
    _ ≡ _ [MOD 1163] := compat
  have oddMod : 3^(5+7*h)*a ≡ exitResidue [MOD 1163] :=
    Nat.ModEq.cancel_left_of_coprime (by decide) shifted
  have merged := Nat.mod_lcm oddMod dyadic
  simpa only [show Nat.lcm 1163 32768=exitModulus by decide] using merged

set_option maxRecDepth 10000 in
private theorem adjacent_pair {c h a : ℕ} (cp : 0< c)
    (lift : 1163*c+68377=2^(44+10*h)*a) :
    1163*shortcutStep^[44+10*h] (c-1)+4637=3^23*(3^(5+7*h)*a) ∧
      1163*shortcutStep^[44+10*h] (3*c-1)+3875=3^21*(3^(5+7*h)*a) := by
  have lin : (1163:ℤ)*(c:ℤ)+68377=2^(44+10*h)*(a:ℤ) := by exact_mod_cast lift
  have lx : (1163:ℤ)*((c-1:ℕ):ℤ)=(-69540)+2^(44+10*h)*(a:ℤ) := by
    rw [Nat.cast_sub cp,←lin]
    push_cast
    ring
  have ly : (1163:ℤ)*((3*c-1:ℕ):ℤ)=(-206294)+2^(44+10*h)*((3*a:ℕ):ℤ) := by
    rw [Nat.cast_sub (by omega : 1≤ 3*c)]
    push_cast
    rw [show (2:ℤ)^(44+10*h)*(3*(a:ℤ)) = 3*(2^(44+10*h)*(a:ℤ)) by ring,←lin]
    ring
  have lstart : lowStep^[44] (-69540)=-4637 ∧ lowOdds 44 (-69540)=28 := by decide +kernel
  have rstart : lowStep^[44] (-206294)=-3875 ∧ lowOdds 44 (-206294)=25 := by decide +kernel
  obtain ⟨left,leftOdds⟩ := direct_cycles (-4637) (Or.inl rfl) h
  obtain ⟨right,rightOdds⟩ := direct_cycles (-3875) (Or.inr rfl) h
  have x := shortcutRational_lift_numerator (D:=1163) (H:=0) (by decide)
    (by simpa only [add_zero] using lx)
    (show lowStep^[44+10*h] (-69540)=-4637 by
      rw [Nat.add_comm,iterate_add_apply,lstart.1,left])
    (show lowOdds (44+10*h) (-69540)=28+7*h by
      rw [lowOdds_add,lstart.1,lstart.2,leftOdds])
  have y := shortcutRational_lift_numerator (D:=1163) (H:=0) (by decide)
    (by simpa only [add_zero] using ly)
    (show lowStep^[44+10*h] (-206294)=-3875 by
      rw [Nat.add_comm,iterate_add_apply,rstart.1,right])
    (show lowOdds (44+10*h) (-206294)=25+7*h by
      rw [lowOdds_add,rstart.1,rstart.2,rightOdds])
  simp only [pow_zero,one_mul] at x y
  push_cast at y
  have receiptL : (3:ℤ)^(28+7*h)*(a:ℤ)=3^23*(3^(5+7*h)*(a:ℤ)) := by
    rw [show 28+7*h=23+(5+7*h) by omega,pow_add]
    ring
  have receiptR : (3:ℤ)^(25+7*h)*(3*(a:ℤ))=3^21*(3^(5+7*h)*(a:ℤ)) := by
    rw [show 25+7*h=20+(5+7*h) by omega,pow_add]
    ring
  rw [receiptL] at x
  rw [receiptR] at y
  have lo : (1163:ℤ)*(shortcutStep^[44+10*h] (c-1):ℤ)+4637=3^23*(3^(5+7*h)*(a:ℤ)) := by
    omega
  have hi : (1163:ℤ)*(shortcutStep^[44+10*h] (3*c-1):ℤ)+3875=3^21*(3^(5+7*h)*(a:ℤ)) := by
    omega
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

/-- The signed adjacent starts share the same ordinary tail as the two
established phases, now at one common physical clock. -/
theorem adjacent_merge {c h a : ℕ} (cp : 0< c)
    (lift : 1163*c+68377=2^(44+10*h)*a)
    (exit : 3^(5+7*h)*a ≡ exitResidue [MOD exitModulus]) :
    shortcutStep^[59+10*h] (c-1)=shortcutStep^[59+10*h] (3*c-1) := by
  obtain ⟨left,right⟩ := adjacent_pair cp lift
  rw [show 59+10*h=15+(44+10*h) by omega,
    iterate_add_apply shortcutStep 15 (44+10*h),
    iterate_add_apply shortcutStep 15 (44+10*h)]
  exact exit_tail_merge left right exit

/-- At each actual tower grade and every lap count there is a full period
of odd ternary-unit nonfree cofactors with the synchronized ordinary exit.
The integral lift records exactly the precision for the two signed phases. -/
theorem adjacent_tower_progression (s h : ℕ) :
    ∃ w₀< 3*2^(59+10*h), ∀ k : ℕ, let w := w₀+(3*2^(59+10*h))*k
      0< w ∧ Odd w ∧ w%3=1 ∧ (3^s*w)%4=1 ∧
        ∃ a, 1163*(3^(s+2)*w)+68377=2^(44+10*h)*a ∧
          3^(5+7*h)*a ≡ exitResidue [MOD exitModulus] ∧
          shortcutStep^[59+10*h] (3^(s+2)*w-1)=shortcutStep^[59+10*h] (3^(s+3)*w-1) := by
  let n := 44+10*h
  let m := 2^(59+10*h)
  let G := 3^(5+7*h)
  have mp : 0< m := by dsimp [m];positivity
  have pow2 : m=2^n*32768 := by
    dsimp [m,n]
    rw [show 59+10*h=(44+10*h)+15 by omega,pow_add]
    rfl
  have gcdG : G.Coprime 2 := (by decide : Nat.Coprime 3 2).pow_left _
  have gcdCoef : (G*1163*3^(s+2)).Coprime m :=
    ((gcdG.mul_left (by decide : Nat.Coprime 1163 2)).mul_left
        ((by decide : Nat.Coprime 3 2).pow_left (s+2))).pow_right _
  obtain ⟨r,_,rt⟩ := linear_residue (A:=G*1163*3^(s+2)) (B:=G*68377)
    (R:=2^n*exitResidue) mp gcdCoef
  have cop3 : m.Coprime 3 := (by decide : Nat.Coprime 2 3).pow_left _
  let z := Nat.chineseRemainder cop3 r 1
  let w₀ := z.val
  have wlt : w₀< m*3 := Nat.chineseRemainder_lt_mul cop3 r 1 mp.ne' (by decide)
  refine ⟨w₀,by simpa only [m,Nat.mul_comm] using wlt,?_⟩
  intro k
  let w := w₀+(3*m)*k
  let c := 3^(s+2)*w
  change 0< w ∧ Odd w ∧ w%3=1 ∧ (3^s*w)%4=1 ∧ _
  have period : w ≡ w₀ [MOD 3*m] := by
    rw [show w=w₀+k*(3*m) by dsimp [w];ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl w₀)
  have unit : w%3=1 := (period.of_dvd (dvd_mul_right 3 m)).trans z.prop.2
  have wp : 0< w := by omega
  have cp : 0< c := by dsimp [c];positivity
  have rmod : w ≡ r [MOD m] := (period.of_dvd (dvd_mul_left m 3)).trans z.prop.1
  have liftMod : G*(1163*c+68377) ≡ 2^n*exitResidue [MOD m] := by
    simpa only [show G*(1163*c+68377)=(G*1163*3^(s+2))*w+G*68377 by dsimp [c];ring] using
      ((rmod.mul_left (G*1163*3^(s+2))).add_right (G*68377)).trans rt
  have div : 2^n ∣ G*(1163*c+68377) :=
    (liftMod.dvd_iff (pow2 ▸ dvd_mul_right (2^n) 32768)).mpr (dvd_mul_right _ _)
  obtain ⟨a,eq⟩ := (gcdG.pow_right n).symm.dvd_of_dvd_mul_left div
  have dymod : G*a ≡ exitResidue [MOD 32768] := by
    rw [eq,pow2,show G*(2^n*a)=2^n*(G*a) by ring] at liftMod
    exact Nat.ModEq.mul_left_cancel' (by positivity) liftMod
  have c4 : c%4=1 := by
    have fq : 4 ∣ (2:ℕ)^n := pow_dvd_pow 2 (show 2≤ n by dsimp [n];omega)
    have hz : (1163*c+68377)%4=0 := Nat.mod_eq_zero_of_dvd (eq ▸ dvd_mul_of_dvd_left fq a)
    rw [Nat.add_mod,Nat.mul_mod,show (1163:ℕ)%4=3 by decide,show (68377:ℕ)%4=1 by decide] at hz
    omega
  have near : (3^s*w)%4=1 := by
    have same : c=9*(3^s*w) := by dsimp [c];rw [pow_add];ring
    rw [same,Nat.mul_mod,show (9:ℕ)%4=1 by decide,one_mul,Nat.mod_mod] at c4
    exact c4
  have odd : Odd w := by
    have product : 3^s*w ≡ 1 [MOD 2] := by change (3^s*w)%2=1%2;omega
    have o : (3:ℕ)^s ≡ 1 [MOD 2] := by
      simpa only [one_pow] using (show 3 ≡ 1 [MOD 2] by decide).pow s
    apply Nat.odd_iff.mpr
    change w ≡ 1 [MOD 2]
    simpa only [one_mul] using (o.mul_right w).symm.trans product
  have exit := adjacent_exit_congruence (h:=h) eq dymod
  have merge := adjacent_merge (h:=h) cp eq exit
  have upper : 3*c=3^(s+3)*w := by
    dsimp [c]
    rw [show s+3=(s+2)+1 by omega,pow_succ]
    ring
  rw [upper] at merge
  exact ⟨wp,odd,unit,near,a,eq,exit,merge⟩

#print axioms adjacent_merge
#print axioms adjacent_tower_progression
end CollatzConjecture.UniversalDistinctTowerMerger

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function
open PhysicalBinaryRank (Tower EarlierSparse threeDen threeCap threeCovered)
open NativeThreeTowerPayments (ceiling affordable_iff)
open private ceiling_floor from Collatz.Community.Ledger.NativeThreeTowerPayments
open private profile_of_double from Collatz.Community.Ledger.PhysicalBinaryRank

/-- A delayed merger of the actual original adjacent T. The residue
of the lower start also excludes every fixed-point alignment of depth
two or greater. -/
def AdjacentPaid (s h w : ℕ) : Prop :=
  Odd w ∧ w%3=1 ∧ (3^s*w)%4=1 ∧ (3^(s+2)*w-1)%8=4 ∧
    (∀ i ≤ 35+10*h, ∀ j ≤ 35+10*h,
      shortcutStep^[i] (3^(s+2)*w-1) ≠ shortcutStep^[j] (3^(s+3)*w-1)) ∧
    shortcutStep^[59+10*h] (3^(s+2)*w-1)=shortcutStep^[59+10*h] (3^(s+3)*w-1)

theorem tower_of_adjacent_paid {s h w : ℕ} (paid : AdjacentPaid s h w)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Tower P s w := by
  obtain ⟨_,_,_,_,_,meet⟩ := paid
  have a := OneFamilyChainEndToEnd.label_iterate inv (59+10*h) (3^(s+2)*w-1)
  rw [meet] at a
  exact a.trans (OneFamilyChainEndToEnd.label_iterate inv (59+10*h) (3^(s+3)*w-1)).symm

private theorem uncovered_unit {s w B : ℕ} (unit : w%3=1) (lo : B/4 < 2^s*w) :
    ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w)) := by
  cases s with
  | zero =>
    simp only [pow_zero,one_mul] at lo ⊢
    rintro (cash|previous)
    · omega
    · have p := profile_of_double previous.1
      omega
  | succ s => exact sparse_uncovered (by omega) lo

theorem adjacent_in_window {s h U : ℕ}
    (large : 4*(2^s*(3*2^(59+10*h))) ≤ U) :
    ∃ w, U/2 < 2^s*w ∧ 2^s*w ≤ U ∧ AdjacentPaid s h w := by
  obtain ⟨r,rlt,all⟩ := adjacent_tower_progression s h
  obtain ⟨k,lo,hi⟩ := place_progression (by positivity) rlt large
  let w := r+3*2^(59+10*h)*k
  obtain ⟨wp,odd,unit,phase,a,lift,_,meet⟩ := all k
  let c := 3^(s+2)*w
  change 1163*c+68377 = 2^(44+10*h)*a at lift
  have cp : 0 < c := Nat.mul_pos (Nat.pow_pos (by decide)) wp
  have shape : 3^(s+3)*w = 3*c := by
    dsimp [c]
    rw [show s+3=(s+2)+1 by omega,pow_succ];ring
  have first : 1163*(c-1)+69540=2^(44+10*h)*a := by omega
  have second : 1163*(3*c-1)+206294=2^(44+10*h)*(3*a) := by
    calc
      _ = 3*(1163*c+68377) := by omega
      _ = _ := by rw [lift];ring
  have eight : (c-1)%8=4 := by
    have fe : 2^(44+10*h)*a=8*(2^(41+10*h)*a) := by
      rw [show 44+10*h=3+(41+10*h) by omega,pow_add];ring
    rw [fe] at first
    omega
  refine ⟨w,lo,hi,odd,unit,phase,eight,?_,meet⟩
  intro i il j jl
  rw [shape]
  exact DistinctTowerPhaseSeparation.adjacent_no_early first second il jl

/-- Every grade of the original sparse wallet, including both seed
grades, contains a genuinely delayed unmarked adjacent T whenever the
stated room for the cofactor progression is available. -/
theorem sparse_delayed_adjacent {s h B : ℕ}
    (large : 4*(2^s*(3*2^(59+10*h))) ≤ B/2) :
    ∃ w, B/4 < 2^s*w ∧ 2*(2^s*w) ≤ B ∧
      ¬(196609*(8*(2^s*w)-1) ≤ B ∨ EarlierSparse B (2^s*w)) ∧ AdjacentPaid s h w := by
  obtain ⟨w,lo,hi,pay⟩ := adjacent_in_window large
  have high : B/4 < 2^s*w := by omega
  exact ⟨w,high,by omega,uncovered_unit pay.2.1 high,pay⟩

/-- The same genuinely delayed adjacent T is paid in the original
upper half at any of the three native row prices. -/
theorem three_delayed_adjacent {s h B : ℕ}
    (large : 4*(2^s*(3*2^(59+10*h))) ≤ ceiling B) :
    ∃ w, ceiling B/2 < 2^s*w ∧ threeDen B*(2^s*w) ≤ threeCap B ∧
      ¬threeCovered B (2^s*w) ∧ AdjacentPaid s h w := by
  obtain ⟨w,lo,hi,pay⟩ := adjacent_in_window large
  have floor := ceiling_floor B
  have fresh : ¬threeCovered B (2^s*w) := by unfold threeCovered;omega
  exact ⟨w,lo,affordable_iff.mpr hi,fresh,pay⟩

#print axioms tower_of_adjacent_paid
#print axioms sparse_delayed_adjacent
#print axioms three_delayed_adjacent

end CollatzConjecture.UniversalDistinctTowerMerger

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function

/-- The dyadic exit condition has the matching odd-denominator component. -/
theorem complement_exit_congruence {c h a : ℕ}
    (lift : 1163*c+137917=2^(45+10*h)*a)
    (dyadic : 3^(5+7*h)*a ≡ exitResidue [MOD 32768]) :
    3^(5+7*h)*a ≡ exitResidue [MOD exitModulus] := by
  have step : (2:ℕ)^10 ≡ 3^7 [MOD 1163] := by decide
  have cycle : (2:ℕ)^(10*h) ≡ 3^(7*h) [MOD 1163] := by
    rw [pow_mul,pow_mul]
    exact step.pow h
  have input : (2:ℕ)^(45+10*h)*a ≡ 137917 [MOD 1163] := by
    rw [←lift]
    change (1163*c+137917)%1163=137917%1163
    rw [Nat.mul_add_mod_self_left]
  have compat : (3:ℕ)^5*137917 ≡ 2^45*exitResidue [MOD 1163] := by decide
  have shifted : 2^45*(3^(5+7*h)*a) ≡ 2^45*exitResidue [MOD 1163] := calc
    _ = (2:ℕ)^45*(3^(7*h)*a)*3^5 := by rw [pow_add];ring
    _ ≡ 2^45*(2^(10*h)*a)*3^5 [MOD 1163] :=
      ((cycle.symm.mul_right a).mul_left (2^45)).mul_right (3^5)
    _ = 2^(45+10*h)*a*3^5 := by rw [pow_add];ring
    _ ≡ 137917*3^5 [MOD 1163] := input.mul_right (3^5)
    _ = 3^5*137917 := Nat.mul_comm _ _
    _ ≡ _ [MOD 1163] := compat
  have oddMod : 3^(5+7*h)*a ≡ exitResidue [MOD 1163] :=
    Nat.ModEq.cancel_left_of_coprime (by decide) shifted
  have merged := Nat.mod_lcm oddMod dyadic
  simpa only [show Nat.lcm 1163 32768=exitModulus by decide] using merged

set_option maxRecDepth 10000 in
private theorem complement_pair {c h a : ℕ} (cp : 0< c)
    (lift : 1163*c+137917=2^(45+10*h)*a) :
    1163*shortcutStep^[45+10*h] (c-1)+4637=3^23*(3^(5+7*h)*a) ∧
      1163*shortcutStep^[45+10*h] (3*c-1)+3875=3^21*(3^(5+7*h)*a) := by
  have lin : (1163:ℤ)*(c:ℤ)+137917=2^(45+10*h)*(a:ℤ) := by exact_mod_cast lift
  have lx : (1163:ℤ)*((c-1:ℕ):ℤ)=(-139080)+2^(45+10*h)*(a:ℤ) := by
    rw [Nat.cast_sub cp,←lin]
    push_cast
    ring
  have ly : (1163:ℤ)*((3*c-1:ℕ):ℤ)=(-414914)+2^(45+10*h)*((3*a:ℕ):ℤ) := by
    rw [Nat.cast_sub (by omega : 1≤ 3*c)]
    push_cast
    rw [show (2:ℤ)^(45+10*h)*(3*(a:ℤ)) = 3*(2^(45+10*h)*(a:ℤ)) by ring,←lin]
    ring
  have lstart : lowStep^[45] (-139080)=-4637 ∧ lowOdds 45 (-139080)=28 := by decide +kernel
  have rstart : lowStep^[45] (-414914)=-3875 ∧ lowOdds 45 (-414914)=25 := by decide +kernel
  obtain ⟨left,leftOdds⟩ := direct_cycles (-4637) (Or.inl rfl) h
  obtain ⟨right,rightOdds⟩ := direct_cycles (-3875) (Or.inr rfl) h
  have x := shortcutRational_lift_numerator (D:=1163) (H:=0) (by decide)
    (by simpa only [add_zero] using lx)
    (show lowStep^[45+10*h] (-139080)=-4637 by
      rw [Nat.add_comm,iterate_add_apply,lstart.1,left])
    (show lowOdds (45+10*h) (-139080)=28+7*h by
      rw [lowOdds_add,lstart.1,lstart.2,leftOdds])
  have y := shortcutRational_lift_numerator (D:=1163) (H:=0) (by decide)
    (by simpa only [add_zero] using ly)
    (show lowStep^[45+10*h] (-414914)=-3875 by
      rw [Nat.add_comm,iterate_add_apply,rstart.1,right])
    (show lowOdds (45+10*h) (-414914)=25+7*h by
      rw [lowOdds_add,rstart.1,rstart.2,rightOdds])
  simp only [pow_zero,one_mul] at x y
  push_cast at y
  have receiptL : (3:ℤ)^(28+7*h)*(a:ℤ)=3^23*(3^(5+7*h)*(a:ℤ)) := by
    rw [show 28+7*h=23+(5+7*h) by omega,pow_add]
    ring
  have receiptR : (3:ℤ)^(25+7*h)*(3*(a:ℤ))=3^21*(3^(5+7*h)*(a:ℤ)) := by
    rw [show 25+7*h=20+(5+7*h) by omega,pow_add]
    ring
  rw [receiptL] at x
  rw [receiptR] at y
  have lo : (1163:ℤ)*(shortcutStep^[45+10*h] (c-1):ℤ)+4637=3^23*(3^(5+7*h)*(a:ℤ)) := by
    omega
  have hi : (1163:ℤ)*(shortcutStep^[45+10*h] (3*c-1):ℤ)+3875=3^21*(3^(5+7*h)*(a:ℤ)) := by
    omega
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

/-- The signed adjacent starts share the same ordinary tail as the two
established phases, now at one common physical clock. -/
theorem complement_adjacent_merge {c h a : ℕ} (cp : 0< c)
    (lift : 1163*c+137917=2^(45+10*h)*a)
    (exit : 3^(5+7*h)*a ≡ exitResidue [MOD exitModulus]) :
    shortcutStep^[60+10*h] (c-1)=shortcutStep^[60+10*h] (3*c-1) := by
  obtain ⟨left,right⟩ := complement_pair cp lift
  rw [show 60+10*h=15+(45+10*h) by omega,
    iterate_add_apply shortcutStep 15 (45+10*h),
    iterate_add_apply shortcutStep 15 (45+10*h)]
  exact exit_tail_merge left right exit

/-- The lift forces the complementary crest phase before any odd run. -/
theorem complement_crest_phase {c h a : ℕ} (lift : 1163*c+137917=2^(45+10*h)*a) : c%8=1 := by
  have binary : 8 ∣ (2:ℕ)^(45+10*h) := pow_dvd_pow 2 (show 3≤ 45+10*h by omega)
  have zero : (1163*c+137917)%8=0 := Nat.mod_eq_zero_of_dvd
    (lift ▸ dvd_mul_of_dvd_left binary a)
  rw [Nat.add_mod,Nat.mul_mod,show (1163:ℕ)%8=3 by decide,
    show (137917:ℕ)%8=5 by decide] at zero
  omega

/-- The single binary address yields the integral lift, full exit residue,
and the normalized crest residue needed for fixed-cofactor exponent lifting. -/
theorem complement_lift_of_dyadic {c h : ℕ}
    (address : 3^(5+7*h)*(1163*c+137917) ≡ 2^(45+10*h)*exitResidue [MOD 2^(60+10*h)]) :
    ∃ a, 1163*c+137917=2^(45+10*h)*a ∧
      3^(5+7*h)*a ≡ exitResidue [MOD exitModulus] ∧ c%8=1 := by
  let n := 45+10*h
  let G := 3^(5+7*h)
  have modulus : (2:ℕ)^(60+10*h)=2^n*32768 := by
    dsimp [n]
    rw [show 60+10*h=(45+10*h)+15 by omega,pow_add]
    rfl
  change G*(1163*c+137917) ≡ 2^n*exitResidue [MOD 2^(60+10*h)] at address
  rw [modulus] at address
  have div : 2^n ∣ G*(1163*c+137917) :=
    (address.dvd_iff (dvd_mul_right (2^n) 32768)).mpr (dvd_mul_right _ _)
  have odd : G.Coprime 2 := (by decide : Nat.Coprime 3 2).pow_left _
  obtain ⟨a,eq⟩ := (odd.pow_right n).symm.dvd_of_dvd_mul_left div
  have dyadic : G*a ≡ exitResidue [MOD 32768] := by
    rw [eq,show G*(2^n*a)=2^n*(G*a) by ring] at address
    exact Nat.ModEq.mul_left_cancel' (by positivity) address
  exact ⟨a,eq,complement_exit_congruence (h:=h) eq dyadic,complement_crest_phase (h:=h) eq⟩

end CollatzConjecture.UniversalDistinctTowerMerger

namespace CollatzConjecture.DistinctTowerPhaseSeparation

open Function

private def complementLeft : List ℤ := [-139080, -69540, -34770, -17385, -25496, -12748, -6374, -3187, -4199, -5717, -7994, -3997, -5414, -2707, -3479, -4637]
private def complementRight : List ℤ := [-414914, -207457, -310604, -155302, -77651, -115895, -173261, -259310, -129655, -193901, -290270, -145135, -217121, -325100, -162550, -81275, -121331, -181415, -271541, -406730, -203365, -304466, -152233, -227768, -113884, -56942, -28471, -42125, -62606, -31303, -46373, -68978, -34489, -51152, -25576, -12788, -6394, -3197, -4214, -2107, -2579, -3287, -4349, -5942, -2971, -3875, -5231, -7265, -10316, -5158]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem complement_separated (i j : ℕ) :
    (F^[i] (-139080))%512 ≠ (F^[j] (-414914))%512 :=
  finite_separation (l:=complementLeft) (r:=complementRight)
    (by decide) (by decide) (by decide) (by decide) (by decide) i j

theorem complement_no_early {x y a b h i j : ℕ}
    (lo : 1163*x+139080=2^(45+10*h)*a)
    (hi : 1163*y+414914=2^(45+10*h)*b)
    (li : i≤ 36+10*h) (rj : j≤ 36+10*h) : shortcutStep^[i] x ≠ shortcutStep^[j] y := by
  have l : 1163*(x:ℤ)+139080=2^(45+10*h)*(a:ℤ) := by exact_mod_cast lo
  have r : 1163*(y:ℤ)+414914=2^(45+10*h)*(b:ℤ) := by exact_mod_cast hi
  rw [show 45+10*h=36+10*h+9 by omega] at l r
  have lx := @residue x (36+10*h) i a (-139080) li (by omega)
  have ry := @residue y (36+10*h) j b (-414914) rj (by omega)
  intro meeting
  rw [meeting] at lx
  exact complement_separated i j (lx.symm.trans ry)

end CollatzConjecture.DistinctTowerPhaseSeparation

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function

/-- Every pair of visits to the two physical arms in the prescribed interval
has a different signed dyadic residue, even at unequal clocks. -/
theorem complement_no_early_meeting {c h a : ℕ} (cp : 0< c)
    (lift : 1163*c+137917=2^(45+10*h)*a) {i j : ℕ} (li : i≤ 36+10*h) (rj : j≤ 36+10*h) :
    shortcutStep^[i] (c-1) ≠ shortcutStep^[j] (3*c-1) := by
  have lo : 1163*(c-1)+139080=2^(45+10*h)*a := by omega
  have hi : 1163*(3*c-1)+414914=2^(45+10*h)*(3*a) := by
    rw [show (2:ℕ)^(45+10*h)*(3*a)=3*(2^(45+10*h)*a) by ring,←lift]
    omega
  exact DistinctTowerPhaseSeparation.complement_no_early lo hi li rj

#print axioms complement_exit_congruence
#print axioms complement_lift_of_dyadic
#print axioms complement_adjacent_merge
#print axioms complement_no_early_meeting
end CollatzConjecture.UniversalDistinctTowerMerger


namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function
open PhysicalBinaryRank (threeDen threeCap threeCovered)
open TriplingNineStackedThree (Bottom)

/-- Each new binary digit of the exponent toggles exactly one new digit
of the residue of a power of nine. -/
private theorem nine_exact (n : ℕ) :
    ∃ t, (9:ℕ)^(2^n)=1+(8*2^n)*(2*t+1) := by
  induction n with
  | zero => exact ⟨0,by decide⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2*2^n*(2*t+1)^2,?_⟩
    rw [pow_succ 2 n,pow_mul,ht]
    ring

private theorem nine_lap (n : ℕ) : (9:ℕ)^(2^n) ≡ 1 [MOD 8*2^n] := by
  obtain ⟨t,e⟩ := nine_exact n
  rw [e,mul_comm (8*2^n) (2*t+1)]
  exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl 1)

private theorem nine_new_bit (n : ℕ) : (9:ℕ)^(2^n) ≡ 1+8*2^n [MOD (8*2^n)*2] := by
  obtain ⟨t,e⟩ := nine_exact n
  rw [e,show 1+8*2^n*(2*t+1)=1+8*2^n+t*((8*2^n)*2) by ring]
  exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)

private theorem lift_bit {D x y : ℕ} (pos : 0< D) (low : x ≡ y [MOD D]) :
    x ≡ y [MOD D*2] ∨ x+D ≡ y [MOD D*2] := by
  let u := x%(D*2)
  let v := y%(D*2)
  have ul := Nat.mod_lt x (by positivity : 0< D*2)
  have vl := Nat.mod_lt y (by positivity : 0< D*2)
  change u< D*2 at ul
  change v< D*2 at vl
  change x%D=y%D at low
  have eq : u%D=v%D := by
    simpa only [u,v,Nat.mod_mod_of_dvd _ (dvd_mul_right D 2)] using low
  have dx : u ≡ x [MOD D*2] := Nat.mod_modEq x (D*2)
  have dy : v ≡ y [MOD D*2] := Nat.mod_modEq y (D*2)
  by_cases same : u=v
  · apply Or.inl
    exact dx.symm.trans (by rwa [same])
  · have du : u/D < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    have dv : v/D < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    have uform := Nat.mod_add_div u D
    have vform := Nat.mod_add_div v D
    have casesU := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ du)
    have casesV := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ dv)
    have bump : u+D ≡ v [MOD D*2] := by
      rcases casesU with uu|uu <;> rcases casesV with vv|vv <;>
        simp only [uu,vv,mul_zero,mul_one,add_zero] at uform vform
      · exact False.elim (same (by omega))
      · rw [show u+D=v by omega]
      · rw [show u+D=v+1*(D*2) by omega]
        exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl v)
      · exact False.elim (same (by omega))
    exact Or.inr ((dx.symm.add_right D).trans (bump.trans dy))

private theorem nine_residue (n r : ℕ) (phase : r%8=1) :
    ∃ k< 2^n, (9:ℕ)^k ≡ r [MOD 8*2^n] := by
  induction n with
  | zero =>
    refine ⟨0,by decide,?_⟩
    exact phase.symm
  | succ n ih =>
    obtain ⟨k,lt,low⟩ := ih
    let D := 8*2^n
    have dpos : 0< D := by dsimp [D]; positivity
    have modShape : 8*2^(n+1)=D*2 := by dsimp [D];rw [pow_succ];ring
    rw [modShape]
    rcases lift_bit dpos low with same|plus
    · exact ⟨k,lt.trans_le (Nat.pow_le_pow_right (n:=2) (by decide) (by omega)),same⟩
    · have bump : (9:ℕ)^(k+2^n) ≡ 9^k+D [MOD D*2] := by
        rw [pow_add]
        have nineOdd : Odd ((9:ℕ)^k) := (by decide : Odd (9:ℕ)).pow
        obtain ⟨j,hj⟩ := nineOdd
        have shape : (9:ℕ)^k*(1+D) = 9^k+D+j*(D*2) := by
          have he := congrArg (fun x : ℕ => x*D) hj
          nlinarith only [he]
        have lower : (9:ℕ)^k*(1+D) ≡ 9^k+D [MOD D*2] := by
          rw [shape]
          exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
        exact ((nine_new_bit n).mul_left (9^k)).trans lower
      exact ⟨k+2^n,by rw [pow_succ];omega,bump.trans plus⟩

private theorem nine_linear {n A B R : ℕ} (cop : A.Coprime 2)
    (base : A+B ≡ R [MOD 8]) :
    ∃ k₀< 2^n, ∀ j : ℕ, A*9^(k₀+2^n*j)+B ≡ R [MOD 8*2^n] := by
  let m := 8*2^n
  obtain ⟨r,_,hr⟩ := linear_residue (m:=m) (A:=A) (B:=B) (R:=R) (by dsimp [m];positivity)
    (show A.Coprime m by
      dsimp [m]
      exact (show A.Coprime 8 from cop.pow_right 3).mul_right (cop.pow_right n))
  have low := (hr.of_dvd (show 8∣m from dvd_mul_right 8 (2^n))).trans base.symm
  rw [show A+B=A*1+B by simp] at low
  have phase : r%8=1 := Nat.ModEq.cancel_left_of_coprime
    ((show A.Coprime 8 from cop.pow_right 3).symm) (Nat.ModEq.add_right_cancel' B low)
  obtain ⟨k,lt,hk⟩ := nine_residue n r phase
  refine ⟨k,lt,?_⟩
  intro j
  have loop : (9:ℕ)^(2^n*j) ≡ 1 [MOD m] := by
    rw [pow_mul]
    simpa only [one_pow] using (nine_lap n).pow j
  rw [pow_add]
  have next : (9:ℕ)^k*9^(2^n*j) ≡ r [MOD m] := by
    simpa only [mul_one] using hk.mul loop
  exact (next.mul_left A |>.add_right B).trans hr

private theorem fixed_lift_progression {G K B N : ℕ}
    (coef : K.Coprime 2) (mult : G.Coprime 2) (base : (K+B)%8=0) (deep : 3≤ N) :
    ∃ k₀< 2^(N+12), ∀ j : ℕ, let k := k₀+2^(N+12)*j
      ∃ a, K*9^k+B=2^N*a ∧ G*a ≡ exitResidue [MOD 32768] := by
  have div8 : 8 ∣ (2:ℕ)^N := pow_dvd_pow 2 deep
  have rhs : 2^N*exitResidue ≡ 0 [MOD 8] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left div8 _)
  have lhs : G*K+G*B ≡ 0 [MOD 8] := by
    rw [←mul_add]
    exact Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero base) _)
  obtain ⟨k₀,lo,all⟩ := nine_linear (n:=N+12) (mult.mul_left coef) (lhs.trans rhs.symm)
  refine ⟨k₀,lo,?_⟩
  intro j
  let k := k₀+2^(N+12)*j
  have modShape : 8*2^(N+12)=2^N*32768 := by rw [pow_add];ring
  have modOk := all j
  rw [modShape,show (G*K)*9^(k₀+2^(N+12)*j)+G*B=G*(K*9^k+B) by dsimp [k];ring] at modOk
  have div : 2^N ∣ G*(K*9^k+B) :=
    (modOk.dvd_iff (dvd_mul_right (2^N) 32768)).mpr (dvd_mul_right _ _)
  obtain ⟨a,eq⟩ := (mult.pow_right N).symm.dvd_of_dvd_mul_left div
  rw [eq,show G*(2^N*a)=2^N*(G*a) by ring] at modOk
  exact ⟨a,eq,Nat.ModEq.mul_left_cancel' (by positivity) modOk⟩

private theorem exponent_phase {e k w : ℕ} (phase : (3^e*w)%8=5) :
    (3^(2*k+e)*w)%8=5 := by
  have base : (9:ℕ)^k ≡ 1 [MOD 8] := by
    simpa only [one_pow] using (show 9 ≡ 1 [MOD 8] by decide).pow k
  change 3^e*w ≡ 5 [MOD 8] at phase
  change 3^(2*k+e)*w ≡ 5 [MOD 8]
  rw [pow_add,pow_mul,show (3:ℕ)^2=9 by decide,mul_assoc]
  simpa only [one_mul] using base.mul phase

/-- For a fixed cofactor in the admissible eight-phase, all grades of
one explicit arithmetic progression have a delayed ordinary adjacent
merger. The fixed clock length depends on the chosen lap count. -/
theorem fixed_adjacent_grades {e w : ℕ} (phase : (3^e*w)%8=5) (h : ℕ) :
    ∃ k₀< 2^(56+10*h), ∀ j : ℕ,
      let s := 2*(k₀+2^(56+10*h)*j)+e
      (3^s*w)%8=5 ∧
        (∀ i ≤ 35+10*h, ∀ j ≤ 35+10*h,
          shortcutStep^[i] (3^(s+2)*w-1) ≠ shortcutStep^[j] (3^(s+3)*w-1)) ∧
        shortcutStep^[59+10*h] (3^(s+2)*w-1)=shortcutStep^[59+10*h] (3^(s+3)*w-1) := by
  let K := 1163*(3^(e+2)*w)
  let G := 3^(5+7*h)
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
  have coef : (K+68377)%8=0 := by
    have shape : K=10467*(3^e*w) := by dsimp [K];rw [pow_add];ring
    rw [shape,Nat.add_mod,Nat.mul_mod,phase]
  obtain ⟨k₀,lo,all⟩ := fixed_lift_progression (N:=44+10*h) cop
    ((by decide : Nat.Coprime 3 2).pow_left (5+7*h)) coef (by omega)
  have shape : 44+10*h+12=56+10*h := by omega
  rw [shape] at lo all
  refine ⟨k₀,lo,?_⟩
  intro j
  let k := k₀+2^(56+10*h)*j
  let s := 2*k+e
  let c := 3^(s+2)*w
  obtain ⟨a,raw,dyadic⟩ := all j
  change K*9^k+68377=2^(44+10*h)*a at raw
  have eqn : K*9^k = 1163*c := by
    dsimp [K,c,s]
    rw [show 2*k+e+2=2*k+(e+2) by omega,pow_add 3 (2*k) (e+2),pow_mul 3 2 k]
    ring
  rw [eqn] at raw
  have cp : 0< c := by dsimp [c];positivity
  have exit := adjacent_exit_congruence (h:=h) raw dyadic
  have upper : 3*c=3^(s+3)*w := by
    dsimp [c];rw [show s+3=(s+2)+1 by omega,pow_succ];ring
  have meet := adjacent_merge cp raw exit
  rw [upper] at meet
  refine ⟨exponent_phase phase,?_,meet⟩
  intro i il j' jl
  have first : 1163*(c-1)+69540=2^(44+10*h)*a := by omega
  have second : 1163*(3*c-1)+206294=2^(44+10*h)*(3*a) := by
    calc
      _ = 3*(1163*c+68377) := by omega
      _ = _ := by rw [raw];ring
  rw [←upper]
  exact DistinctTowerPhaseSeparation.adjacent_no_early first second il jl

private theorem gap_exit {q h a : ℕ} (lift : 1163*q+4251=2^(33+10*h)*a)
    (dyadic : 3^(7*h)*a ≡ exitResidue [MOD 32768]) :
    3^(7*h)*a ≡ exitResidue [MOD exitModulus] := by
  have step : (2:ℕ)^10 ≡ 3^7 [MOD 1163] := by decide
  have cycle : (2:ℕ)^(10*h) ≡ 3^(7*h) [MOD 1163] := by
    rw [pow_mul,pow_mul]
    exact step.pow h
  have equiv : (2:ℕ)^(33+10*h)*a ≡ 2^33*exitResidue [MOD 1163] := by
    rw [←lift]
    have z : 1163*q+4251 ≡ 4251 [MOD 1163] := Nat.ModEq.modulus_mul_add
    exact z.trans (by decide : 4251 ≡ 2^33*exitResidue [MOD 1163])
  rw [pow_add,mul_assoc] at equiv
  have scaled := ((cycle.mul_right a).mul_left (2^33)).symm.trans equiv
  have odd : 3^(7*h)*a ≡ exitResidue [MOD 1163] :=
    Nat.ModEq.cancel_left_of_coprime (by decide) scaled
  simpa only [show Nat.lcm 1163 32768=exitModulus by decide] using Nat.mod_lcm odd dyadic

/-- Keeping the same cofactor fixed also gives an unbounded progression
for the gap-three comparison at the requested delay. -/
theorem fixed_gap_three_grades {e w : ℕ} (phase : (3^e*w)%8=5) (h : ℕ) :
    ∃ k₀< 2^(45+10*h), ∀ j : ℕ,
      let s := 2*(k₀+2^(45+10*h)*j)+e
      (3^s*w)%8=5 ∧
        (∀ i ≤ 24+10*h, ∀ j ≤ 24+10*h,
          shortcutStep^[i] (3^(s+2)*w-1) ≠ shortcutStep^[j] (3^(s+5)*w-1)) ∧
        shortcutStep^[48+10*h] (3^(s+2)*w-1)=shortcutStep^[48+10*h] (3^(s+5)*w-1) := by
  let K := 1163*(3^(e+1)*w)
  have wp : 0< w := by by_contra! hn; simp [show w=0 by omega] at phase
  have odd : w%2=1 := by
    have lhs : (3^e*w)%2=1 := by omega
    have three : (3:ℕ)^e ≡ 1 [MOD 2] := by
      simpa only [one_pow] using (show 3 ≡ 1 [MOD 2] by decide).pow e
    rw [Nat.mul_mod,show (3:ℕ)^e%2=1 from three,one_mul,Nat.mod_mod] at lhs
    exact lhs
  have copW : w.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)
  have cop : K.Coprime 2 :=
    (by decide : Nat.Coprime 1163 2).mul_left (((by decide : Nat.Coprime 3 2).pow_left (e+1)).mul_left copW)
  have coef : (K+4251)%8=0 := by
    have shape : K=3489*(3^e*w) := by dsimp [K];rw [pow_succ];ring
    rw [shape,Nat.add_mod,Nat.mul_mod,phase]
  obtain ⟨k₀,lo,all⟩ := fixed_lift_progression (N:=33+10*h) cop
    ((by decide : Nat.Coprime 3 2).pow_left (7*h)) coef (by omega)
  have shape : 33+10*h+12=45+10*h := by omega
  rw [shape] at lo all
  refine ⟨k₀,lo,?_⟩
  intro j
  let k := k₀+2^(45+10*h)*j
  let s := 2*k+e
  let c := 3^(s+2)*w
  obtain ⟨a,raw,dyadic⟩ := all j
  change K*9^k+4251=2^(33+10*h)*a at raw
  have eqn : K*9^k = 1163*(3^(s+1)*w) := by
    dsimp [K,s]
    rw [show 2*k+e+1=2*k+(e+1) by omega,pow_add 3 (2*k) (e+1),pow_mul 3 2 k]
    ring
  rw [eqn] at raw
  have upper : 27*c=3^(s+5)*w := by
    dsimp [c];rw [show s+5=(s+2)+3 by omega,pow_add];ring
  have lift : 1163*c+12753=2^(33+10*h)*(3*a) := by
    rw [show 1163*c+12753=3*(1163*(3^(s+1)*w)+4251) by
      dsimp [c];rw [show s+2=(s+1)+1 by omega,pow_succ];ring,raw]
    ring
  have cp : 0< c := by dsimp [c];positivity
  have exit := gap_exit (h:=h) raw dyadic
  have meet := direct_gap_three_merge cp lift exit
  rw [upper] at meet
  refine ⟨exponent_phase phase,?_,meet⟩
  intro i il j' jl
  have first : 1163*(c-1)+13916=2^(33+10*h)*(3*a) := by omega
  have second : 1163*(27*c-1)+345494=2^(33+10*h)*(81*a) := by
    calc
      _ = 27*(1163*c+12753) := by omega
      _ = _ := by rw [lift];ring
  rw [←upper]
  exact DistinctTowerPhaseSeparation.gap_no_early first second il jl

/-- Each original Three row has a genuinely native parent within one
row period of its least possible budget for the physical index. -/
theorem three_wallets_for_index {u : ℕ} (up : 0< u) :
    ∃ b224 b303 b314, b224%288=244 ∧ b303%144=91 ∧ b314%288=82 ∧
      b224< 4*u+288 ∧ b303< (u+1)/2+144 ∧ b314< 2*u+288 ∧
      ∀ B ∈ [b224,b303,b314], Bottom B ∧ threeDen B*u≤ threeCap B ∧ ¬threeCovered B u := by
  let a := 4*u+(532-(4*u)%288)%288
  let b := (u+1)/2+(235-((u+1)/2)%144)%144
  let c := 2*u+(370-(2*u)%288)%288
  have ha : a%288=244 ∧ 4*u≤ a ∧ a< 4*u+288 := by dsimp [a];omega
  have hb : b%144=91 ∧ (u+1)/2≤ b ∧ b< (u+1)/2+144 := by dsimp [b];omega
  have hc : c%288=82 ∧ 2*u≤ c ∧ c< 2*u+288 := by dsimp [c];omega
  refine ⟨a,b,c,ha.1,hb.1,hc.1,ha.2.2,hb.2.2,hc.2.2,?_⟩
  intro B mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq | eq | eq
  · subst B
    have nr : a%144≠91 := by omega
    exact ⟨Or.inl ha.1,by simp [threeDen,threeCap,nr,ha.1,ha.2.1],by unfold threeCovered; omega⟩
  · subst B
    exact ⟨Or.inr (Or.inl hb.1),by simp [threeDen,threeCap,hb.1];omega,
      by unfold threeCovered;omega⟩
  · subst B
    have nr : c%144≠91 := by omega
    have no : c%288≠244 := by omega
    exact ⟨Or.inr (Or.inr hc.1),by simp [threeDen,threeCap,nr,no,hc.2.1],
      by unfold threeCovered;omega⟩

/-- For each fixed ternary-unit cofactor in either admissible phase,
and each requested delay, arbitrarily high original adjacent queries
have genuine native parents in all three rows. -/
theorem fixed_cofactor_native_adjacent {w : ℕ} (unit : w%3≠0)
    (admissible : w%8=5 ∨ w%8=7) (h H : ℕ) :
    ∃ s>H, Odd w ∧ w%3≠0 ∧ (3^s*w)%4=1 ∧ (3^(s+2)*w-1)%8=4 ∧
      (∀ i ≤ 35+10*h, ∀ j ≤ 35+10*h,
        shortcutStep^[i] (3^(s+2)*w-1) ≠ shortcutStep^[j] (3^(s+3)*w-1)) ∧
      shortcutStep^[59+10*h] (3^(s+2)*w-1)=shortcutStep^[59+10*h] (3^(s+3)*w-1) ∧
      ∃ b224 b303 b314, b224%288=244 ∧ b303%144=91 ∧ b314%288=82 ∧
        b224< 4*(2^s*w)+288 ∧ b303< (2^s*w+1)/2+144 ∧ b314< 2*(2^s*w)+288 ∧
        ∀ B ∈ [b224,b303,b314], Bottom B ∧
          threeDen B*(2^s*w)≤ threeCap B ∧ ¬threeCovered B (2^s*w) := by
  obtain ⟨e,phase⟩ : ∃ e : ℕ, (3^e*w)%8=5 := by
    rcases admissible with five|seven
    · exact ⟨0,by simpa using five⟩
    · refine ⟨1,?_⟩
      rw [pow_one,Nat.mul_mod,seven]
  obtain ⟨k,_,all⟩ := fixed_adjacent_grades phase h
  let s := 2*(k+2^(56+10*h)*(H+1))+e
  have le : H+1≤ 2^(56+10*h)*(H+1) := Nat.le_mul_of_pos_left _ (by positivity)
  have sBig : H< s := by dsimp [s];omega
  obtain ⟨eight,early,meet⟩ := all (H+1)
  change (3^s*w)%8=5 at eight
  have four : (3^s*w)%4=1 := by omega
  have c8 : (3^(s+2)*w-1)%8=4 := by
    rw [show 3^(s+2)*w=9*(3^s*w) by rw [pow_add]; ring]
    omega
  have ow : Odd w := by
    have lhs : (3^s*w)%2=1 := by omega
    have three : (3:ℕ)^s ≡ 1 [MOD 2] := by
      simpa only [one_pow] using (show 3 ≡ 1 [MOD 2] by decide).pow s
    rw [Nat.mul_mod,show (3:ℕ)^s%2=1 from three,one_mul,Nat.mod_mod] at lhs
    exact Nat.odd_iff.mpr lhs
  have wp : 0< w := by omega
  exact ⟨s,sBig,ow,unit,four,c8,early,meet,three_wallets_for_index (by positivity)⟩

#print axioms fixed_adjacent_grades
#print axioms fixed_gap_three_grades
#print axioms three_wallets_for_index
#print axioms fixed_cofactor_native_adjacent

end CollatzConjecture.UniversalDistinctTowerMerger

namespace CollatzConjecture.UniversalDistinctTowerMerger

open Function
open PhysicalBinaryRank (threeDen threeCap threeCovered)
open TriplingNineStackedThree (Bottom)

/-- The complementary signed anchor pays a full progression of grades
with the cofactor fixed in the other nonfree mod-eight phase. -/
theorem fixed_complement_adjacent_grades {e w : ℕ} (phase : (3^e*w)%8=1) (h : ℕ) :
    ∃ k₀< 2^(57+10*h), ∀ j : ℕ,
      let s := 2*(k₀+2^(57+10*h)*j)+e
      (3^s*w)%8=1 ∧
        (∀ i ≤ 36+10*h, ∀ j ≤ 36+10*h,
          shortcutStep^[i] (3^(s+2)*w-1) ≠ shortcutStep^[j] (3^(s+3)*w-1)) ∧
        shortcutStep^[60+10*h] (3^(s+2)*w-1)=shortcutStep^[60+10*h] (3^(s+3)*w-1) := by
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
  have coef : (K+137917)%8=0 := by
    have shape : K=10467*(3^e*w) := by dsimp [K];rw [pow_add];ring
    rw [shape,Nat.add_mod,Nat.mul_mod,phase]
  obtain ⟨k₀,lo,all⟩ := fixed_lift_progression (N:=45+10*h) cop
    ((by decide : Nat.Coprime 3 2).pow_left (5+7*h)) coef (by omega)
  have shape : 45+10*h+12=57+10*h := by omega
  rw [shape] at lo all
  refine ⟨k₀,lo,?_⟩
  intro j
  let k := k₀+2^(57+10*h)*j
  let s := 2*k+e
  let c := 3^(s+2)*w
  obtain ⟨a,raw,dyadic⟩ := all j
  change K*9^k+137917=2^(45+10*h)*a at raw
  have eqn : K*9^k=1163*c := by
    dsimp [K,c,s]
    rw [show 2*k+e+2=2*k+(e+2) by omega,pow_add 3 (2*k) (e+2),pow_mul 3 2 k]
    ring
  rw [eqn] at raw
  have cp : 0< c := by dsimp [c];positivity
  have exit := complement_exit_congruence (h:=h) raw dyadic
  have upper : 3*c=3^(s+3)*w := by
    dsimp [c];rw [show s+3=(s+2)+1 by omega,pow_succ];ring
  have meet := complement_adjacent_merge cp raw exit
  rw [upper] at meet
  have crest := complement_crest_phase (h:=h) raw
  have original : (3^s*w)%8=1 := by
    rw [show c=9*(3^s*w) by dsimp [c];rw [pow_add];ring] at crest
    omega
  refine ⟨original,?_,meet⟩
  intro i il j' jl
  rw [←upper]
  exact complement_no_early_meeting cp raw il jl

/-- Every fixed odd ternary unit admits arbitrarily high original
adjacent queries with delayed ordinary mergers in each native Three
row. The lap count and lower grade cutoff are independent. -/
theorem fixed_odd_unit_native_adjacent {w : ℕ} (odd : Odd w) (unit : w%3≠0)
    (h H : ℕ) :
    ∃ s>H, ∃ clock, (clock=59+10*h ∨ clock=60+10*h) ∧ (3^s*w)%4=1 ∧
      (∀ i ≤ 35+10*h, ∀ j ≤ 35+10*h,
        shortcutStep^[i] (3^(s+2)*w-1) ≠ shortcutStep^[j] (3^(s+3)*w-1)) ∧
      shortcutStep^[clock] (3^(s+2)*w-1)=shortcutStep^[clock] (3^(s+3)*w-1) ∧
      ∃ b224 b303 b314, b224%288=244 ∧ b303%144=91 ∧ b314%288=82 ∧
        b224< 4*(2^s*w)+288 ∧ b303< (2^s*w+1)/2+144 ∧ b314< 2*(2^s*w)+288 ∧
        ∀ B ∈ [b224,b303,b314], Bottom B ∧
          threeDen B*(2^s*w)≤ threeCap B ∧ ¬threeCovered B (2^s*w) := by
  by_cases old : w%8=5 ∨ w%8=7
  · obtain ⟨s,hs,_,_,phase,_,early,meet,banks⟩ := fixed_cofactor_native_adjacent unit old h H
    exact ⟨s,hs,59+10*h,Or.inl rfl,phase,early,meet,banks⟩
  · have parity := Nat.odd_iff.mp odd
    have comp : w%8=1 ∨ w%8=3 := by omega
    obtain ⟨e,phase⟩ : ∃ e : ℕ, (3^e*w)%8=1 := by
      rcases comp with one|three
      · exact ⟨0,by simpa using one⟩
      · refine ⟨1,?_⟩
        rw [pow_one,Nat.mul_mod,three]
    obtain ⟨k,_,all⟩ := fixed_complement_adjacent_grades phase h
    let s := 2*(k+2^(57+10*h)*(H+1))+e
    have le : H+1≤ 2^(57+10*h)*(H+1) := Nat.le_mul_of_pos_left _ (by positivity)
    have sBig : H< s := by dsimp [s];omega
    obtain ⟨eight,early,meet⟩ := all (H+1)
    change (3^s*w)%8=1 at eight
    have four : (3^s*w)%4=1 := by omega
    have wp : 0< w := by omega
    refine ⟨s,sBig,60+10*h,Or.inr rfl,four,?_,meet,three_wallets_for_index (by positivity)⟩
    intro i il j jl
    exact early i (by omega) j (by omega)

#print axioms fixed_complement_adjacent_grades
#print axioms fixed_odd_unit_native_adjacent

end CollatzConjecture.UniversalDistinctTowerMerger
