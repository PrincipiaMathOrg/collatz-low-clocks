import Collatz.Community.Ledger.FailedCofactorBinaryTransport
import Collatz.Community.Ledger.FailedCofactorLivePayments
import Collatz.Ledger.TriplingRationalFiveCycle
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delayed ordinary mergers on the original failed-helper progression

The two physical arms track disjoint signed ten-step cycles, then have
an ordinary synchronous exit. Every fixed pair of clocks is excluded
by the original two trajectories for sufficiently deep inputs.
The entire literal row-one source stays live through its original horizon.

This uses the rational lift of TriplingRationalFiveCycle, the failed
progression and request coordinates of FailedCofactorRequestTransfer,
and the short ordinary representatives of FailedCofactorBinaryTransport.
-/
namespace CollatzConjecture.FailedCofactorDelayedMerger

open Function

private abbrev D : ℤ := 7630443
private abbrev stepZ := shortcutRationalNumeratorStep D
private abbrev leftBase : ℤ := -(512*1417)-D
private abbrev rightBase : ℤ := -(8192*1417)-D

-- These two lists consist of the complete numerator orbits of the same
-- odd-denominator anchor. All transitions and separation are kernel checked.
private def leftStates : List ℤ := [-8355947,-8718699,-9262827,-10079019,-11303307,-13139739,-15894387,-20026359,-26224317,-35521254,-17760627,-22825719,-30423357,-41819814,-20909907,-27549639,-37509237,-52448634]
private def rightStates : List ℤ := [-19238507,-25042539,-33748587,-46807659,-66396267,-95779179,-139853547,-205965099,-305132427,-453883419,-677009907,-1011699639,-1513734237,-2266786134,-1133393067,-1696274379,-2540596347,-3807079299,-5706803727,-8556390369,-12830770332,-6415385166,-3207692583,-4807723653,-7207770258,-3603885129,-5402012472,-2701006236,-1350503118,-675251559,-1009062117,-1509777954,-754888977,-1128518244,-564259122,-282129561,-419379120,-209689560,-104844780,-52422390,-26211195,-35501571,-49437135,-70340481,-101695500,-50847750,-25423875,-34320591,-47665665,-67683276,-33841638,-16920819,-21566007,-28533789,-38985462,-19492731]

private theorem stays {l : List ℤ} {z : ℤ} (start : z ∈ l)
    (closed : l.all (fun a => decide (stepZ a ∈ l)) = true) (k : ℕ) : stepZ^[k] z ∈ l := by
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [iterate_succ_apply']
    exact of_decide_eq_true ((List.all_eq_true.mp closed) _ ih)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem orbits_separate (i j : ℕ) :
    (stepZ^[i] leftBase)%16384 ≠ (stepZ^[j] rightBase)%16384 := by
  have a := @stays leftStates leftBase (by decide) (by decide) i
  have b := @stays rightStates rightBase (by decide) (by decide) j
  have sep : leftStates.all (fun x => rightStates.all (fun y => decide (x%16384 ≠ y%16384))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sep _ a) _ b)

private theorem lifted_residue {x K i v : ℕ} {z : ℤ} (small : i ≤ K)
    (start : D*(x:ℤ) = z+2^(K+14)*(v:ℤ)) :
    (D*(shortcutStep^[i] x : ℤ))%16384 = (stepZ^[i] z)%16384 := by
  have clock : K+14 = (i+14)+(K-i) := by omega
  have atI : D*(x:ℤ) = z+2^(i+14)*((2^(K-i)*v : ℕ):ℤ) := by
    rw [start,clock,pow_add]
    push_cast
    ring
  have out := shortcutRational_lift_numerator (by decide : D%2=1) atI rfl rfl
  change D*(shortcutStep^[i] x : ℤ) = stepZ^[i] z + 16384 * _ at out
  rw [out]
  omega

/-- The two ordinary arms cannot share even an asynchronous visit through
the prescribed clock. The margin of fourteen bits separates their entire
signed preperiods and distinct ten-step cycles. -/
theorem no_early_representative_meeting {q K v : ℕ} (qp : 0 < q)
    (close : 7630443*q+1417 = 2^(K+14)*v) {i j : ℕ} (li : i ≤ K) (rj : j ≤ K) :
    shortcutStep^[i] (512*q-1) ≠ shortcutStep^[j] (8192*q-1) := by
  have lift (A : ℕ) (ap : 0 < A) :
      D*((A*q-1:ℕ):ℤ) = -(A:ℤ)*1417-D+2^(K+14)*((A*v:ℕ):ℤ) := by
    have castClose : (7630443:ℤ)*(q:ℤ)+1417 = 2^(K+14)*(v:ℤ) := by exact_mod_cast close
    have hle : 1 ≤ A*q := Nat.mul_pos ap qp
    rw [Nat.cast_sub hle]
    push_cast
    rw [show (2:ℤ)^(K+14)*((A:ℤ)*v) = A*((2:ℤ)^(K+14)*v) by ring, ←castClose]
    dsimp [D]
    ring
  have left := lifted_residue li (lift 512 (by decide))
  have right := lifted_residue rj (lift 8192 (by decide))
  intro eqn
  rw [eqn] at left
  exact orbits_separate i j (left.symm.trans right)

#print axioms no_early_representative_meeting

end CollatzConjecture.FailedCofactorDelayedMerger

namespace CollatzConjecture.FailedCofactorDelayedMerger

open Function FailedCofactorAlternatePurchase

private theorem physical_entries (t : ℕ) :
    shortcutStep^[5] (target t) = 8192*twinCofactor t-1 ∧
    shortcutStep^[20] (9*target t-1) = shortcutStep^[11] (512*twinCofactor t-1) := by
  have lo : cheapLower t = 512*twinCofactor t-1 := by unfold cheapLower twinCofactor; omega
  constructor
  · rw [show target t = 47019283786+2^5*(1934917632*t) by unfold target; ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 47019283786 = 4408057855 by decide,
      show shortcutSlope 5 47019283786 = 3 by decide]
    unfold twinCofactor
    omega
  · rw [show (20:ℕ)=6+14 from rfl,iterate_add_apply,(upper_endpoints t).1,←cheap_lower_meeting]
    rw [lo]

private theorem shift_eq {x y a b : ℕ}
    (p : shortcutStep^[a] x = shortcutStep^[b] y) (k : ℕ) :
    shortcutStep^[k+a] x = shortcutStep^[k+b] y := by
  simp only [iterate_add_apply,p]

private theorem shift_entry {x y a : ℕ} (p : shortcutStep^[a] x = y) (k : ℕ) :
    shortcutStep^[k+a] x = shortcutStep^[k] y := by rw [iterate_add_apply,p]

/-- The clock offset between the representatives disappears completely
on the two physical arms. -/
theorem physical_meeting_of_representatives (t h : ℕ)
    (meet : shortcutStep^[57+10*h] (512*twinCofactor t-1) =
      shortcutStep^[61+10*h] (8192*twinCofactor t-1)) :
    shortcutStep^[66+10*h] (target t) = shortcutStep^[66+10*h] (9*target t-1) := by
  obtain ⟨low,high⟩ := physical_entries t
  have pre := shift_entry low (61+10*h)
  have post := shift_eq high (46+10*h)
  rw [show 61+10*h+5=66+10*h by omega] at pre
  rw [show 46+10*h+20=66+10*h by omega,show 46+10*h+11=57+10*h by omega] at post
  exact (pre.trans meet.symm).trans post.symm

/-- Separation of the signed orbits excludes every pair of physical
clocks below the prescribed bound, including unequal clocks. -/
theorem no_early_physical_meeting {t K v : ℕ}
    (lift : 7630443*twinCofactor t+1417 = 2^((K+15)+14)*v)
    {i j : ℕ} (li : i ≤ K) (rj : j ≤ K) :
    shortcutStep^[i] (target t) ≠ shortcutStep^[j] (9*target t-1) := by
  intro eqn
  obtain ⟨low,high⟩ := physical_entries t
  have same := shift_eq eqn 20
  have pre := shift_entry low (i+15)
  have post := shift_eq high j
  rw [show 20+i=i+15+5 by omega,show 20+j=j+20 by omega,pre,post] at same
  exact no_early_representative_meeting (by unfold twinCofactor;omega) lift
    (i:=j+11) (j:=i+15) (by omega) (by omega) same.symm

#print axioms physical_meeting_of_representatives
#print axioms no_early_physical_meeting

end CollatzConjecture.FailedCofactorDelayedMerger

namespace CollatzConjecture.FailedCofactorDelayedMerger

open FailedCofactorAlternatePurchase (target twinCofactor)

set_option maxHeartbeats 1500000 in
/-- The positive lift gives the exact bitlength of the physical parent.
Consequently the certified synchronous clock is fifteen steps before
the end of its original forward horizon. -/
theorem physical_size {t h : ℕ}
    (lift : 22891329*twinCofactor t+4251 = 2^(33+10*h)*58149493539365220) :
    Nat.size (target t) = 81+10*h := by
  have parentEq : 3*target t+34=262144*twinCofactor t := by
    unfold target twinCofactor
    omega
  have scale3 : 3*(22891329*target t+630893110) =
      3*(43647006239278044894522266091520 * 2^(10*h)) := by
    calc
      _ = 22891329*(3*target t+34)+262144*4251 := by ring
      _ = 262144*(22891329*twinCofactor t+4251) := by rw [parentEq];ring
      _ = _ := by rw [lift,pow_add];ring
  have scale := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) scale3
  clear parentEq lift scale3
  have positive : 1 ≤ (2:ℕ)^(10*h) := Nat.pow_pos (by decide)
  have l : 2^(80+10*h) ≤ target t := by
    rw [pow_add]
    norm_num
    linarith only [scale,positive]
  have u : target t < 2^(81+10*h) := by
    rw [pow_add]
    norm_num
    linarith only [scale,positive]
  have low := Nat.lt_size.mpr l
  have high := Nat.size_le.mpr u
  omega

end CollatzConjecture.FailedCofactorDelayedMerger

namespace CollatzConjecture.DistinctMergerSourceLive

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private abbrev M : ℕ := 22891329
private abbrev A : ℕ := 58149493539365220
private abbrev start : ℤ := -57715521
private abbrev phase : ℤ := -76271625
private abbrev stepZ := shortcutRationalNumeratorStep (M:ℤ)
private abbrev odds := shortcutRationalOddCount (M:ℤ)

private theorem odds_step (i : ℕ) (z : ℤ) :
    odds (i+1) z=(if z%2=0 then 0 else 1)+odds i (stepZ z) := rfl

private theorem odds_add (j k : ℕ) (z : ℤ) :
    odds (j+k) z=odds k z+odds j (stepZ^[k] z) := by
  induction k generalizing z with
  | zero => simp [shortcutRationalOddCount]
  | succ k ih =>
    rw [Nat.add_succ,odds_step,odds_step,iterate_succ_apply,ih]
    omega

private theorem right_entry : stepZ^[46] start=phase ∧ odds 46 start=30 := by decide
private theorem right_lap : stepZ^[10] phase=phase ∧ odds 10 phase=7 := by decide

private theorem right_laps (h : ℕ) : stepZ^[10*h] phase=phase ∧ odds (10*h) phase=7*h := by
  induction h with
  | zero => simp [shortcutRationalOddCount]
  | succ h ih =>
    rw [show 10*(h+1)=10*h+10 by omega,iterate_add_apply,odds_add,
      right_lap.1,right_lap.2,ih.1,ih.2]
    exact ⟨rfl,by omega⟩

private theorem fixed_prefix_slopes : ∀ i : Fin 57, (2:ℕ)^i.val ≤ 3^(odds i.val start) := by
  decide +kernel

private theorem prefix_slope (i : ℕ) : (2:ℕ)^i≤ 3^(odds i start) := by
  by_cases small : i≤ 46
  · exact fixed_prefix_slopes ⟨i,by omega⟩
  let k := (i-46)/10
  let r := (i-46)%10
  have rl : r< 10 := Nat.mod_lt _ (by decide)
  have fi : i=r+(10*k+46) := by
    have decomp := Nat.mod_add_div (i-46) 10
    dsimp only [r,k]
    omega
  have oi : odds i start=odds (r+46) start+7*k := by
    rw [fi,odds_add,odds_add (10*k) 46,iterate_add_apply,
      right_entry.1,(right_laps k).1,(right_laps k).2,odds_add r 46,right_entry.1]
    omega
  have slope : (2:ℕ)^(10*k)≤ 3^(7*k) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  have head : (2:ℕ)^(r+46)≤ 3^(odds (r+46) start) := fixed_prefix_slopes ⟨r+46,by omega⟩
  calc
    (2:ℕ)^i = 2^(r+46)*2^(10*k) := by rw [←pow_add,show (r+46)+10*k=i by omega]
    _ ≤ 3^(odds (r+46) start)*3^(7*k) := Nat.mul_le_mul head slope
    _ = 3^(odds i start) := by rw [←pow_add,oi]

/-- The intercept of each signed numerator step is nonnegative even when
the anchor itself is negative. The result records it before division. -/
private theorem signed_step_floor (z : ℤ) :
    (if z%2=0 then 1 else 3)*z≤ 2*stepZ z := by
  change (if z%2=0 then 1 else 3)*z≤ 2*shortcutRationalNumeratorStep (M:ℤ) z
  rw [shortcutRationalNumeratorStep]
  split_ifs with even
  · omega
  · change 3*z≤ 2*((3*z+22891329)/2)
    omega

private theorem signed_prefix_floor (i : ℕ) (z : ℤ) :
    (3:ℤ)^(odds i z)*z≤ 2^i*(stepZ^[i] z) := by
  induction i generalizing z with
  | zero => simp [shortcutRationalOddCount]
  | succ i ih =>
    have scale : (3:ℤ)^(odds (i+1) z)=3^(odds i (stepZ z))*(if z%2=0 then 1 else 3) := by
      rw [odds_step,pow_add]
      split_ifs <;> ring
    calc
      _ = (3:ℤ)^(odds i (stepZ z))*((if z%2=0 then 1 else 3)*z) := by rw [scale];ring
      _ ≤ (3:ℤ)^(odds i (stepZ z))*(2*stepZ z) :=
        mul_le_mul_of_nonneg_left (signed_step_floor z) (by positivity)
      _ = 2*((3:ℤ)^(odds i (stepZ z))*stepZ z) := by ring
      _ ≤ 2*((2:ℤ)^i*(stepZ^[i] (stepZ z))) := mul_le_mul_of_nonneg_left (ih _) (by decide)
      _ = _ := by rw [pow_succ,iterate_succ_apply];ring

private theorem pre_survives {n L i : ℕ} (hi : i≤ L)
    (lift : M*n+57715521=2^L*A) : n≤ shortcutStep^[i] n := by
  have zlift : (M:ℤ)*(n:ℤ)=start+2^L*(A:ℤ) := by
    have e : (M:ℤ)*(n:ℤ)+57715521=2^L*(A:ℤ) := by exact_mod_cast lift
    change (M:ℤ)*(n:ℤ)=(-57715521:ℤ)+2^L*(A:ℤ)
    omega
  have atI : (M:ℤ)*(n:ℤ)=start+2^(i+(L-i))*(A:ℤ) := by rwa [Nat.add_sub_of_le hi]
  have zeq := shortcutRational_lift_numerator (by decide : (M:ℤ)%2=1) atI rfl rfl
  have combine : (2:ℤ)^i*2^(L-i)=2^L := by rw [←pow_add,Nat.add_sub_of_le hi]
  have scaled : (M:ℤ)*(3^(odds i start)*(n:ℤ))≤ (M:ℤ)*(2^i*(shortcutStep^[i] n:ℤ)) := calc
    _ = (3:ℤ)^(odds i start)*start+3^(odds i start)*(2^L*(A:ℤ)) := by
      rw [show (M:ℤ)*(3^(odds i start)*(n:ℤ))=3^(odds i start)*((M:ℤ)*(n:ℤ)) by ring,zlift]
      ring
    _ ≤ (2:ℤ)^i*(stepZ^[i] start)+3^(odds i start)*(2^L*(A:ℤ)) :=
      Int.add_le_add_right (signed_prefix_floor i start) _
    _ = _ := by
      rw [show (M:ℤ)*(2^i*(shortcutStep^[i] n:ℤ))=2^i*((M:ℤ)*(shortcutStep^[i] n:ℤ)) by ring,
        zeq,mul_add,show (2:ℤ)^i*(2^(L-i)*(3^(odds i start)*(A:ℤ)))=
          ((2:ℤ)^i*2^(L-i))*(3^(odds i start)*(A:ℤ)) by ring,combine]
      ring
  have compare := Int.le_of_mul_le_mul_left scaled (by decide : (0:ℤ)< M)
  have noncontract : (2:ℤ)^i≤ 3^(odds i start) := by exact_mod_cast prefix_slope i
  have before := mul_le_mul_of_nonneg_right noncontract (by positivity : (0:ℤ)≤ n)
  have final := Int.le_of_mul_le_mul_left (before.trans compare) (by positivity : (0:ℤ)< 2^i)
  exact_mod_cast final

private theorem source_size {n h : ℕ} (lift : M*n+57715521=2^(46+10*h)*A) :
    n.size≤ 78+10*h := by
  apply Nat.size_le.mpr
  have le : M*n≤ 2^(46+10*h)*A := by omega
  have slope : A< M*2^32 := by decide
  have bound := Nat.mul_lt_mul_of_pos_left slope (by positivity : 0< (2:ℕ)^(46+10*h))
  rw [show (2:ℕ)^(46+10*h)*(M*2^32)=M*2^(78+10*h) by
    rw [show 78+10*h=(46+10*h)+32 by omega,pow_add];ring] at bound
  exact Nat.lt_of_mul_lt_mul_left (le.trans_lt bound)

set_option exponentiation.threshold 1000 in
private theorem tail_growth (h : ℕ) (deep : 40≤ h) : (2:ℕ)^(78+10*h)≤ 3^(30+7*h) := by
  induction h,deep using Nat.le_induction with
  | base => decide
  | succ h _ ih =>
    have left : (2:ℕ)^(78+10*(h+1))=2^(78+10*h)*2^10 := by
      rw [show 78+10*(h+1)=(78+10*h)+10 by omega,pow_add]
    have right : (3:ℕ)^(30+7*(h+1))=3^(30+7*h)*3^7 := by
      rw [show 30+7*(h+1)=(30+7*h)+7 by omega,pow_add]
    rw [left,right]
    exact Nat.mul_le_mul ih (by decide)

private theorem landing_value {n h : ℕ} (lift : M*n+57715521=2^(46+10*h)*A) :
    M*shortcutStep^[46+10*h] n+76271625=3^(30+7*h)*A := by
  have atStart : (M:ℤ)*(n:ℤ)=start+2^(46+10*h)*(A:ℤ) := by
    have e : (M:ℤ)*(n:ℤ)+57715521=2^(46+10*h)*(A:ℤ) := by exact_mod_cast lift
    change (M:ℤ)*(n:ℤ)=(-57715521:ℤ)+2^(46+10*h)*(A:ℤ)
    omega
  have landed : stepZ^[46+10*h] start=phase := by
    rw [Nat.add_comm,iterate_add_apply,right_entry.1,(right_laps h).1]
  have count : odds (46+10*h) start=30+7*h := by
    rw [Nat.add_comm,odds_add,right_entry.1,right_entry.2,(right_laps h).2]
  have eq := shortcutRational_lift_numerator (H:=0) (by decide : (M:ℤ)%2=1)
    (by simpa only [add_zero] using atStart) landed count
  have final : (M:ℤ)*(shortcutStep^[46+10*h] n:ℤ)+76271625=3^(30+7*h)*(A:ℤ) := by
    simp only [pow_zero,one_mul] at eq
    change (M:ℤ)*(shortcutStep^[46+10*h] n:ℤ)=(-76271625:ℤ)+3^(30+7*h)*(A:ℤ) at eq
    omega
  exact_mod_cast final

private theorem reserve {n h : ℕ} (deep : 40≤ h) (lift : M*n+57715521=2^(46+10*h)*A) :
    (2:ℕ)^32*n≤ shortcutStep^[46+10*h] n := by
  have scaled := Nat.mul_le_mul_left ((2:ℕ)^32) lift.le
  rw [Nat.mul_add,show (2:ℕ)^32*(M*n)=M*(2^32*n) by ring,
    show (2:ℕ)^32*(2^(46+10*h)*A)=2^(78+10*h)*A by
      rw [show 78+10*h=32+(46+10*h) by omega,pow_add];ring] at scaled
  have growth := Nat.mul_le_mul_right A (tail_growth h deep)
  have le := scaled.trans growth
  have endpoint := landing_value lift
  have offset : 76271625≤ (2:ℕ)^32*57715521 := by decide
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0< M)
  omega

private theorem worst_halvings (j x : ℕ) : x≤ 2^j*shortcutStep^[j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step_floor (a : ℕ) : a≤ 2*shortcutStep a := by
      rw [shortcutStep]
      by_cases even : Even a
      · rw [ite_eq_left even]
        have := Nat.even_iff.mp even
        omega
      · rw [ite_eq_right even]
        omega
    rw [iterate_succ_apply',pow_succ]
    exact ih.trans ((Nat.mul_le_mul_left (2^j) (step_floor _)).trans_eq (by ring))

/-- Every prefix of the full bit-length horizon is nondecreasing from the
source at the prescribed lift. The result applies directly to 8192*q-1. -/
theorem source_survives {n h : ℕ} (deep : 40≤ h)
    (lift : 22891329*n+57715521=2^(46+10*h)*58149493539365220) :
    ∀ i≤ n.size, n≤ shortcutStep^[i] n := by
  intro i hi
  let L := 46+10*h
  by_cases first : i≤ L
  · exact pre_survives first lift
  let j := i-L
  have small : j≤ 32 := by
    have hs := source_size lift
    dsimp [j,L]
    omega
  have src : (2:ℕ)^j*n≤ shortcutStep^[L] n :=
    (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) small)).trans (reserve deep lift)
  have out := src.trans (worst_halvings j (shortcutStep^[L] n))
  rw [show i=j+L by dsimp [j];omega,iterate_add_apply]
  exact Nat.le_of_mul_le_mul_left out (by positivity)

#print axioms source_survives
end CollatzConjecture.DistinctMergerSourceLive

namespace CollatzConjecture.FailedCofactorDistinctCycleMerger

open Function
open FailedCofactorAlternatePurchase (targetSource twinCofactor)

private def q (t : ℕ) : ℕ := 538093+708588*t
private def M : ℕ := 22891329
private def A : ℕ := 58149493539365220
private def P : ℕ := 4055130258363
private def Q : ℕ := 3079415974962
private def E : ℕ := 38109184
private def C : ℕ := 19947876

private def sx : ℤ := -25067841
private def sy : ℤ := -57715521
private def cx : ℤ := -91270071
private def cy : ℤ := -76271625
private abbrev T := shortcutRationalNumeratorStep (M:ℤ)
private abbrev odds := shortcutRationalOddCount (M:ℤ)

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

private theorem phase_of_input {t h : ℕ} (lift : M*q t+4251=2^(33+10*h)*A) :
    (M:ℤ)*((512*q t-1:ℕ):ℤ)=sx+2^(42+10*h)*(A:ℤ) ∧
      (M:ℤ)*(targetSource t:ℤ)=sy+2^(46+10*h)*(A:ℤ) := by
  have e : (M:ℤ)*(q t:ℤ)+4251=2^(33+10*h)*(A:ℤ) := by exact_mod_cast lift
  have n : targetSource t=8192*q t-1 := by unfold targetSource q; omega
  have qp : 0< q t := by unfold q; omega
  constructor
  · rw [Nat.cast_sub (by omega : 1 ≤ 512*q t)]
    push_cast
    rw [show 42+10*h=9+(33+10*h) by omega,pow_add,mul_assoc,←e]
    unfold M sx
    ring
  · rw [n,Nat.cast_sub (by omega : 1 ≤ 8192*q t)]
    push_cast
    rw [show 46+10*h=13+(33+10*h) by omega,pow_add,mul_assoc,←e]
    unfold M sy
    ring

set_option maxRecDepth 4096 in
private theorem lifted_pair {t h : ℕ} (lift : M*q t+4251=2^(33+10*h)*A) :
    1163*shortcutStep^[42+10*h] (512*q t-1)+4637=3^23*(3^(7*h)*A) ∧
      1163*shortcutStep^[46+10*h] (targetSource t)+3875=3^21*(3^(7*h)*A) := by
  obtain ⟨lx,ly⟩ := phase_of_input lift
  obtain ⟨left,left_odds⟩ := cycles cx (Or.inl rfl) h
  obtain ⟨right,right_odds⟩ := cycles cy (Or.inr rfl) h
  have lstart : T^[42] sx=cx ∧ odds 42 sx=32 := by decide +kernel
  have rstart : T^[46] sy=cy ∧ odds 46 sy=30 := by decide +kernel
  have x := shortcutRational_lift_numerator (D:=(M:ℤ)) (H:=0) (by decide)
    (by simpa only [add_zero] using lx)
    (show T^[42+10*h] sx=cx by
      rw [Nat.add_comm,iterate_add_apply,lstart.1,left])
    (show odds (42+10*h) sx=32+7*h by
      rw [Nat.add_comm,odds_add,lstart.1,lstart.2,left_odds])
  have y := shortcutRational_lift_numerator (D:=(M:ℤ)) (H:=0) (by decide)
    (by simpa only [add_zero] using ly)
    (show T^[46+10*h] sy=cy by
      rw [Nat.add_comm,iterate_add_apply,rstart.1,right])
    (show odds (46+10*h) sy=30+7*h by
      rw [Nat.add_comm,odds_add,rstart.1,rstart.2,right_odds])
  simp only [pow_zero,one_mul,pow_add] at x y
  dsimp only [M,cx,cy] at x y
  norm_num at x y
  have lo : (1163:ℤ)*(shortcutStep^[42+10*h] (512*q t-1):ℤ)+4637 =
      3^23*(3^(7*h)*(A:ℤ)) := by norm_num; nlinarith only [x]
  have hi : (1163:ℤ)*(shortcutStep^[46+10*h] (targetSource t):ℤ)+3875 =
      3^21*(3^(7*h)*(A:ℤ)) := by norm_num; nlinarith only [y]
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

private theorem merge_of_lift {t h : ℕ} (lift : M*q t+4251=2^(33+10*h)*A)
    (residue : 3^(7*h)*A ≡ C [MOD E]) :
    shortcutStep^[57+10*h] (512*q t-1)=shortcutStep^[61+10*h] (targetSource t) := by
  let b := 3^(7*h)*A
  let k := b/E
  have bmod : b%E=C := by
    change b%E=C%E at residue
    simpa only [show C%E=C by decide] using residue
  have euclid := Nat.mod_add_div b E
  rw [bmod] at euclid
  have bform : b=C+E*k := euclid.symm
  obtain ⟨left,right⟩ := lifted_pair lift
  change 1163*shortcutStep^[42+10*h] (512*q t-1)+4637=3^23*b at left
  change 1163*shortcutStep^[46+10*h] (targetSource t)+3875=3^21*b at right
  rw [bform] at left right
  unfold C E at left right
  norm_num at left right
  have L : shortcutStep^[42+10*h] (512*q t-1)=1614751898097005+2^15*(3^23*k) := by
    norm_num
    omega
  have R : shortcutStep^[46+10*h] (targetSource t)=179416877566331+2^15*(3^21*k) := by
    norm_num
    omega
  have leftExit : shortcutStep^[57+10*h] (512*q t-1) =
      shortcutStep^[15] (shortcutStep^[42+10*h] (512*q t-1)) := by
    simpa only [show 15+(42+10*h)=57+10*h by omega] using
      (iterate_add_apply shortcutStep 15 (42+10*h) (512*q t-1))
  have rightExit : shortcutStep^[61+10*h] (targetSource t) =
      shortcutStep^[15] (shortcutStep^[46+10*h] (targetSource t)) := by
    simpa only [show 15+(46+10*h)=61+10*h by omega] using
      (iterate_add_apply shortcutStep 15 (46+10*h) (targetSource t))
  rw [leftExit,rightExit,L,R,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 1614751898097005=107771679722234 by decide,
    show shortcutStep^[15] 179416877566331=107771679722234 by decide,
    show shortcutSlope 15 1614751898097005=2187 by decide,
    show shortcutSlope 15 179416877566331=19683 by decide]
  ring

private theorem parameter_of_periods (H p e : ℕ) (hp : 0< p) (he : 0< e)
    (two : (2:ℕ)^p ≡ 1 [MOD P]) (three : (3:ℕ)^e ≡ 1 [MOD E]) :
    ∃ t h, H< t ∧ H< h ∧ 40≤ h ∧ M*q t+4251=2^(33+10*h)*A ∧
      3^(7*h)*A ≡ C [MOD E] := by
  let h := p*e*(H+41)
  have hh : H+41 ≤ h := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp he)
  have powTwo : (2:ℕ)^(10*h) ≡ 1 [MOD P] := by
    have clock : 10*h=p*(10*e*(H+41)) := by dsimp [h]; ring
    rw [clock,pow_mul]
    simpa only [one_pow] using two.pow (10*e*(H+41))
  have powThree : (3:ℕ)^(7*h) ≡ 1 [MOD E] := by
    have clock : 7*h=e*(7*p*(H+41)) := by dsimp [h]; ring
    rw [clock,pow_mul]
    simpa only [one_pow] using three.pow (7*p*(H+41))
  have residue : 3^(7*h)*A ≡ C [MOD E] :=
    (by simpa only [one_mul] using powThree.mul_right A : 3^(7*h)*A ≡ A [MOD E]).trans
      (by decide : A ≡ C [MOD E])
  have modP : 2^(31+10*h)*A ≡ Q [MOD P] := by
    rw [pow_add,show (2:ℕ)^31*2^(10*h)*A = 2^(10*h)*(2^31*A) by ring]
    have same : 2^(10*h)*(2^31*A) ≡ 2^31*A [MOD P] := by
      simpa only [one_mul] using powTwo.mul_right (2^31*A)
    exact same.trans (by decide)
  obtain ⟨t,ht⟩ := modP.symm.dvd'
  have hg : h+1 ≤ (2:ℕ)^(10*h) := by
    have p := Nat.lt_pow_self (n:=10*h) (by decide : 1< 2)
    omega
  have growth : Q+P*(h+1) ≤ 2^(31+10*h)*A := by
    have coef : Q+P ≤ 2^31*A := by decide
    have ha := Nat.mul_le_mul_right (h+1) coef
    have hb := Nat.mul_le_mul_left (2^31*A) hg
    rw [pow_add, show (2:ℕ)^31*2^(10*h)*A=(2^31*A)*2^(10*h) by ring]
    have exp : (Q+P)*(h+1)=Q+P*(h+1)+Q*h := by ring
    rw [exp] at ha
    exact (Nat.le_add_right _ _).trans (ha.trans hb)
  have at_t : 2^(31+10*h)*A = Q+P*t := by omega
  have hit : h< t := by
    have fee : P*(h+1) ≤ P*t := by omega
    exact Nat.le_of_mul_le_mul_left fee (by decide)
  have l : M*q t+4251=4*(Q+P*t) := by unfold M q Q P; omega
  refine ⟨t,h,by omega,by omega,by omega,?_,residue⟩
  rw [l,←at_t,show 33+10*h=2+(31+10*h) by omega,pow_add]
  ring

private theorem parameter (H : ℕ) :
    ∃ t h, H< t ∧ H< h ∧ 40≤ h ∧ M*q t+4251=2^(33+10*h)*A ∧
      3^(7*h)*A ≡ C [MOD E] :=
  parameter_of_periods H P.totient E.totient
    (Nat.totient_pos.mpr (by decide)) (Nat.totient_pos.mpr (by decide))
    (Nat.ModEq.pow_totient (by decide : Nat.Coprime 2 P))
    (Nat.ModEq.pow_totient (by decide : Nat.Coprime 3 E))

/-- The CRT lift fixes both exit residues. The original representatives
meet after ten steps per lap and the final fixed exit. -/
theorem cofinal_representative_lifts (H : ℕ) :
    ∃ t h, H< t ∧ H< h ∧ 40≤ h ∧
      22891329*twinCofactor t+4251=2^(33+10*h)*58149493539365220 ∧
      7630443*twinCofactor t+1417=2^(33+10*h)*19383164513121740 ∧
      shortcutStep^[57+10*h] (512*twinCofactor t-1)=
        shortcutStep^[61+10*h] (8192*twinCofactor t-1) := by
  obtain ⟨t,h,ht,hh,deep,lift,residue⟩ := parameter H
  have reduced : 7630443*twinCofactor t+1417=2^(33+10*h)*19383164513121740 := by
    change 7630443*q t+1417=2^(33+10*h)*19383164513121740
    have raw := lift
    unfold M A at raw
    rw [show 2^(33+10*h)*58149493539365220=3*(2^(33+10*h)*19383164513121740) by ring] at raw
    omega
  have n : targetSource t=8192*twinCofactor t-1 := by unfold targetSource twinCofactor; omega
  refine ⟨t,h,ht,hh,deep,lift,reduced,?_⟩
  rw [←n]
  exact merge_of_lift lift residue

#print axioms cofinal_representative_lifts

end CollatzConjecture.FailedCofactorDistinctCycleMerger

namespace CollatzConjecture.FailedCofactorDistinctCycleMerger

open Function
open FailedCofactorAlternatePurchase (target targetSource twinCofactor target_sparse_of_live)
open FailedCofactorDelayedMerger (physical_meeting_of_representatives no_early_physical_meeting physical_size)
open TriplingOneFamilySparseRequests (drops)
open TriplingMersenneSupport (S)
open private no_drop_iff from Collatz.Community.Ledger.FailedCofactorRequestTransfer

/-- Cofinal genuinely sparse physical parents on the failed-helper line.
Every pair of visits through clock 10h+4 is disjoint. At 66+10h both
physical arms meet, fifteen steps before the end of the original horizon.
The equality pays every invariant-label callback without using Below. -/
theorem cofinal_delayed_physical_mergers (H : ℕ) :
    ∃ t h : ℕ, H < t ∧ H < h ∧ S (target t) ∧
      drops (targetSource t) (Nat.size (targetSource t)) (targetSource t) = false ∧
      ResistantTwoBlockNative.forwardCheck (target t) (target t) = false ∧
      Nat.size (target t) = 81+10*h ∧
      (∀ i ≤ 10*h+4, ∀ j ≤ 10*h+4,
        shortcutStep^[i] (target t) ≠ shortcutStep^[j] (9*target t-1)) ∧
      shortcutStep^[66+10*h] (target t) = shortcutStep^[66+10*h] (9*target t-1) ∧
      target t < 11*shortcutStep^[66+10*h] (target t) ∧
      (∀ (L : ℕ → Prop), (∀ n, L n ↔ L (shortcutStep n)) → (L (target t) ↔ L (9*target t-1))) := by
  obtain ⟨t,h,ht,hh,deep,lift,reduced,meet⟩ := cofinal_representative_lifts H
  have sourceEq : targetSource t+1=8192*twinCofactor t := by unfold targetSource twinCofactor;omega
  have physicalStart : 22891329*targetSource t+57715521=2^(46+10*h)*58149493539365220 := by
    calc
      _ = 22891329*(targetSource t+1)+8192*4251 := by ring
      _ = 8192*(22891329*twinCofactor t+4251) := by rw [sourceEq];ring
      _ = _ := by rw [lift,show 46+10*h=13+(33+10*h) by omega,pow_add];ring
  have alive : drops (targetSource t) (Nat.size (targetSource t)) (targetSource t) = false := by
    apply (no_drop_iff ..).mpr
    intro i hi _
    exact DistinctMergerSourceLive.source_survives deep physicalStart i hi
  have joined := physical_meeting_of_representatives t h meet
  have close : 7630443*twinCofactor t+1417=2^((10*h+4+15)+14)*19383164513121740 := by
    rwa [show 10*h+4+15+14=33+10*h by omega]
  have size := physical_size lift
  have big := Nat.lt_size.mp (show 80+10*h < Nat.size (target t) by omega)
  have price : target t < 11*targetSource t := by unfold target targetSource;omega
  have enough : 61+10*h ≤ Nat.size (targetSource t) := by
    by_contra! small
    have nbound := Nat.size_le.mp (Nat.le_of_lt small)
    rw [pow_add] at nbound big
    norm_num at nbound big
    omega
  have survives := DistinctMergerSourceLive.source_survives deep physicalStart (61+10*h) enough
  have entry := (FailedCofactorDelayedMerger.physical_entries t).1
  have shape : targetSource t = 8192*twinCofactor t-1 := by unfold targetSource twinCofactor;omega
  rw [←shape] at entry
  have endprice : target t < 11*shortcutStep^[66+10*h] (target t) := by
    rw [show 66+10*h=(61+10*h)+5 by omega,iterate_add_apply _ (61+10*h) 5,entry]
    omega
  refine ⟨t,h,ht,hh,target_sparse_of_live alive,alive,
    FailedCofactorLivePayments.left_forward_miss_of_source alive,size,
    fun i hi j hj => no_early_physical_meeting close hi hj,joined,endprice,?_⟩
  intro L inv
  have l := OneFamilyChainEndToEnd.label_iterate inv (66+10*h) (target t)
  rw [joined] at l
  exact l.trans (OneFamilyChainEndToEnd.label_iterate inv (66+10*h) (9*target t-1)).symm

#print axioms cofinal_delayed_physical_mergers

end CollatzConjecture.FailedCofactorDistinctCycleMerger
