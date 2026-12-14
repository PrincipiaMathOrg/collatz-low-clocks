import Collatz.Community.Ledger.HeavyLockLowerFullRange
import Collatz.Community.Ledger.HeavyLockOriginalPopulation
import Collatz.Community.Ledger.HeavyLockLowerPaidBook
import Collatz.Community.Ledger.HeavyLockPureLogBook
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace CollatzConjecture.HeavyLockTernaryTuning
set_option maxHeartbeats 9000000

def period (n : ℕ) := 2*3^n
theorem lap (n : ℕ) : (2:ℤ)^period n ≡ 1+3^(n+1) [ZMOD 3^(n+2)] := by
  induction n with
  | zero => decide
  | succ n ih =>
    let m:=(3:ℤ)^(n+1)
    have d : (2:ℤ)^period n ≡ 1+m [ZMOD 3*m] := by
      dsimp [m];simpa only [show n+2=(n+1)+1 by omega,pow_succ (3:ℤ) (n+1),mul_comm ((3:ℤ)^(n+1)) 3] using ih
    obtain ⟨v,hv⟩:=Int.modEq_iff_dvd.mp d
    have eq : (2:ℤ)^period n=1+m-3*m*v := by linarith
    have step : period (n+1)=period n*3 := by unfold period;rw [pow_succ];ring
    have mm : m=3^n*3 := pow_succ 3 n
    rw [step,pow_mul,eq]
    change (1+m-3*m*v)^3 ≡1+3^((n+1)+1) [ZMOD 3^(((n+1)+1)+1)]
    rw [pow_succ (3:ℤ) (n+1),pow_succ (3:ℤ) (n+1+1),pow_succ (3:ℤ) (n+1)]
    change _ ≡1+m*3 [ZMOD m*3*3]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨v - 3^n*(1-3*v)^2 - (3^n)^2*(1-3*v)^3,?_⟩
    rw [mm];ring

private theorem advance {m x y F : ℤ} (mx : x≡y [ZMOD m]) (unit : x%3≠0)
    (div : 3∣m) (jump : F≡1+m [ZMOD 3*m]) :
    ∃ j : ℕ, x*F^j≡y [ZMOD 3*m] := by
  obtain ⟨v,hv⟩:=Int.modEq_iff_dvd.mp mx
  obtain ⟨a,ha⟩:=div
  have cube : ∀ j : ℕ, j≤2 → F^j ≡ 1+(j:ℤ)*m [ZMOD 3*m] := by
    intro j h
    interval_cases j
    · simp
    · simpa using jump
    · apply (jump.pow 2).trans
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-a,?_⟩;rw [ha];ring
  have slots : ∃ j : ℕ, j≤2 ∧ (3:ℤ)∣v-x*j := by
    rcases (show x%3=1 ∨ x%3=2 by omega) with h|h <;>
    rcases (show v%3=0 ∨ v%3=1 ∨ v%3=2 by omega) with c|c|c
    all_goals first
      | exact ⟨0,by decide,by simpa using (Int.dvd_of_emod_eq_zero c)⟩
      | exact ⟨1,by decide,by apply Int.dvd_of_emod_eq_zero;omega⟩
      | exact ⟨2,by decide,by apply Int.dvd_of_emod_eq_zero;omega⟩
  obtain ⟨j,jb,u,hu⟩:=slots
  refine ⟨j,((cube j jb).mul_left x).trans ?_⟩
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u,?_⟩;linear_combination hv+m*hu

private theorem pow_unit (w : ℤ) (hw : w%3≠0) (h : ℕ) : (w*2^h)%3≠0 := by
  induction h with
  | zero => simpa using hw
  | succ n ih => rw [pow_succ,←mul_assoc,Int.mul_emod];omega

private theorem root {w y : ℤ} (wu : w%3≠0) (yu : y%3≠0) (n : ℕ) :
    ∃ h : ℕ, w*2^h ≡ y [ZMOD (3:ℤ)^(n+1)] := by
  induction n with
  | zero =>
    by_cases eq : w%3=y%3
    · exact ⟨0,by simpa [Int.ModEq] using eq⟩
    · refine ⟨1,?_⟩;change (w*2)%3=y%3;omega
  | succ n ih =>
    obtain ⟨h,base⟩:=ih
    let m:=(3:ℤ)^(n+1)
    have div : (3:ℤ)∣m := ⟨3^n,by dsimp [m];rw [pow_succ];ring⟩
    have u := pow_unit w wu h
    have ln : (2:ℤ)^period n≡1+m [ZMOD 3*m] := by
      dsimp [m];simpa only [show n+2=(n+1)+1 by omega,pow_succ (3:ℤ) (n+1),mul_comm ((3:ℤ)^(n+1)) 3] using lap n
    obtain ⟨j,ok⟩:=advance base u div ln
    refine ⟨h+period n*j,?_⟩
    rw [pow_add (2:ℤ) h (period n*j),pow_mul (2:ℤ) (period n) j,←mul_assoc,pow_succ (3:ℤ) (n+1),mul_comm ((3:ℤ)^(n+1)) 3]
    exact ok

theorem cofinal {w y : ℤ} (wu : w%3≠0) (yu : y%3≠0) (n floor : ℕ) :
    ∃ h : ℕ, floor ≤ h ∧ w*2^h ≡ y [ZMOD (3:ℤ)^(n+1)] := by
  have non := pow_unit w wu floor
  obtain ⟨j,ok⟩:=root non yu n
  exact ⟨floor+j,by omega,by simpa [pow_add,mul_assoc] using ok⟩
theorem natural {w y : ℕ} (wu : w%3≠0) (yu : y%3≠0) (n floor : ℕ) :
    ∃ h : ℕ, floor ≤ h ∧ w*2^h ≡ y [MOD (3:ℕ)^(n+1)] := by
  have wi : (w:ℤ)%3≠0 := by exact_mod_cast wu
  have yi : (y:ℤ)%3≠0 := by exact_mod_cast yu
  obtain ⟨h,big,eq⟩:=cofinal wi yi n floor
  refine ⟨h,big,?_⟩
  unfold Int.ModEq at eq
  unfold Nat.ModEq
  exact_mod_cast eq

theorem realize {w y : ℕ} (wu : w%3≠0) (yu : y%3≠0) (n b floor : ℕ) :
    ∃ h z : ℕ, floor ≤ h ∧ floor ≤ z ∧ 2^h*w=2^b*(y+3^(n+1)*z) := by
  let N:=(3:ℕ)^(n+1)
  let bound:=floor+y+N*floor
  obtain ⟨i,big,eq⟩:=natural wu yu n bound
  have wp : 0 < w := by omega
  have sz : y+N*floor ≤ w*2^i :=
    (show y+N*floor ≤ i by dsimp [bound] at big;omega).trans
      ((Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_left _ wp))
  have lew : y ≤ w*2^i := by omega
  obtain ⟨z,hz⟩:=(Nat.modEq_iff_exists_eq_add lew).mp eq.symm
  have zz : N*floor ≤ N*z := by change w*2^i=y+N*z at hz;omega
  refine ⟨b+i,z,by dsimp [bound] at big;omega,Nat.le_of_mul_le_mul_left zz (by dsimp [N];positivity),?_⟩
  change w*2^i=y+N*z at hz
  rw [pow_add,←hz];ring

#print axioms realize
#print axioms cofinal
end CollatzConjecture.HeavyLockTernaryTuning

namespace CollatzConjecture.HeavyLockPureWindows
set_option maxHeartbeats 7000000
def wall (q : ℕ) : Prop := ∀ i j, i ≤ max 768 (82+576*q).log2 → j ≤ max 768 (82+576*q).log2 →
    shortcutStep^[i] (82+576*q)≠shortcutStep^[j] (9*(82+576*q)-1)
def enough (c : ℕ) := 132*(5*(c+1)+80)+7
private theorem clock {b H c : ℕ} (go : enough c ≤ H) (bp : 0 < b) (size : b≤2^H*c) :
    max 768 b.log2 ≤ H+6+(c+1) := by
  have bound : b<2^(H+(c+1)) := calc
    _ ≤ 2^H*c := size
    _ < 2^H*2^(c+1) := Nat.mul_lt_mul_of_pos_left ((Nat.lt_succ_self c).trans (Nat.lt_two_pow_self)) (Nat.two_pow_pos _)
    _ = _ := (pow_add ..).symm
  have l:=(Nat.log2_lt (Nat.ne_of_gt bp)).mpr bound
  dsimp [enough] at go;omega
theorem lower {q H c : ℕ} (eq : 112+729*q=2^H*c) (large : enough c ≤ H) : wall q := by
  have bound:=clock large (by omega : 0<82+576*q) (by omega : 82+576*q≤2^H*c)
  exact fun _ _ hi hj=>HeavyLockLowerExtension.extended ⟨c,eq⟩ large (hi.trans bound) (hj.trans bound)
theorem upper {q H c : ℕ} (eq : 940+6561*q=2^H*c) (large : enough c ≤ H) : wall q := by
  have bound:=clock large (by omega : 0<82+576*q) (by omega : 82+576*q≤2^H*c)
  have span : 18*(c+1)+12 ≤ H := by dsimp [enough] at large;omega
  exact fun _ _ hi hj=>HeavyLockExtendedRectangle.extended ⟨c,eq⟩ span (hi.trans bound) (hj.trans bound)
#print axioms lower
end CollatzConjecture.HeavyLockPureWindows

namespace CollatzConjecture.HeavyLockAllPureUpper
open HeavyLockFloorBook HeavyLockPureLogBook HeavyLockPureWindows
set_option maxHeartbeats 7000000
theorem upper {x : Plate} (mem : x∈plates) (c floor : ℕ) (unit : c%3≠0) :
    ∃ t H, floor ≤ t ∧ floor ≤ H ∧ 940+6561*Qparam t=2^H*c ∧ Hit x t ∧ wall (Qparam t) := by
  let y:=A+D0*x.phase
  let lim:=floor+enough c+x.bits
  have yu : y%3≠0 := by dsimp [y,A,D0];omega
  obtain ⟨n,z,ng,zg,eq⟩:=HeavyLockTernaryTuning.realize unit yu 76 0 lim
  have p:=plate mem
  obtain ⟨k,hk⟩:=p.1
  have mp : (3:ℕ)^77=M := by decide +kernel
  have modulus : 0 < x.modulus := by
    by_contra bad
    rw [show x.modulus=0 by omega] at hk
    unfold M at hk;omega
  have kp : 0 < k := by
    by_contra bad
    rw [show k=0 by omega] at hk
    unfold M at hk;omega
  let t:=x.phase+x.modulus*(k*z)
  have outside : 2^n*c=E t := by
    simp only [pow_zero,one_mul] at eq
    change 2^n*c=y+3^77*z at eq
    rw [mp,hk] at eq
    change 2^n*c=A+D0*t
    dsimp [y] at eq;dsimp [t];linear_combination eq
  have phase : t%x.modulus=x.phase := by
    dsimp [t];rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.1]
  have tg : floor ≤ t := by
    have a:=Nat.le_mul_of_pos_left z kp
    have b:=Nat.le_mul_of_pos_left (k*z) modulus
    dsimp [t,lim] at *;omega
  have hit : Hit x t := ⟨phase,by rw [←outside];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by dsimp [lim] at ng;omega : x.bits ≤ n)) _⟩
  have raw : 940+6561*Qparam t=2^(n+9)*c := calc
    _ = 512*E t := by unfold E Qparam;omega
    _ = _ := by rw [←outside,pow_add];ring
  exact ⟨t,n+9,tg,by dsimp [lim] at ng;omega,raw,hit,HeavyLockPureWindows.upper raw (by dsimp [lim] at ng;omega)⟩
#print axioms upper
end CollatzConjecture.HeavyLockAllPureUpper

namespace CollatzConjecture.HeavyLockAllPureLower
open HeavyLockLowerBookAPI HeavyLockPureWindows
set_option maxHeartbeats 7000000
theorem lower {r : Row} (valid : Valid r) (digit : r.baseDigit%3≠0) (c floor : ℕ) (unit : c%3≠0) :
    ∃ z H, floor ≤ z ∧ floor ≤ H ∧ 112+729*chart r z=2^H*c ∧ wall (chart r z) := by
  obtain ⟨H,z,large,big,eq⟩:=HeavyLockTernaryTuning.realize unit digit (r.power+1) r.bits (floor+enough c)
  obtain ⟨_,loc,_⟩:=checked valid z
  have raw : 112+729*chart r z=2^H*c := by rw [loc,eq];unfold e0 es;ring
  exact ⟨z,H,by omega,by omega,raw,HeavyLockPureWindows.lower raw (by omega)⟩
#print axioms lower
end CollatzConjecture.HeavyLockAllPureLower

namespace CollatzConjecture.HeavyLockAllPureWallets
open Row314CommonRank (parent)
open Row314CrossedFloorBatchCriterion (weight)
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
private theorem digits : HeavyLockLowerBook.rows.all (fun r=>decide (r.baseDigit%3≠0))=true := by decide +kernel
def receipt (q : ℕ) := ∀ h, parent h=82+576*q → Row314PaidCrossed.PaidCrossed weight h
theorem lower {r : HeavyLockLowerBookAPI.Row} (m : r∈HeavyLockLowerBook.rows) (c floor : ℕ) (unit : c%3≠0) :
    ∃ z H, floor ≤ z ∧ floor ≤ H ∧ 112+729*HeavyLockLowerBookAPI.chart r z=2^H*c ∧
      HeavyLockPureWindows.wall (HeavyLockLowerBookAPI.chart r z) ∧ receipt (HeavyLockLowerBookAPI.chart r z) := by
  obtain ⟨z,H,big,deep,exactE,wall⟩:=HeavyLockAllPureLower.lower (HeavyLockLowerBook.valid m)
    (of_decide_eq_true (List.all_eq_true.mp digits _ m)) c floor unit
  exact ⟨z,H,big,deep,exactE,wall,(HeavyLockLowerBook.original m z).2.2⟩
theorem upper {x : HeavyLockFloorBook.Plate} (m : x∈HeavyLockFloorBook.plates) (c floor : ℕ) (unit : c%3≠0) :
    ∃ t H, floor ≤ t ∧ floor ≤ H ∧ 940+6561*HeavyLockFloorBook.Qparam t=2^H*c ∧ HeavyLockFloorBook.Hit x t ∧
      HeavyLockPureWindows.wall (HeavyLockFloorBook.Qparam t) ∧ receipt (HeavyLockFloorBook.Qparam t) := by
  obtain ⟨t,H,big,deep,exactE,hit,w⟩:=HeavyLockAllPureUpper.upper m c floor unit
  exact ⟨t,H,big,deep,exactE,hit,w,fun _ src=>HeavyLockPurchased.original m src hit⟩
#print axioms lower
#print axioms upper
end CollatzConjecture.HeavyLockAllPureWallets
