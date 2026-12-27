import Collatz.Community.Ledger.DepthEightPowerContacts
import Collatz.Community.Ledger.AdjacentReverseWords
import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.Remaining729ShieldClocks
open Function DepthEightPowerContacts Original54HeightOneBook
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000

def accepts (k r : ℕ) : Bool := decide (pair k k (r-1) (9*r-1) (2^k) (9*2^k))

theorem merged (q j w k r : ℕ) (coord : N q/32=2^j*w) (wp : 0<w)
    (rp : 0<r) (phase : 3^j*w%2^k=r) (yes : accepts k r=true) :
    shortcutStep^[51+j+k] (b q)=shortcutStep^[51+j+k] (9*b q-1) := by
  have n32 : N q=32*(N q/32) := by unfold N;omega
  have geom:=(geometry q).2.1
  have eq : 65536*(N q/32)=6561*v q+70247 := by omega
  obtain ⟨headL,headR⟩:=AdjacentReverseWords.heads eq
  obtain ⟨entry,exitEq⟩:=contacts q
  have left : shortcutStep^[51] (b q)=2^j*w-1 := by
    rw [show 51=16+35 by decide,Function.iterate_add_apply,entry,headL,coord]
  have right : shortcutStep^[49] (9*b q-1)=2^(j+2)*w-1 := by
    have step : shortcutStep^[10] (shortcutStep^[4] (v q-1))=4*(N q/32)-1 :=
      (Function.iterate_add_apply shortcutStep 10 4 (v q-1)).symm.trans headR
    rw [show 49=10+39 by decide,Function.iterate_add_apply,exitEq,step,coord]
    rw [pow_add];ring_nf
  let Z:=3^j*w
  let m:=2^k
  change Z%m=r at phase
  have dd:=Nat.mod_add_div Z m
  rw [phase] at dd
  have lo : Z-1=r-1+m*(Z/m) := by omega
  have hi : 9*Z-1=9*r-1+(9*m)*(Z/m) := by rw [Nat.mul_assoc];omega
  have hit:=lift (of_decide_eq_true yes : pair k k (r-1) (9*r-1) (2^k) (9*2^k)) (Z/m)
  change shortcutStep^[k] (r-1+m*(Z/m))=shortcutStep^[k] (9*r-1+9*m*(Z/m)) at hit
  rw [←lo,←hi] at hit
  have pL : shortcutStep^[51+j] (b q)=Z-1 := by
    rw [Nat.add_comm,Function.iterate_add_apply,left,run j w wp]
  have pR : shortcutStep^[51+j] (9*b q-1)=9*Z-1 := by
    rw [show 51+j=(j+2)+49 by omega,Function.iterate_add_apply,right,run (j+2) w wp]
    unfold Z;rw [pow_add];ring_nf
  rw [Nat.add_comm (51+j) k,Function.iterate_add_apply shortcutStep k (51+j) (b q),
      Function.iterate_add_apply shortcutStep k (51+j) (9*b q-1),pL,pR]
  exact hit

def book := (List.range 2048).filter (fun u=>accepts 12 (2*u+1))
theorem count : book.length=132 := by decide +kernel

private theorem coord49 (q : ℕ) : N q/32=2^49*(36338670060079+205891132094649*q) := by unfold N;omega

private theorem clock49 (i : ℕ) : 51+(49+i)+12=112+i := by omega

theorem phaseUnit (q : ℕ) : 3^49*(36338670060079+205891132094649*q) ≡ 333+363*q [MOD 4096] := by
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact (by decide +kernel : 3^49*36338670060079 ≡ 333 [MOD 4096]).add
    ((by decide +kernel : 3^49*205891132094649 ≡ 363 [MOD 4096]).mul_right q)

def qbase (r : ℕ) := (835*r+473)%4096

theorem whole (u n : ℕ) (mem : u∈book) :
    let q:=qbase (2*u+1)+4096*n
    shortcutStep^[112] (b q)=shortcutStep^[112] (9*b q-1) := by
  obtain ⟨bound,win⟩:=List.mem_filter.mp mem
  have small : u<2048 := List.mem_range.mp bound
  have rlt : 2*u+1<4096 := by omega
  let q:=qbase (2*u+1)+4096*n
  let w:=36338670060079+205891132094649*q
  have xx : N q/32=2^49*w := coord49 q
  have f : 3^49*w%4096=2*u+1 := by
    let r:=2*u+1
    have qr : q ≡ 835*r+473 [MOD 4096] := by unfold Nat.ModEq q qbase r;rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
    have m : 333+363*q ≡ 333+363*(835*r+473) [MOD 4096] := (qr.mul_left 363).add_left 333
    have e : 333+363*(835*r+473)=r+4096*(74*r+42) := by ring
    have m2 : 333+363*q ≡ r+4096*(74*r+42) [MOD 4096] := m.trans (congrArg (·%4096) e)
    have a : r+4096*(74*r+42) ≡ r [MOD 4096] := Nat.add_mul_mod_self_left ..
    have eq : 3^49*w%4096=r%4096 := ((phaseUnit q).trans m2).trans a
    exact eq.trans (Nat.mod_eq_of_lt rlt)
  exact merged q 49 w 12 (2*u+1) xx (Nat.add_pos_left (by decide) _) (Nat.succ_pos _) f win

private theorem phaseOdd (u : ℕ) : (2*u+1)%2=1 := by omega

theorem everyHeight (i u : ℕ) (hu : u∈book) : ∃ q0 w0, 0<w0 ∧ w0%2=1 ∧
    ∀ n : ℕ, let q:=q0+2^i*4096*n
      let w:=w0+205891132094649*4096*n
      N q/32=2^(49+i)*w ∧ 3^(49+i)*w%4096=2*u+1 ∧ shortcutStep^[112+i] (b q)=shortcutStep^[112+i] (9*b q-1) := by
  obtain ⟨lim,ok⟩:=List.mem_filter.mp hu
  have small : 2*u+1<4096 := by have :=List.mem_range.mp lim;omega
  let j:=49+i
  let r:=2*u+1
  let F:=36338670060079*102945566047325^i
  let G:=2731^j*r
  let w0:=2921425304239091224576*F+713412772707958785*G
  have wb : w0 ≡ F [MOD 205891132094649] := by
    have hx := (by decide +kernel : 2921425304239091224576 ≡ 1 [MOD 205891132094649]).mul_right F
    have hy := (by decide +kernel : 713412772707958785 ≡ 0 [MOD 205891132094649]).mul_right G
    simpa only [w0,one_mul,zero_mul,add_zero] using hx.add hy
  have w2 : w0 ≡ G [MOD 4096] := by
    have hx := (by decide +kernel : 2921425304239091224576 ≡ 0 [MOD 4096]).mul_right F
    have hy := (by decide +kernel : 713412772707958785 ≡ 1 [MOD 4096]).mul_right G
    simpa only [w0,one_mul,zero_mul,zero_add] using hx.add hy
  have xpow : (2*102945566047325:ℕ)^i ≡ 1 [MOD 205891132094649] := by
    simpa using (by decide +kernel : 2*102945566047325 ≡ 1 [MOD 205891132094649]).pow i
  have ypow : (3*2731:ℕ)^j ≡ 1 [MOD 4096] := by
    simpa using (by decide +kernel : 3*2731 ≡ 1 [MOD 4096]).pow j
  have base : 2^i*w0 ≡ 36338670060079 [MOD 205891132094649] := by
    calc _ ≡ 2^i*F [MOD 205891132094649] := wb.mul_left _
         _ = (2*102945566047325)^i*36338670060079 := by unfold F;rw [mul_pow];ring
         _ ≡ _ [MOD 205891132094649] := by simpa using xpow.mul_right 36338670060079
  have phase : 3^j*w0 ≡ r [MOD 4096] := by
    calc _ ≡ 3^j*G [MOD 4096] := w2.mul_left _
         _ = (3*2731)^j*r := by unfold G;rw [mul_pow];ring
         _ ≡ _ [MOD 4096] := by simpa using ypow.mul_right r
  have bound : 36338670060079≤w0 := by
    have pos : 0<(102945566047325:ℕ)^i := Nat.pow_pos (by decide)
    have low : 36338670060079 ≤ F := Nat.le_mul_of_pos_right _ pos
    exact low.trans ((Nat.le_mul_of_pos_left F (by decide : 0<2921425304239091224576)).trans (Nat.le_add_right _ _))
  have big := Nat.le_mul_of_pos_left w0 (Nat.two_pow_pos i)
  obtain ⟨q0,dq⟩:=(Nat.modEq_iff_dvd' (bound.trans big)).mp base.symm
  have eq0 : 36338670060079+205891132094649*q0=2^i*w0 := by rw [←dq,Nat.add_sub_of_le (bound.trans big)]
  have odd : w0%2=1 := by
    have rp : r%2=1 := phaseOdd u
    have unit : 3^j ≡ 1 [MOD 2] := by simpa only [one_pow] using (by decide : 3 ≡ 1 [MOD 2]).pow j
    have scaled : 3^j*w0 ≡ w0 [MOD 2] := by simpa only [one_mul] using unit.mul_right w0
    have ew : w0%2=r%2 := scaled.symm.trans (phase.of_dvd (by decide : 2∣4096))
    exact ew.trans rp
  refine ⟨q0,w0,lt_of_lt_of_le (by decide : 0<36338670060079) bound,odd,?_⟩
  intro n
  let q:=q0+2^i*4096*n
  let w:=w0+205891132094649*4096*n
  have eq : 36338670060079+205891132094649*q=2^i*w := by
    unfold q w
    rw [Nat.mul_add,←Nat.add_assoc,eq0];ring
  have coord : N q/32=2^(49+i)*w := by
    rw [coord49 q,eq,pow_add]
    ring
  have wm : w ≡ w0 [MOD 4096] := by
    unfold w;rw [show 205891132094649*4096*n=4096*(205891132094649*n) by ring]
    exact Nat.add_mul_mod_self_left ..
  have hz : 3^j*w%4096=r%4096 := (wm.mul_left _).trans phase
  have z : 3^j*w%4096=r := hz.trans (Nat.mod_eq_of_lt small)
  have meet:=merged q (49+i) w 12 r coord (by exact Nat.add_pos_left (lt_of_lt_of_le (by decide : 0<36338670060079) bound) _) (Nat.succ_pos _) z ok
  exact ⟨coord,z,by simpa only [clock49 i] using meet⟩

#print axioms everyHeight

#print axioms merged
#print axioms count
#print axioms whole
end CollatzConjecture.Remaining729ShieldClocks
