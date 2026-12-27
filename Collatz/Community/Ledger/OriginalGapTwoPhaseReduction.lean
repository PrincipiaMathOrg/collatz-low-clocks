import Collatz.Community.Ledger.OriginalGapTwoMeetingDescent
import Collatz.Community.Ledger.OriginalSinglePairReduction
import Collatz.Ledger.GapTwoDyadicAdaptive

/-! # Both odd phases of the original literal gap pair -/
namespace CollatzConjecture.OriginalGapTwoPhaseReduction

open Function
open OriginalParentReturnWords (Meet)
open TriplingProfile214ThickOriginalS (T even_step odd_step odd_run_endpoint)
open private sym trans from Collatz.Community.Ledger.OriginalSinglePairReduction
open private crest_pair from Collatz.Community.Ledger.SparseRow6138Meeting
open private adaptive_minusTwelve_trace from Collatz.Ledger.GapTwoDyadicAdaptive

private theorem fold {x y c d : ℕ} (left : Meet x d) (right : Meet y c) :
    Meet x y ↔ Meet c d :=
  ⟨fun m => trans (sym right) (trans (sym m) left),fun m => trans left (trans (sym m) (sym right))⟩

private theorem free {x : ℕ} (phase : x%4=3) : T^[2] (x-1)=T^[2] (3*x-1) :=
  (crest_pair phase).2.2.trans (crest_pair phase).2.1.symm

private theorem scale (g w : ℕ) : 2^(g+9)*w=512*(2^g*w) := by rw [pow_add];ring

private theorem odd_sibling {m : ℕ} (odd : m%2=1) : T^[2] (9*(2*m)+2)=T (3*m) := by
  let k:=m/2
  have form : m=2*k+1 := by dsimp only [k];omega
  change T (T (9*(2*m)+2))=_
  rw [form,show 9*(2*(2*k+1))+2=2*(18*k+10) by ring,even_step,
    show 18*k+10=2*(9*k+5) by ring,even_step,show 3*(2*k+1)=2*(3*k+1)+1 by ring,odd_step];ring

private theorem height {g w n : ℕ} (wp : 0<w) (form : n+3=2^(g+9)*w) :
    T^[g+9] n=3^(g+7)*w-1 ∧ T^[g+9] (n+2)=9*(3^(g+7)*w)-1 :=
  OriginalGapTwoMeetingDescent.endpoints (g:=g+6) wp form

/-- In phase three the upper comparison endpoint corresponds to the lower
literal endpoint. The other two ordinary paths meet after one extra halving. -/
theorem phase_three {g w n : ℕ} (wp : 0<w) (form : n+3=2^(g+9)*w)
    (phase : (3^(g+7)*w)%4=3) : let b:=2*(n+2)
    T^[g+11] n=T^[g+12] (9*b+2) ∧ T b=n+2 := by
  have low:=(height wp form).1
  have tf : 3*(n+2)+3=2^(g+9)*(3*w) := calc
    _=3*(n+3) := by ring
    _=_ := by rw [form];ring
  have mid:=(height (Nat.mul_pos (by decide : 0<3) wp) tf).1
  rw [show 3^(g+7)*(3*w)=3*(3^(g+7)*w) by ring] at mid
  have join : T^[g+11] n=T^[g+11] (3*(n+2)) := by
    rw [show g+11=2+(g+9) by omega,iterate_add_apply T 2 _ n,
      iterate_add_apply T 2 _ (3*(n+2)),low,mid];exact free phase
  have raw:=form.trans (scale g w)
  have sibling:=odd_sibling (m:=n+2) (by omega)
  refine ⟨join.trans ?_,even_step _⟩
  rw [show g+12=(g+10)+2 by omega,iterate_add_apply T (g+10) 2 _,sibling]
  exact iterate_succ_apply T (g+10) _

private theorem finish {p k x j w : ℕ} (wp : 0<w) (route : T^[p] x=2^k*(3^j*w)-1) :
    T^[k+p] x=3^(k+j)*w-1 := by
  rw [iterate_add_apply,route,odd_run_endpoint k (3^j*w) (by positivity),pow_add,Nat.mul_assoc]

private theorem third {g w : ℕ} (phase : (3^(g+7)*w)%4=1) : (3^(g+6)*w)%4=3 := by
  rw [show g+7=(g+6)+1 by omega,pow_succ,show 3^(g+6)*3*w=3*(3^(g+6)*w) by ring] at phase
  omega

/-- In phase one the published minus-twelve trace reaches the upper literal
orbit directly. Its other endpoint shares the free adjacent tower meeting. -/
theorem phase_one {g w n : ℕ} (wp : 0<w) (form : n+3=2^(g+9)*w)
    (phase : (3^(g+7)*w)%4=1) : let b:=16*(n+3)-12
    T^[g+11] n=T^[g+15] (9*b+2) ∧ T^[g+9] (n+2)=T^[g+13] b := by
  let b:=16*(n+3)-12
  have shape : b=8192*(2^g*w)-12 := by dsimp only [b];rw [form,scale];congr 1;ring
  have trace:=adaptive_minusTwelve_trace (u:=2^g*w) (by positivity)
  rw [←shape] at trace
  have l:=trace.1
  have r:=trace.2
  rw [show 3^9*(2^g*w)=2^g*(3^9*w) by ring] at l
  rw [show 3^6*(2^g*w)=2^g*(3^6*w) by ring] at r
  have L:=finish wp l
  have R:=finish wp r
  obtain ⟨x,y⟩:=height wp form
  refine ⟨?_,y.trans ?_⟩
  · change T^[g+11] n=T^[g+15] (9*b+2)
    rw [show g+11=2+(g+9) by omega,show g+15=2+(g+13) by omega,
      iterate_add_apply T 2 (g+9) _,iterate_add_apply T 2 (g+13) _,x,R,
      show 3^(g+7)*w=3*(3^(g+6)*w) by rw [show g+7=(g+6)+1 by omega,pow_succ];ring]
    exact (free (third phase)).symm
  · rw [L,show 3^(g+9)*w=9*(3^(g+7)*w) by rw [show g+9=(g+7)+2 by omega,pow_add];ring]

def address (n a : ℕ) := if a%4=3 then 2*(n+2) else 16*(n+3)-12

/-- Every odd cofactor uses one of the two explicit ordinary path pairs. -/
theorem reduction {g w n : ℕ} (odd : Odd w) (form : n+3=2^(g+9)*w) :
    let b:=address n (3^(g+7)*w)
    Meet n (n+2) ↔ Meet b (9*b+2) := by
  have odda : Odd (3^(g+7)*w) := (by decide : Odd (3:ℕ)).pow.mul odd
  have oa:=Nat.odd_iff.mp odda
  by_cases phase : (3^(g+7)*w)%4=3
  · obtain ⟨l,r⟩:=phase_three odd.pos form phase
    simp only [address,ite_eq_left phase]
    exact fold ⟨_,_,l⟩ ⟨0,1,r.symm⟩
  · obtain ⟨l,r⟩:=phase_one odd.pos form (by omega)
    simp only [address,ite_eq_right phase]
    exact fold ⟨_,_,l⟩ ⟨_,_,r⟩

private theorem in_range {n a v : ℕ} (raw : n+3=512*v) (ad : n%3=2) :
    let b:=address n a
    b%3=2 ∧ b%2=0 ∧ ¬128∣b+10 ∧ 0<b ∧ b≤16*(n+3) := by
  unfold address
  split <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- The physical comparison lies in the published even, residue-two range
away from the minus-ten wall. Both choices are small at the original parent. -/
theorem physical_address {g w u : ℕ} (form : OriginalGapTwoMeetingDescent.physical u+3=2^(g+9)*w) :
    let n:=OriginalGapTwoMeetingDescent.physical u
    let b:=address n (3^(g+7)*w)
    b%3=2 ∧ b%2=0 ∧ ¬128∣b+10 ∧ 0<b ∧ 35*b<752650655633290+855945643032576*u := by
  have phase : (OriginalGapTwoMeetingDescent.physical u)%3=2 := by
    unfold OriginalGapTwoMeetingDescent.physical;omega
  have bound : 35*(16*(OriginalGapTwoMeetingDescent.physical u+3))<752650655633290+855945643032576*u := by
    unfold OriginalGapTwoMeetingDescent.physical;omega
  obtain ⟨p,e,m,pos,small⟩:=in_range (a:=3^(g+7)*w) (form.trans (scale g w)) phase
  exact ⟨p,e,m,pos,(Nat.mul_le_mul_left 35 small).trans_lt bound⟩

private def child0 (u : ℕ) := 2480660119882+2821109907456*u

def child (u a : ℕ) := if a%4=3 then child0 u+9 else child0 u

/-- The four finite paths go directly from the candidate parents to towers. -/
private theorem candidate_traces {u : ℕ} (div : 4∣u) :
    let c:=child0 u; let N:=OriginalGapTwoMeetingDescent.physical u+3
    32*(T^[18] c+1)=243*N ∧ 32*(T^[18] (9*c-1)+1)=9*N ∧
      8*(T^[16] (c+9)+1)=9*N ∧ 8*(T^[16] (9*(c+9)-1)+1)=27*N := by
  obtain ⟨t,rfl⟩:=div
  have lift (j x b s d k : ℕ) {n : ℕ} (addr : n=x+2^j*(s*k))
      (value : T^[j] x=b ∧ shortcutSlope j x=d) : T^[j] n=b+(d*s)*k := by
    rw [addr,shortcutIterate_add_pow,value.1,value.2];ring
  let c:=child0 (4*t)
  have x:=lift 18 2480660119882 5029008845435 43046721 531441 t (n:=c)
    (by dsimp only [c,child0];omega) (by decide +kernel)
  have y:=lift 18 22325941078937 186259586867 387420489 2187 t (n:=9*c-1)
    (by dsimp only [c,child0];omega) (by decide +kernel)
  have v:=lift 16 2480660119891 745038347471 172186884 19683 t (n:=c+9)
    (by dsimp only [c,child0];omega) (by decide +kernel)
  have z:=lift 16 22325941079018 2235115042415 1549681956 6561 t (n:=9*(c+9)-1)
    (by dsimp only [c,child0];omega) (by decide +kernel)
  change 32*(T^[18] c+1)=_ ∧ 32*(T^[18] (9*c-1)+1)=_ ∧ 8*(T^[16] (c+9)+1)=_ ∧ 8*(T^[16] (9*(c+9)-1)+1)=_
  rw [x,y,v,z];dsimp only [OriginalGapTwoMeetingDescent.physical];omega

private theorem cancel_scale {z N d c v : ℕ} (dp : 0<d) (raw : N=d*v)
    (tr : d*(z+1)=c*N) : z=c*v-1 := by
  rw [raw,show c*(d*v)=d*(c*v) by ring] at tr
  have e:=Nat.eq_of_mul_eq_mul_left dp tr
  omega

set_option maxHeartbeats 600000 in
private theorem candidates {g w u : ℕ} (wp : 0<w) (form : OriginalGapTwoMeetingDescent.physical u+3=2^(g+9)*w) :
    let c:=child0 u
    T^[g+22] c=3^(g+9)*w-1 ∧ T^[g+22] (9*c-1)=3^(g+6)*w-1 ∧
      T^[g+22] (c+9)=3^(g+8)*w-1 ∧ T^[g+22] (9*(c+9)-1)=3^(g+9)*w-1 := by
  have raw:=form.trans (scale g w)
  have p4 : 4∣u := by dsimp only [OriginalGapTwoMeetingDescent.physical] at raw;omega
  obtain ⟨x,y,v,z⟩:=candidate_traces p4
  let c:=child0 u
  have N32 : OriginalGapTwoMeetingDescent.physical u+3=32*(16*(2^g*w)) := raw.trans (by ring)
  have N8 : OriginalGapTwoMeetingDescent.physical u+3=8*(64*(2^g*w)) := raw.trans (by ring)
  have l : T^[18] c=2^(g+4)*(3^5*w)-1 := by
    rw [show 2^(g+4)*(3^5*w)=243*(16*(2^g*w)) by rw [pow_add];ring]
    exact cancel_scale (by decide : 0<32) N32 x
  have r : T^[18] (9*c-1)=2^(g+4)*(3^2*w)-1 := by
    rw [show 2^(g+4)*(3^2*w)=9*(16*(2^g*w)) by rw [pow_add];ring]
    exact cancel_scale (by decide : 0<32) N32 y
  have l' : T^[16] (c+9)=2^(g+6)*(3^2*w)-1 := by
    rw [show 2^(g+6)*(3^2*w)=9*(64*(2^g*w)) by rw [pow_add];ring]
    exact cancel_scale (by decide : 0<8) N8 v
  have r' : T^[16] (9*(c+9)-1)=2^(g+6)*(3^3*w)-1 := by
    rw [show 2^(g+6)*(3^3*w)=27*(64*(2^g*w)) by rw [pow_add];ring]
    exact cancel_scale (by decide : 0<8) N8 z
  exact ⟨finish (p:=18) (k:=g+4) (x:=c) (j:=5) wp l,
    finish (p:=18) (k:=g+4) (x:=9*c-1) (j:=2) wp r,
    finish (p:=16) (k:=g+6) (x:=c+9) (j:=2) wp l',
    finish (p:=16) (k:=g+6) (x:=9*(c+9)-1) (j:=3) wp r'⟩

/-- On the physical progression a new admitted original comparison suffices
in either phase. The phase-one child lies on the original residue-ten profile. -/
theorem physical_child {g w u : ℕ} (odd : Odd w)
    (form : OriginalGapTwoMeetingDescent.physical u+3=2^(g+9)*w) :
    let n:=OriginalGapTwoMeetingDescent.physical u; let a:=3^(g+7)*w
    let b:=address n a; let c:=child u a
    (Meet b (9*b+2) ↔ Meet c (9*c-1)) ∧ 0<c ∧ c%9=1 ∧
      c%144=(if a%4=3 then 19 else 10) ∧ 303*c<752650655633290+855945643032576*u := by
  let n:=OriginalGapTwoMeetingDescent.physical u
  let a:=3^(g+7)*w
  let c:=child0 u
  obtain ⟨p,q,r,s⟩:=candidates odd.pos form
  obtain ⟨lo,hi⟩:=height odd.pos form
  have nine : 3^(g+9)*w=9*a := by dsimp only [a];rw [show g+9=(g+7)+2 by omega,pow_add];ring
  rw [nine] at p s
  have oa : Odd a := (by decide : Odd (3:ℕ)).pow.mul odd
  have link : Meet n (n+2) ↔ Meet (child u a) (9*(child u a)-1) := by
    by_cases ph : a%4=3
    · rw [child,ite_eq_left ph]
      have triple : 3^(g+8)*w=3*a := by dsimp only [a];rw [pow_succ];ring
      rw [triple] at r
      have cross : T^[g+11] n=T^[g+24] (c+9) := by
        rw [show g+11=2+(g+9) by omega,show g+24=2+(g+22) by omega,
          iterate_add_apply T 2 (g+9) _,iterate_add_apply T 2 (g+22) _,lo,r];exact free ph
      have cpl:=fold (c:=9*(c+9)-1) (d:=c+9) (x:=n) (y:=n+2) ⟨_,_,cross⟩ ⟨_,_,hi.trans s.symm⟩
      exact cpl.trans ⟨sym,sym⟩
    · rw [child,ite_eq_right ph]
      have ph1 : a%4=1 := by have h:=Nat.odd_iff.mp oa;omega
      have triple : a=3*(3^(g+6)*w) := by dsimp only [a];rw [pow_succ];ring
      have cross : T^[g+11] n=T^[g+24] (9*c-1) := by
        rw [show g+11=2+(g+9) by omega,show g+24=2+(g+22) by omega,
          iterate_add_apply T 2 (g+9) _,iterate_add_apply T 2 (g+22) _,lo,q]
        change T^[2] (a-1)=_;rw [triple];exact (free (third ph1)).symm
      exact fold ⟨_,_,cross⟩ ⟨_,_,hi.trans p.symm⟩
  refine ⟨(reduction odd form).symm.trans link,?_⟩
  change 0<child u a ∧ (child u a)%9=1 ∧ (child u a)%144=_ ∧ _
  unfold child child0
  split <;> exact ⟨by omega,by omega,by omega,by omega⟩

#print axioms physical_child
#print axioms reduction
#print axioms physical_address
end CollatzConjecture.OriginalGapTwoPhaseReduction
