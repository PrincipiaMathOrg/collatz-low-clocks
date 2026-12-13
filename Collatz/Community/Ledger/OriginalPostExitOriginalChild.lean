import Collatz.Community.Ledger.OriginalGapTwoMeetingDescent
import Collatz.Community.Ledger.OriginalSparseSourcePair

/-! # A strictly smaller original comparison after the signed tower exits

Near the positive center 35 the two exit arms enter the ordinary pair at 10.
The two ordinary paths from that pair reach the positive two-cycle. Following
the cycle for a variable number of laps removes a factor of four and inserts
a factor of three per lap in both perturbations. -/

namespace CollatzConjecture.OriginalPostExitOriginalChild

open Function OriginalSinglePairReduction
open TriplingProfile214ThickOriginalS (T)
open OriginalPairSparseInheritance (Z B coordinates)
open OriginalGapTwoMeetingDescent (physical)
open private linear_class division_class from Collatz.Community.Ledger.TowerDescentPlacement

def child (L v : ℕ) : ℕ := 10+9*2^21*(3^L*v)

private theorem ladder (L t : ℕ) : T^[2*L] (1+4^L*t)=1+3^L*t := by
  induction L generalizing t with
  | zero => simp
  | succ L ih =>
    let q:=4^L*t
    have two : T^[2] (1+4*q)=1+3*q := by
      have base : T^[2] 1=1 ∧ shortcutSlope 2 1=3 := by decide +kernel
      rw [show 1+4*q=1+2^2*q by rfl,shortcutIterate_add_pow,base.1,base.2]
    rw [show 2*(L+1)=2*L+2 by omega,iterate_add_apply,
      show 1+4^(L+1)*t=1+4*q by dsimp only [q];rw [pow_succ];ring,two,
      show 1+3*q=1+4^L*(3*t) by dsimp only [q];ring,ih,pow_succ]
    ring

private theorem shift {d b z s : ℕ} (run : T^[d] b=z ∧ shortcutSlope d b=s) (p : ℕ) :
    T^[d] (b+2^d*p)=z+s*p := by rw [shortcutIterate_add_pow,run.1,run.2]

/-- At the fixed center clocks the child's two endpoints have these exact values. -/
theorem child_trace (L v : ℕ) :
    T^[5] (child L v)=1+1769472*(3^L*v) ∧
    T^[21] (9*child L v-1)=1+1594323*(3^L*v) := by
  let q:=3^L*v
  have l:=shift (d:=5) (b:=10) (z:=1) (s:=3) (by decide +kernel) (589824*q)
  have r:=shift (d:=21) (b:=89) (z:=1) (s:=19683) (by decide +kernel) (81*q)
  have e : child L v=10+2^5*(589824*q) := by dsimp only [child,q];ring
  have f : 9*child L v-1=89+2^21*(81*q) := by dsimp only [child,q];omega
  constructor
  · rw [e,l];dsimp only [q];ring
  · rw [f,r];dsimp only [q];ring

/-- The two source paths replay the same two child arms, with as many
positive-cycle laps as the cofactor provides. -/
theorem traces {a L v : ℕ} (near : a=35+2^26*(4^L*v)) :
    T^[2*L+10] (a-1)=T^[5] (child L v) ∧
    T^[2*L+26] (9*a-1)=T^[21] (9*child L v-1) := by
  obtain ⟨cl,cr⟩:=child_trace L v
  have l:=shift (d:=10) (b:=34) (z:=1) (s:=27) (by decide +kernel) (65536*(4^L*v))
  have r:=shift (d:=26) (b:=314) (z:=1) (s:=177147) (by decide +kernel) (9*(4^L*v))
  have e : a-1=34+2^10*(65536*(4^L*v)) := by omega
  have f : 9*a-1=314+2^26*(9*(4^L*v)) := by omega
  rw [iterate_add_apply,iterate_add_apply,e,f,l,r,cl,cr,
    show 1+27*(65536*(4^L*v))=1+4^L*(1769472*v) by ring,
    show 1+177147*(9*(4^L*v))=1+4^L*(1594323*v) by ring,ladder,ladder]
  constructor <;> ring

private theorem budget {g w v k : ℕ} (near : 3^(g+1)*w=35+2^26*(4^(2*(g+3))*v))
    (rate : k*27^(g+3)≤32^(g+3)) : 32*k*(child (2*(g+3)) v-10)≤2^(g+3)*w := by
  let h:=g+3
  have near' : 2^26*(4^(2*h)*v)≤3^(g+1)*w := by dsimp only [h];omega
  have nine : 9*3^(g+1)=3^h := by dsimp only [h];rw [show g+3=(g+1)+2 by omega,pow_add];ring
  have mass : 9*(3^(2*h)*(3^(g+1)*w))=27^h*w := calc
    _ = (3^(2*h)*(9*3^(g+1)))*w := by ring
    _ = 3^(2*h+h)*w := by rw [nine,pow_add (3:ℕ) (2*h) h]
    _ = 27^h*w := by rw [show 2*h+h=3*h by omega,pow_mul];rfl
  have scale : 32^h=4^(2*h)*2^h := by rw [show (32:ℕ)=4^2*2 by decide,mul_pow,pow_mul]
  have bound : 4^(2*h)*(32*k*(child (2*h) v-10))≤4^(2*h)*(2^h*w) := calc
    _ = k*(9*(3^(2*h)*(2^26*(4^(2*h)*v)))) := by
      rw [child,Nat.add_sub_cancel_left];ring
    _ ≤ k*(9*(3^(2*h)*(3^(g+1)*w))) := by gcongr
    _ = (k*27^h)*w := by rw [mass];ring
    _ ≤ 32^h*w := Nat.mul_le_mul_right _ rate
    _ = _ := by rw [scale];ring
  exact Nat.le_of_mul_le_mul_left bound (by positivity)

private theorem strong_rate {h : ℕ} (long : 80≤h) : 200000*27^h≤32^h := by
  obtain ⟨e,rfl⟩:=Nat.exists_eq_add_of_le long
  rw [pow_add,pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide +kernel : 200000*27^80≤32^80) (Nat.pow_le_pow_left (by decide) e)

/-- The original pair at the previously stopped source Z is coupled to a
strictly smaller residue-ten original comparison. At large heights the older
sparse tariff pays even the larger child endpoint below Z. -/
theorem physical_descent {g u w v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^(2*(g+3))*v)) :
    let c:=child (2*(g+3)) v
    Coupled (Z u) c ∧ Coupled (B u) c ∧ c%144=10 ∧
      10*c<Z u ∧ (80≤g+3 → 196609*(9*c-1)<Z u) := by
  let c:=child (2*(g+3)) v
  have wp : 0<w := by by_contra! bad;rw [show w=0 by omega,Nat.mul_zero] at near;omega
  obtain ⟨lo,hi⟩:=OriginalGapTwoMeetingDescent.endpoints wp mass
  obtain ⟨l,r⟩:=traces near
  have tape:= (OriginalSparseSourcePair.shared_gap (908444868+1033121304*u)).2
  have zform : 31+256*(908444868+1033121304*u)=Z u := by rw [(coordinates u).2.2.2];omega
  have nform : 89+729*(908444868+1033121304*u)=physical u := by unfold physical;omega
  have nform' : 91+729*(908444868+1033121304*u)=physical u+2 := by unfold physical;omega
  simp only [Prod.mk.injEq] at tape
  rw [zform,nform,nform'] at tape
  have zc : Coupled (Z u) c := by
    right
    refine ⟨⟨(2*(2*(g+3))+26)+((g+3)+8),21,?_⟩,
      ⟨(2*(2*(g+3))+10)+((g+3)+8),5,?_⟩⟩
    · rw [iterate_add_apply _ (2*(2*(g+3))+26) _,iterate_add_apply _ (g+3) 8,tape.1,hi];exact r
    · rw [iterate_add_apply _ (2*(2*(g+3))+10) _,iterate_add_apply _ (g+3) 8,tape.2,lo];exact l
  have bc : Coupled (B u) c := (OriginalSparseSourcePair.stopped_child u).2.2.2.1.trans zc
  have cheap := budget (k:=1) near (by simpa only [one_mul] using (Nat.pow_le_pow_left (by decide : 27≤32) (g+3)))
  rw [←mass] at cheap
  change 32*1*(c-10)≤physical u+3 at cheap
  have z:= (coordinates u).2.2.2
  dsimp only [OriginalGapTwoMeetingDescent.physical] at cheap
  refine ⟨zc,bc,?_,by omega,?_⟩
  · dsimp only [c,child];omega
  · intro long
    have priced:=budget near (strong_rate long)
    rw [←mass] at priced
    change 32*200000*(c-10)≤physical u+3 at priced
    dsimp only [OriginalGapTwoMeetingDescent.physical] at priced
    omega

/-- The chosen post-exit phase occupies exactly one residue class in the
literal physical parameter at every grade and every number of laps. -/
theorem physical_class (g L : ℕ) :
    let p:=2^26*4^L
    ∃ r<2^g*p, ∀ u, (∃ w v, physical u+3=2^(g+3)*w ∧
      3^(g+1)*w=35+p*v) ↔ u ≡ r [MOD 2^g*p] := by
  let p : ℕ:=2^26*4^L
  have pe : p=2^(26+2*L) := by dsimp only [p];rw [pow_add,pow_mul];rfl
  have pp : 35<p := by
    have unit : 0<(4:ℕ)^L := by positivity
    dsimp only [p];omega
  obtain ⟨s,_,key⟩:=linear_class (a:=3^(g+1)) (b:=0) (t:=35) (p:=p)
    (by omega) (by rw [pe];exact (by decide : Nat.Coprime 2 3).pow _ _)
  have cut (w : ℕ) : (∃ v, 3^(g+1)*w=35+p*v) ↔ w ≡ s [MOD p] := by
    rw [←key w,Nat.zero_add]
    change (∃ v, 3^(g+1)*w=35+p*v) ↔ (3^(g+1)*w)%p=35%p
    rw [Nat.mod_eq_of_lt pp]
    constructor
    · rintro ⟨v,e⟩
      rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt pp]
    · intro h
      refine ⟨(3^(g+1)*w)/p,?_⟩
      have eqn:=Nat.mod_add_div (3^(g+1)*w) p
      rw [h] at eqn
      exact eqn.symm
  obtain ⟨r,rp,addr⟩:=division_class (a:=3^23) (b:=82782038608) (d:=2^g) (m:=p) (s:=s)
    (by positivity) (by omega) (by rw [pe,←pow_add];exact (by decide : Nat.Coprime 2 3).pow _ _)
  refine ⟨r,rp,fun u=>?_⟩
  have f (w : ℕ) : physical u+3=2^(g+3)*w ↔ 3^23*u+82782038608=2^g*w := by
    have e : physical u+3=8*(3^23*u+82782038608) := by dsimp only [physical];omega
    rw [e,pow_add (2:ℕ) g 3,show 2^g*2^3*w=8*(2^g*w) by ring]
    exact Nat.mul_right_inj (by decide)
  rw [←addr u]
  constructor
  · rintro ⟨w,v,mass,near⟩;exact ⟨w,(f w).mp mass,(cut w).mp ⟨v,near⟩⟩
  · rintro ⟨w,mass,color⟩
    obtain ⟨v,near⟩:=(cut w).mpr color
    exact ⟨w,v,(f w).mpr mass,near⟩

/-- Arbitrarily large parameters realize the smaller physical-profile child
at each fixed grade. Sparse membership is a separate condition on these parameters. -/
theorem cofinal (g D : ℕ) : ∃ u>D, ∃ w v,
    physical u+3=2^(g+3)*w ∧ 3^(g+1)*w=35+2^26*(4^(2*(g+3))*v) ∧
    Coupled (Z u) (child (2*(g+3)) v) ∧ 10*child (2*(g+3)) v<Z u := by
  let p : ℕ:=2^g*(2^26*4^(2*(g+3)))
  obtain ⟨r,_,key⟩:=physical_class g (2*(g+3))
  let u:=r+p*(D+1)
  have hit : u ≡ r [MOD p] := by dsimp only [u];exact Nat.add_mul_mod_self_left _ _ _
  obtain ⟨w,v,mass,n⟩:=(key u).mpr hit
  have near : 3^(g+1)*w=35+2^26*(4^(2*(g+3))*v) := n.trans (by ring)
  have h:=physical_descent mass near
  have pp : 0<p := by dsimp only [p];positivity
  have lb:=Nat.le_mul_of_pos_left (D+1) pp
  exact ⟨u,by dsimp only [u];omega,w,v,mass,near,h.1,h.2.2.2.1⟩

#print axioms physical_class
#print axioms cofinal
#print axioms traces
#print axioms physical_descent
end CollatzConjecture.OriginalPostExitOriginalChild
