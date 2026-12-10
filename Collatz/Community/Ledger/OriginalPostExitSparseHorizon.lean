import Collatz.Community.Ledger.OriginalSparseReturnRaySupport
import Collatz.Community.Ledger.OriginalPostExitOriginalChild
import Collatz.Community.Ledger.OriginalSparseGapMeetingRealization
import Collatz.Community.Ledger.TriplingForwardBandResidual

/-! # Original sparse and residual horizons on the positive-center return

A strict child at center 35 forces an actual source drop and funded ordinary
visits on both original arms. These bounds exclude all but the least parameter
in each physical congruence class, with a stronger bound when sixteen cycle
laps can be omitted. -/
namespace CollatzConjecture.OriginalPostExitSparseHorizon

open Function
open TriplingMersenneSupport (S)
open TriplingProfile214ThickOriginalS (T)
open OriginalPairSparseInheritance (B X Y Z coordinates)
open OriginalGapTwoMeetingDescent (physical endpoints)
open OriginalPostExitOriginalChild (child traces child_trace)
open TriplingFullHorizonResidual (Residual4)

private theorem positions {g L u w v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^L*v)) :
    T^[(2*L+26)+(g+3+27)] (X u)=1+1594323*(3^L*v) ∧
    T^[(2*L+26)+(g+3+26)] (B u)=1+1594323*(3^L*v) ∧
    T^[(2*L+10)+(g+3+26)] (9*B u-1)=1+1769472*(3^L*v) := by
  have wp : 0<w := by
    by_contra! bad;rw [show w=0 by omega,Nat.mul_zero] at mass;omega
  obtain ⟨lo,hi⟩ := endpoints wp mass
  obtain ⟨tail₁,tail₂⟩ := traces near
  obtain ⟨last₁,last₂⟩ := child_trace L v
  have xstart : T^[27] (X u)=physical u+2 := by
    rw [show 27=7+20 by decide,iterate_add_apply,(OriginalPairSparseInheritance.shared u).1,
      OriginalSparseGapMeetingRealization.seventh]
    rfl
  have path := (OriginalSparseSourcePair.original_gap u).1
  simp only [Prod.mk.injEq] at path
  have bstart : T^[26] (B u)=physical u+2 := by rw [path.1];unfold physical;omega
  have upper : T^[26] (9*B u-1)=physical u := by
    change T^[26] (OriginalSinglePairReduction.upper (B u))=physical u
    rw [path.2];unfold physical;omega
  refine ⟨?_,?_,?_⟩
  · rw [iterate_add_apply _ (2*L+26) _,iterate_add_apply _ (g+3) 27,xstart,hi,tail₂,last₂]
  · rw [iterate_add_apply _ (2*L+26) _,iterate_add_apply _ (g+3) 26,bstart,hi,tail₂,last₂]
  · rw [iterate_add_apply _ (2*L+10) _,iterate_add_apply _ (g+3) 26,upper,lo,tail₁,last₁]

private theorem horizon_of_drop {u t : ℕ} (live : S (B u))
    (pos : 0<T^[t] (X u)) (drop : T^[t] (X u)<X u) : Nat.size (X u)<t := by
  by_contra! early
  have stopped := (OneFamilySparseNeverDrops.drops_iff (X u) (Nat.size (X u)) (X u)).mpr
    ⟨t,early,pos,drop⟩
  rw [(OriginalSparseReturnRaySupport.sparse_iff u).mp live] at stopped
  contradiction

/-- The advertised padded endpoint itself is already below the original
source. A genuine sparse parent must finish its horizon earlier. -/
theorem sparse_horizon {g L u w v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^L*v)) (price : 10*child L v<Z u)
    (live : S (B u)) : Nat.size (X u)<(g+3)+2*L+53 := by
  have x := (positions mass near).1
  have ratio : 6*Z u≤7*X u := by rw [(coordinates u).2.2.2,(coordinates u).2.2.1];omega
  change 10*(10+18874368*(3^L*v))<Z u at price
  have absent := horizon_of_drop live (t:=(2*L+26)+(g+3+27)) (by rw [x];omega) (by rw [x];omega)
  omega

/-- With sixteen or more prescribed laps the original source has already
dropped sixteen laps before the advertised endpoint. -/
theorem early_horizon {g p u w v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^(p+16)*v)) (price : 10*child (p+16) v<Z u)
    (live : S (B u)) : Nat.size (X u)<(g+3)+2*p+53 := by
  let q:=3^p*v
  have cut : 3^(g+1)*w=35+2^26*(4^p*(4^16*v)) := near.trans (by rw [pow_add];ring)
  have x := (positions mass cut).1
  have t : 3^p*(4^16*v)=4294967296*q := by dsimp only [q];ring
  have c : child (p+16) v=10+18874368*(43046721*q) := by
    dsimp only [child,q];rw [pow_add];ring
  rw [c] at price
  rw [t] at x
  have ratio : 6*Z u≤7*X u := by rw [(coordinates u).2.2.2,(coordinates u).2.2.1];omega
  have absent := horizon_of_drop live (t:=(2*p+26)+(g+3+27)) (by rw [x];omega) (by rw [x];omega)
  omega

private theorem accepted {u x t z : ℕ} (atTime : T^[t] x=z) (time : t≤(B u).log2+1)
    (pos : 0<z) (price : 196609*z≤B u) : ResistantTwoBlockNative.forwardCheck (B u) x=true := by
  apply List.any_eq_true.mpr
  refine ⟨t,List.mem_range.mpr (by omega),?_⟩
  apply decide_eq_true
  change 0<T^[t] x ∧ 196609*T^[t] x≤B u
  rw [atTime]
  exact ⟨pos,price⟩

/-- Both original arms reach the historical wallet at explicit clocks. -/
theorem residual_horizon {g L u w v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^L*v)) (price : 10*child L v<Z u)
    (res : Residual4 (B u)) : (B u).log2+1<(g+3)+2*L+52 := by
  by_contra! time
  obtain ⟨_,lo,hi⟩ := positions mass near
  have factor : 3000*Z u<B u := by rw [(coordinates u).2.2.2,(coordinates u).1];omega
  change 10*(10+18874368*(3^L*v))<Z u at price
  have lower := accepted (u:=u) lo (by omega) (by omega) (by omega)
  have upper := accepted (u:=u) hi (by omega) (by omega) (by omega)
  have row : 10+144*(B u/144)=B u := by rw [(coordinates u).1];omega
  have yes : TriplingFullHorizonResidual.test4 (B u/144)=true := by
    unfold TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
      TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    dsimp only
    rw [row]
    simp [lower,upper]
  change TriplingFullHorizonResidual.test4 (B u/144)=false at res
  exact Bool.noConfusion (res.symm.trans yes)

private theorem period (g L : ℕ) : 2^g*(2^26*4^L)=2^(g+26+2*L) := by
  rw [pow_add,pow_add,pow_mul];ring

/-- Only the initial 1/256 of a physical parameter period can contain a
genuine sparse parent on any strict return at this center. -/
theorem sparse_parameter {g L u w v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^L*v)) (price : 10*child L v<Z u)
    (live : S (B u)) : 256*u<2^g*(2^26*4^L) := by
  have time := sparse_horizon mass near price live
  have upper : X u<2^((g+3)+2*L+52) := Nat.size_le.mp (by omega)
  have floor : 2^37*u ≤ X u := by rw [(coordinates u).2.2.1];omega
  have scaled := floor.trans_lt upper
  rw [period]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^29)
  calc 2^29*(256*u) = 2^37*u := by ring
       _ < 2^((g+3)+2*L+52) := scaled
       _ = 2^29*2^(g+26+2*L) := by rw [←pow_add];congr 1;omega

/-- Sixteen prescribed laps remove forty high bits from the sole potential
genuine representative of the physical progression. -/
theorem early_parameter {g p u w v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^(p+16)*v)) (price : 10*child (p+16) v<Z u)
    (live : S (B u)) : 2^40*u<2^g*(2^26*4^(p+16)) := by
  have time := early_horizon mass near price live
  have upper : X u<2^((g+3)+2*p+52) := Nat.size_le.mp (by omega)
  have floor : 2^37*u ≤ X u := by rw [(coordinates u).2.2.1];omega
  rw [period]
  calc 2^40*u = 8*(2^37*u) := by ring
       _ < 8*2^((g+3)+2*p+52) := Nat.mul_lt_mul_of_pos_left (floor.trans_lt upper) (by decide)
       _ = 2^(g+26+2*(p+16)) := by
         rw [show (8:ℕ)=2^3 by decide,←pow_add];congr 1;omega

/-- A surviving historical residual must belong to the first 1/2^21 of
the physical period. -/
theorem residual_parameter {g L u w v : ℕ} (mass : physical u+3=2^(g+3)*w)
    (near : 3^(g+1)*w=35+2^26*(4^L*v)) (price : 10*child L v<Z u)
    (res : Residual4 (B u)) : 2^21*u<2^g*(2^26*4^L) := by
  have time := residual_horizon mass near price res
  have nz : B u≠0 := by rw [(coordinates u).1];omega
  have upper : B u<2^((g+3)+2*L+51) := (Nat.log2_lt nz).mp (by omega)
  have floor : 2^49*u≤B u := by rw [(coordinates u).1];omega
  rw [period]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^28)
  calc 2^28*(2^21*u) = 2^49*u := by ring
       _ < 2^((g+3)+2*L+51) := floor.trans_lt upper
       _ = 2^28*2^(g+26+2*L) := by rw [←pow_add];congr 1;omega

/-- Each fixed grade and lap count have at most one parameter with either
original membership condition and strict child price. -/
theorem unique {g L u u' w w' v v' : ℕ}
    (mass : physical u+3=2^(g+3)*w) (near : 3^(g+1)*w=35+2^26*(4^L*v))
    (price : 10*child L v<Z u) (old : S (B u) ∨ Residual4 (B u))
    (mass' : physical u'+3=2^(g+3)*w') (near' : 3^(g+1)*w'=35+2^26*(4^L*v'))
    (price' : 10*child L v'<Z u') (old' : S (B u') ∨ Residual4 (B u')) : u=u' := by
  let m:=2^g*(2^26*4^L)
  have small {s a d : ℕ} (hm : physical s+3=2^(g+3)*a) (hn : 3^(g+1)*a=35+2^26*(4^L*d))
      (hp : 10*child L d<Z s) (hs : S (B s) ∨ Residual4 (B s)) : s < m := by
    dsimp only [m]
    rcases hs with hs|hs
    · have := sparse_parameter hm hn hp hs;omega
    · have := residual_parameter hm hn hp hs;omega
  obtain ⟨r,_,key⟩ := OriginalPostExitOriginalChild.physical_class g L
  have au := (key u).mp ⟨w,v,mass,near.trans (by ring)⟩
  have av := (key u').mp ⟨w',v',mass',near'.trans (by ring)⟩
  exact (au.trans av.symm).eq_of_lt_of_lt (small mass near price old) (small mass' near' price' old')

#print axioms sparse_parameter
#print axioms residual_parameter
#print axioms early_parameter
#print axioms unique
end CollatzConjecture.OriginalPostExitSparseHorizon
