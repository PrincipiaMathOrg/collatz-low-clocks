import Collatz.Community.Ledger.OriginalSharedTowerDonorSurvival
import Collatz.Community.Ledger.OriginalFiniteGateReduction

/-! # The upper donor supplies its own smaller original gate

At height fifty, the 66-step donor inherits survival from the physical source.
One of its published requests has a lower arm on the donor's trajectory. Its
upper arm reaches an affordable value at clock 68. This crosses one strictly
smaller sparse pair in the original induction.
-/
namespace CollatzConjecture.OriginalSharedTowerRequestCrossing

open Function FullHorizonOccupancy
open OriginalFourthSharedTowerReduction (lowerStart upperStart)
open OriginalSharedTowerInputs (Physical)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper Q Invariant)
open OriginalTwoDonorInterval (Affordable)
open OriginalFiniteGateReduction (Earlier)
open TriplingMersenneSupport (S paperRequests)
open TriplingOneFamilySparseRequests (RequestRay source parent drops)
open OneFamilyChainEndToEnd (V)
open private from_chunk from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private of_meet sym trans from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 130000

private theorem unit_bits {B u : ℕ} (mass : 8192*B+25=3^50*u) : u%128=81 := by
  have base : 8192*B+25 ≡ 25 [MOD 128] := by
    rw [show 8192*B+25=25+128*(64*B) by ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
  have lift : 3^50*u ≡ 3^50*81 [MOD 128] := by
    rw [←mass]
    exact base.trans (by decide +kernel : 25 ≡ 3^50*81 [MOD 128])
  exact Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime 128 (3^50)) lift

private theorem scales {B C Y u : ℕ} (mass : 8192*B+25=3^50*u)
    (definition : Y+1=2^49*u) (affine : 3*C=4096*Y+1278) (pos : 1≤u) :
    114*C<B ∧ B<115*C := by
  norm_num1 at mass definition
  constructor <;> linarith only [mass,definition,affine,pos]

private theorem unit_pos {B u : ℕ} (mass : 8192*B+25=3^50*u) : 0<u := by
  cases u with
  | zero => simp only [Nat.mul_zero] at mass;omega
  | succ u => exact Nat.succ_pos u

private theorem smaller_price {B u : ℕ} (mass : 8192*B+25=3^50*u) :
    196609*lowerStart 50 u≤B := by
  have le : lowerStart 50 u≤4398046511104*u := Nat.sub_le .. 
  have pos:=unit_pos mass
  norm_num1 at mass
  linarith only [mass,le,pos]

private theorem opposite_price {B u d : ℕ} (mass : 8192*B+25=3^50*u) (form : u=81+128*d) :
    196609*(31660587132960752+50031545098999707*d)≤B := by
  norm_num1 at mass
  linarith only [mass,form,Nat.zero_le d]

def ray : RequestRay := ⟨514047,497664,701845930,679477248⟩
set_option maxHeartbeats 3500000 in
theorem ray_mem : ray∈paperRequests :=
  from_chunk 194 33 (by decide +kernel) (by decide +kernel)

def child (t : ℕ) := parent ray t

theorem child_line (t : ℕ) : 3*child t=4096*source ray t+1278 := by
  change 3*(701845930+679477248*t)=4096*(514047+497664*t)+1278
  ring

private theorem lower_to_donor (t : ℕ) : T^[13] (child t)=T (source ray t) := by
  have lo : child t=4522+2^13*(85674+82944*t) := by
    change 701845930+679477248*t=4522+8192*(85674+82944*t)
    ring
  rw [lo,shortcutIterate_add_pow,show T^[13] 4522=5 by decide +kernel,
    show shortcutSlope 13 4522=9 by decide +kernel]
  change _=T (514047+497664*t)
  have odd : ¬Even (514047+497664*t) := by rw [Nat.even_iff];omega
  rw [shortcutStep,ite_eq_right odd]
  omega

private theorem advance {x y j s : ℕ} (h : T^[j] x=T^[s] y) (d : ℕ) :
    T^[d+j] x=T^[d+s] y :=
  (iterate_add_apply T d j x).trans ((congrArg (T^[d]) h).trans (iterate_add_apply T d s y).symm)

/-- These are ordinary dynamics on both sides of a single earlier original gate. -/
structure Crossing (B C : ℕ) : Prop where
  sparse : S C
  earlier : Earlier V B C
  scale : 114*C<B ∧ B<115*C
  contact : T^[78] C=T^[4] (upper B)
  paid : 0<T^[68] (upper C) ∧ 196609*T^[68] (upper C)≤B
  lower : Affordable B B

/-- For every physical parent on this cofactor class, the explicit requested
parent has size between B/115 and B/114. -/
theorem crossing_of_live {B u : ℕ} (binary : B%128=106) (sp : S B) (mass : 8192*B+25=3^50*u)
    (trits : u%243=218) (live : drops (upperStart 50 u) (upperStart 50 u).size (upperStart 50 u)=false) :
    ∃ t,source ray t=upperStart 50 u ∧ Crossing B (child t) := by
  let k:=u/243
  let t:=246598286887+274877906944*k
  have sourceEq : source ray t=upperStart 50 u := by
    have form : u=218+243*k := (Nat.mod_add_div u 243).symm.trans (congrArg (fun r=>r+243*k) trits)
    change 514047+497664*t=562949953421312*u-1
    rw [form]
    dsimp only [t]
    rw [show 562949953421312*(218+243*k)=(514047+497664*(246598286887+274877906944*k))+1 by ring,
      Nat.add_sub_cancel]
  have line : 3*child t=4096*(upperStart 50 u)+1278 := by
    rw [←sourceEq];exact child_line t
  rw [←sourceEq] at live
  have profile : child t%144=10 := by
    change (701845930+679477248*t)%144=10
    rw [Nat.add_mod,Nat.mul_mod,show 679477248%144=0 by decide,zero_mul];rfl
  have sparse : S (child t) := TriplingOneFamilySparseRequests.sparse_of_request ray_mem
    (by decide : 0<ray.parentStride) profile live
  have unit:=unit_pos mass
  have power : upperStart 50 u+1=2^49*u := Nat.sub_add_cancel (Nat.mul_pos (by decide) unit)
  have price := scales mass power line unit
  have pos : 0<child t := Nat.add_pos_left (by decide : 0<701845930) _
  have old : Earlier V B (child t) := by
    have address : child t ≡ 10 [MOD 144] := profile
    refine ⟨pos,address.of_dvd (by decide : 9∣144),?_⟩
    have lowRank : V (child t)=child t := TriplingOneFamilySparseRequests.rank_at_sparse sparse
    have highRank : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse sp
    rw [lowRank,highRank]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<114)).trans_lt price.1
  have paths:=OriginalFourthSharedTowerReduction.paired binary (by decide : 8≤50) mass
  have upperHit := lower_to_donor t
  rw [sourceEq] at upperHit
  have shortPath : T^[13] (child t)=T^[1] (upperStart 50 u) := upperHit
  have later := advance shortPath 65
  have finish : T^[66] (upperStart 50 u)=T^[4] (upper B) := paths.upper_hit
  have atUpper : T^[78] (child t)=T^[4] (upper B) := later.trans finish
  have tail:=unit_bits mass
  let d:=u/128
  have ud : u=81+128*d := (Nat.mod_add_div u 128).symm.trans (congrArg (fun r=>r+128*d) tail)
  have opposite : upper (child t)=560319851238927621881+2^68*(3*d) := by
    norm_num1 at power
    change 9*child t-1=560319851238927621881+295147905179352825856*(3*d)
    have exactLine : 9*child t=(560319851238927621881+295147905179352825856*(3*d))+1 := by
      linarith only [line,power,ud]
    rw [exactLine,Nat.add_sub_cancel]
  have out : T^[68] (upper (child t))=31660587132960752+50031545098999707*d := by
    rw [opposite,shortcutIterate_add_pow,
      show T^[68] 560319851238927621881=31660587132960752 by decide +kernel,
      show shortcutSlope 68 560319851238927621881=16677181699666569 by decide +kernel]
    ring
  have pay : 0<T^[68] (upper (child t)) ∧ 196609*T^[68] (upper (child t))≤B := by
    rw [out]
    exact ⟨Nat.add_pos_left (by decide) _,opposite_price mass ud⟩
  have cash:=smaller_price mass
  have lower : Affordable B B := ⟨lowerStart 50 u,paths.lower_pos,cash,62,7,paths.lower⟩
  exact ⟨t,sourceEq,⟨sparse,old,price,atUpper,pay,lower⟩⟩

/-- A live row-zero source gives the donor survival needed to use the request. -/
theorem crossing {B u : ℕ} (ph : Physical B) (mass : 8192*B+25=3^50*u) (trits : u%243=218) :
    ∃ t,source ray t=upperStart 50 u ∧ Crossing B (child t) :=
  crossing_of_live ph.binary ph.sparse mass trits (OriginalSharedTowerDonorSurvival.physical ph (by decide) mass)

theorem Crossing.step {B C : ℕ} (w : Crossing B C) (sp : S B) {I : ℕ→Prop}
    (inv : Invariant I) (below : TriplingAgreementBelowWith V I B) : Q I B := by
  have gate:=below C w.earlier.1 w.earlier.2.1 w.earlier.2.2
  have hit:=of_meet inv (show Meet C (upper B) from ⟨78,4,w.contact⟩)
  have other : Affordable B (upper C) := ⟨T^[68] (upper C),w.paid.1,w.paid.2,0,68,iterate_zero_apply T _⟩
  exact (w.lower.label sp inv below).trans ((other.label sp inv below).symm.trans (gate.symm.trans hit))

/-- Once the smaller original pair meets, the remaining ordinary comparison
is between the two affordable representatives. -/
theorem Crossing.meeting_iff {B C L : ℕ} (w : Crossing B C) (left : Meet B L)
    (child_meets : Meet C (upper C)) : Meet B (upper B) ↔ Meet L (T^[68] (upper C)) := by
  have up : Meet (upper B) (T^[68] (upper C)) :=
    trans (sym (show Meet C (upper B) from ⟨78,4,w.contact⟩))
      (trans child_meets (show Meet (upper C) (T^[68] (upper C)) from ⟨68,0,(iterate_zero_apply T _).symm⟩))
  exact ⟨fun h=>trans (sym left) (trans h up),fun h=>trans left (trans h (sym up))⟩

#print axioms crossing
#print axioms Crossing.step
#print axioms Crossing.meeting_iff
end CollatzConjecture.OriginalSharedTowerRequestCrossing
