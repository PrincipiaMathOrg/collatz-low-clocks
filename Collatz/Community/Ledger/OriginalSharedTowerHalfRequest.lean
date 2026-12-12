import Collatz.Community.Ledger.OriginalFourthSharedTowerReduction
import Collatz.Community.Ledger.OriginalSharedTowerDonorSurvival

/-! # Earlier sparse comparisons paid by the height-fifty upper donor

At one ternary address, the other arm of the requested comparison reaches half
the donor plus one half. At a second address a three-step nonfalling predecessor
supplies the request, and the requested parent itself is already affordable.
-/

namespace CollatzConjecture.OriginalSharedTowerHalfRequest

open Function FullHorizonOccupancy
open TriplingOneFamilySparseRequests (RequestRay source parent drops)
open TriplingMersenneSupport (S paperRequests)
open OriginalFourthSharedTowerReduction (upperStart lowerStart)
open OriginalSinglePairReduction (Q upper Invariant)
open OriginalTwoDonorInterval (Affordable)
open OneFamilyChainEndToEnd (V)
open private from_chunk from Collatz.Community.Ledger.OriginalPairSparseInheritance
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

def halfRay : RequestRay := ⟨68607,41472,975754,589824⟩
def predecessorRay : RequestRay := ⟨722715,497664,214138,147456⟩

theorem half_mem : halfRay∈paperRequests :=
  from_chunk 0 39 (by decide +kernel) (by decide +kernel)

theorem predecessor_mem : predecessorRay∈paperRequests :=
  from_chunk 4 53 (by decide +kernel) (by decide +kernel)

theorem half_trace (t : ℕ) :
    T^[10] (upper (parent halfRay t))=T^[3] (source halfRay t) ∧
    2*T^[8] (parent halfRay t)=source halfRay t+1 := by
  have lo : parent halfRay t=975754+2^8*(2304*t) := by
    change 975754+589824*t=_;ring
  have hi : upper (parent halfRay t)=8781785+2^10*(5184*t) := by
    change 9*(975754+589824*t)-1=_;omega
  have src : source halfRay t=68607+2^3*(5184*t) := by
    change 68607+41472*t=_;ring
  constructor
  · rw [hi,src,shortcutIterate_add_pow,shortcutIterate_add_pow,
      show T^[10] 8781785=231551 by decide +kernel,show shortcutSlope 10 8781785=27 by decide +kernel,
      show T^[3] 68607=231551 by decide +kernel,show shortcutSlope 3 68607=27 by decide +kernel]
  · rw [lo,shortcutIterate_add_pow,show T^[8] 975754=34304 by decide +kernel,
      show shortcutSlope 8 975754=9 by decide +kernel]
    change 2*(34304+9*(2304*t))=(68607+41472*t)+1
    ring

def oldDonor (t : ℕ) := 813055+559872*t

theorem predecessor_trace (t : ℕ) :
    T^[3] (source predecessorRay t)=oldDonor t ∧
    T^[7] (upper (parent predecessorRay t))=T^[4] (source predecessorRay t) ∧
    27*parent predecessorRay t=8*source predecessorRay t+6 := by
  have s3 : source predecessorRay t=722715+2^3*(62208*t) := by
    change 722715+497664*t=_;ring
  have s4 : source predecessorRay t=722715+2^4*(31104*t) := by
    change 722715+497664*t=_;ring
  have hi : upper (parent predecessorRay t)=1927241+2^7*(10368*t) := by
    change 9*(214138+147456*t)-1=_;omega
  refine ⟨?_,?_,?_⟩
  · rw [s3,shortcutIterate_add_pow,show T^[3] 722715=813055 by decide +kernel,
      show shortcutSlope 3 722715=9 by decide +kernel];unfold oldDonor;ring
  · rw [hi,s4,shortcutIterate_add_pow,shortcutIterate_add_pow,
      show T^[7] 1927241=1219583 by decide +kernel,show shortcutSlope 7 1927241=81 by decide +kernel,
      show T^[4] 722715=1219583 by decide +kernel,show shortcutSlope 4 722715=27 by decide +kernel]
    ring
  · change 27*(214138+147456*t)=8*(722715+497664*t)+6
    ring

theorem predecessor_live {t : ℕ} (old : drops (oldDonor t) (oldDonor t).size (oldDonor t)=false) :
    drops (source predecessorRay t) (source predecessorRay t).size (source predecessorRay t)=false := by
  have lt : source predecessorRay t<oldDonor t := by change 722715+497664*t<813055+559872*t;omega
  have near : source predecessorRay t ≡ 3 [MOD 2^3] := by
    change (722715+497664*t)%8=3;omega
  have rates : ∀ i : Fin 4, 2^i.val ≤ shortcutSlope i.val 3 := by decide +kernel
  have head (i : ℕ) (hi : i≤3) := prefix_no_drop (near.of_dvd (pow_dvd_pow 2 hi)) (rates ⟨i,by omega⟩)
  have size:=Nat.size_le_size lt.le
  exact OriginalRowZeroInheritedCallback.inherited (j:=3) (t:=0) lt old (predecessor_trace t).1 head (by omega)

/-- The upper contact is literal, while the lower arm pays the original fee
at its indicated clock. -/
structure Gate (B C clock payClock : ℕ) : Prop where
  sparse : S C
  smaller : C<B
  upper_hit : T^[clock] (upper C)=T^[4] (upper B)
  paid : 0<T^[payClock] C ∧ 196609*T^[payClock] C≤B

private theorem half_price {B u t d : ℕ} (mass : 8192*B+25=3^50*u)
    (eqn : 68607+41472*t=562949953421312*u-1) (pay : 2*d=68607+41472*t+1) :
    975754+589824*t<B ∧ 0<d ∧ 196609*d≤B := by
  have pos : 0<u := by
    by_contra! hu
    rw [show u=0 by omega,Nat.mul_zero] at mass
    omega
  have prod : 0<562949953421312*u := Nat.mul_pos (by decide) pos
  have eq := (congrArg (·+1) eqn).trans (Nat.sub_add_cancel prod)
  norm_num1 at mass
  refine ⟨?_,?_,?_⟩ <;> linarith only [mass,eq,pay,pos,Nat.zero_le t]

private theorem predecessor_price {B u t : ℕ} (mass : 8192*B+25=3^50*u)
    (eqn : 813055+559872*t=562949953421312*u-1) :
    214138+147456*t<B ∧ 0<214138+147456*t ∧ 196609*(214138+147456*t)≤B := by
  have pos : 0<u := by
    by_contra! hu
    rw [show u=0 by omega,Nat.mul_zero] at mass
    omega
  have prod : 0<562949953421312*u := Nat.mul_pos (by decide) pos
  have eq := (congrArg (·+1) eqn).trans (Nat.sub_add_cancel prod)
  norm_num1 at mass
  refine ⟨?_,by positivity,?_⟩ <;> linarith only [mass,eq,pos,Nat.zero_le t]

theorem half_of_live {B u : ℕ} (binary : B%128=106) (mass : 8192*B+25=3^50*u)
    (trits : u%81=32)
    (live : drops (upperStart 50 u) (upperStart 50 u).size (upperStart 50 u)=false) :
    ∃ t, source halfRay t=upperStart 50 u ∧ Gate B (parent halfRay t) 73 8 := by
  let k:=u/81
  let t:=434374964058+1099511627776*k
  have form : u=32+81*k := by simpa only [k,trits] using (Nat.mod_add_div u 81).symm
  have eqn : source halfRay t=upperStart 50 u := by
    change 68607+41472*t=562949953421312*u-1
    rw [form];dsimp only [t]
    rw [show 562949953421312*(32+81*k)=68607+41472*(434374964058+1099511627776*k)+1 by ring,
      Nat.add_sub_cancel]
  have ph : parent halfRay t%144=10 := by
    change (975754+589824*t)%144=10
    rw [Nat.add_mod,Nat.mul_mod,show 589824%144=0 by decide,zero_mul];rfl
  rw [←eqn] at live
  have sp : S (parent halfRay t) := TriplingOneFamilySparseRequests.sparse_of_request half_mem
    (by decide : 0<halfRay.parentStride) ph live
  have contacts:=OriginalFourthSharedTowerReduction.paired binary (by decide : 8≤50) mass
  have pay:= (half_trace t).2
  have hit : T^[73] (upper (parent halfRay t))=T^[4] (upper B) := by
    rw [show 73=63+10 by decide,iterate_add_apply,(half_trace t).1,eqn,←iterate_add_apply,
      show 63+3=66 by decide]
    exact contacts.upper_hit
  obtain ⟨small,funded⟩:=half_price mass eqn pay
  exact ⟨t,eqn,sp,small,hit,funded⟩

theorem predecessor_of_live {B u : ℕ} (binary : B%128=106) (mass : 8192*B+25=3^50*u)
    (trits : u%2187=1645)
    (live : drops (upperStart 50 u) (upperStart 50 u).size (upperStart 50 u)=false) :
    ∃ t, oldDonor t=upperStart 50 u ∧ Gate B (parent predecessorRay t) 72 0 := by
  let k:=u/2187
  let t:=1654043555272+2199023255552*k
  have form : u=1645+2187*k := by simpa only [k,trits] using (Nat.mod_add_div u 2187).symm
  have eqn : oldDonor t=upperStart 50 u := by
    change 813055+559872*t=562949953421312*u-1
    rw [form];dsimp only [t]
    rw [show 562949953421312*(1645+2187*k)=813055+559872*(1654043555272+2199023255552*k)+1 by ring,
      Nat.add_sub_cancel]
  have ph : parent predecessorRay t%144=10 := by
    change (214138+147456*t)%144=10
    rw [Nat.add_mod,Nat.mul_mod,show 147456%144=0 by decide,zero_mul];rfl
  rw [←eqn] at live
  have sp : S (parent predecessorRay t) := TriplingOneFamilySparseRequests.sparse_of_request predecessor_mem
    (by decide : 0<predecessorRay.parentStride) ph (predecessor_live live)
  have contacts:=OriginalFourthSharedTowerReduction.paired binary (by decide : 8≤50) mass
  have hit : T^[72] (upper (parent predecessorRay t))=T^[4] (upper B) := by
    rw [show 72=65+7 by decide,iterate_add_apply,(predecessor_trace t).2.1,
      show 4=1+3 by decide,iterate_add_apply,(predecessor_trace t).1,eqn,←iterate_add_apply,
      show 65+1=66 by decide]
    exact contacts.upper_hit
  obtain ⟨small,funded⟩:=predecessor_price mass eqn
  exact ⟨t,eqn,sp,small,hit,funded⟩

theorem half {B u : ℕ} (p : OriginalSharedTowerInputs.Physical B)
    (mass : 8192*B+25=3^50*u) (trits : u%81=32) :
    ∃ t, source halfRay t=upperStart 50 u ∧ Gate B (parent halfRay t) 73 8 :=
  half_of_live p.binary mass trits (OriginalSharedTowerDonorSurvival.physical p (by decide) mass)

theorem predecessor {B u : ℕ} (p : OriginalSharedTowerInputs.Physical B)
    (mass : 8192*B+25=3^50*u) (trits : u%2187=1645) :
    ∃ t, oldDonor t=upperStart 50 u ∧ Gate B (parent predecessorRay t) 72 0 :=
  predecessor_of_live p.binary mass trits (OriginalSharedTowerDonorSurvival.physical p (by decide) mass)

theorem Gate.step {B C c p : ℕ} (g : Gate B C c p) (sp : S B) (lo : Affordable B B)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  have ph := TriplingOneFamilySparseRequests.sparse_profile g.sparse
  apply OriginalRowZeroInheritedCallback.affordable_step sp g.sparse g.smaller
    (by omega) (by omega) ⟨c,4,g.upper_hit⟩ _ lo inv below
  exact ⟨_,g.paid.1,g.paid.2,0,p,rfl⟩

#print axioms half
#print axioms predecessor
#print axioms Gate.step
end CollatzConjecture.OriginalSharedTowerHalfRequest
