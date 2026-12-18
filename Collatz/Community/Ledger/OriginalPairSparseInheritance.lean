import Collatz.Community.Ledger.OriginalParentReturnWords
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
import Collatz.Community.Ledger.TriplingMersenneSupport

/-! # A shared source tail for a strictly smaller original sparse parent

On a progression of paper request 12210 the forward ordinary return reaches
a smaller parent on paper request 262. The two literal sources enter the
same ordinary tail at clocks 20 and 1. Their separate inclusive survival
conditions on that tail give both the cofinal joint construction and the
precise extra requirement for the smaller request.
-/

namespace CollatzConjecture.OriginalPairSparseInheritance

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open FullHorizonOccupancy OriginalParentReturnWords
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
open private drops_false_iff_stays from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

def firstRay : RequestRay := ⟨622335,497664,2041573258,1632586752⟩
def secondRay : RequestRay := ⟨181279,165888,1450234,1327104⟩

private def decode (r : ℕ × ℕ × String) := readRows r.1 r.2.1 (unpack r.2.2)

private theorem from_chunk {r : RequestRay} (j i : ℕ) (good : j<chunks.length)
    (entry : (decode (chunks[j]!))[i]?=some r) : r∈paperRequests := by
  have mem : chunks[j]!∈chunks := by rw [getElem!_pos chunks j good];exact List.getElem_mem good
  change r∈initialRequests ++ chunks.flatMap decode
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,mem,List.mem_of_getElem? entry⟩))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem first_mem : firstRay∈paperRequests :=
  from_chunk 190 48 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem second_mem : secondRay∈paperRequests :=
  from_chunk 4 4 (by decide +kernel) (by decide +kernel)

def B (u : ℕ) := parent firstRay (461016+524288*u)
def C (u : ℕ) := parent secondRay (1401920+1594323*u)
def X (u : ℕ) := source firstRay (461016+524288*u)
def Z (u : ℕ) := source secondRay (1401920+1594323*u)
def Y (u : ℕ) := 348842829359+396718580736*u

theorem coordinates (u : ℕ) :
    B u=752650655633290+855945643032576*u ∧ C u=1860495089914+2115832430592*u ∧
    X u=229431688959+260919263232*u ∧ Z u=232561886239+264479053824*u := by
  change 2041573258+1632586752*(461016+524288*u)=_ ∧
    1450234+1327104*(1401920+1594323*u)=_ ∧
    622335+497664*(461016+524288*u)=_ ∧
    181279+165888*(1401920+1594323*u)=_
  omega

theorem return_path (u : ℕ) :
    shortcutStep^[15] (B u)=C u ∧ shortcutStep^[15] (9*B u-1)=9*C u-1 ∧
    C u<B u ∧ B u<196609*C u ∧ (Meet (B u) (9*B u-1) ↔ Meet (C u) (9*C u-1)) := by
  let p := 22969075184+26121388032*u
  have e : physical.parent p=B u := by
    rw [(coordinates u).1];change 3978+32768*p=_;dsimp only [p];omega
  have f : physical.child p=C u := by
    rw [(coordinates u).2.1];change 10+81*p=_;dsimp only [p];omega
  have h := physical.endpoints p
  change (shortcutStep^[15] _,shortcutStep^[15] _)=(physical.child p,9*physical.child p-1) at h
  rw [e,f,Prod.mk.injEq] at h
  have meet := physical.meeting_iff p
  rw [e,f] at meet
  exact ⟨h.1,h.2,f ▸ e ▸ physical.smaller p,by rw [(coordinates u).1,(coordinates u).2.1];omega,meet⟩

/-- The returned parent misses the entrance residue of each of these two
words. A further original-pair descent therefore needs another entrance. -/
theorem next_entrance (u : ℕ) : C u%512=250 ∧
    (∀ t, C u≠physical.parent t) ∧ (∀ t, C u≠flipped.parent t) := by
  have phase : C u%512=250 := by rw [(coordinates u).2.1];omega
  refine ⟨phase,fun t hit => ?_,fun t hit => ?_⟩
  · change C u=3978+32768*t at hit;omega
  · change C u=185+512*t at hit;omega

/-- The ordinary sources agree from the displayed clocks onward. -/
theorem shared (u : ℕ) : shortcutStep^[20] (X u)=Y u ∧ shortcutStep^[1] (Z u)=Y u := by
  have a := shortcutIterate_add_pow 20 229431688959 (248832*u)
  have b := shortcutIterate_add_pow 1 232561886239 (132239526912*u)
  have px : 229431688959+2^20*(248832*u)=X u := by rw [(coordinates u).2.2.1];omega
  have pz : 232561886239+2^1*(132239526912*u)=Z u := by rw [(coordinates u).2.2.2];omega
  have ea : shortcutStep^[20] 229431688959=348842829359 ∧ shortcutSlope 20 229431688959=1594323 := by decide +kernel
  have eb : shortcutStep^[1] 232561886239=348842829359 ∧ shortcutSlope 1 232561886239=3 := by decide +kernel
  rw [px,ea.1,ea.2] at a
  rw [pz,eb.1,eb.2] at b
  unfold Y
  constructor <;> omega

def Above (floor length seed : ℕ) : Prop := ∀ i≤length, floor≤ shortcutStep^[i] seed

private theorem safe_prefix (u : ℕ) : Above (X u) 20 (X u) ∧ Above (Z u) 1 (Z u) := by
  have seed : X u ≡ 229431688959 [MOD 2^20] := by
    change X u%1048576=229431688959%1048576
    rw [(coordinates u).2.2.1];omega
  have tested : ∀ i : Fin 21, 2^i.val ≤ shortcutSlope i.val 229431688959 := by decide +kernel
  constructor
  · intro i hi
    exact prefix_no_drop (seed.of_dvd (pow_dvd_pow 2 hi)) (tested ⟨i,by omega⟩)
  · intro i hi
    interval_cases i
    · exact le_rfl
    · rw [(shared u).2,(coordinates u).2.2.2];unfold Y;omega

private theorem times (u : ℕ) : 20≤Nat.size (X u) ∧ 1≤Nat.size (Z u) := by
  constructor
  · apply Nat.lt_size.mpr
    rw [(coordinates u).2.2.1];change 524288≤_;omega
  · apply Nat.lt_size.mpr
    rw [(coordinates u).2.2.2];omega

private theorem survival_iff {x p y : ℕ} (pos : 0<x) (time : p≤Nat.size x)
    (pre : Above x p x) (sharedTail : shortcutStep^[p] x=y) :
    drops x (Nat.size x) x=false ↔ Above x (Nat.size x-p) y := by
  rw [drops_false_iff_stays _ _ _ pos]
  constructor
  · intro all i hi
    rw [←sharedTail,←iterate_add_apply];exact all _ (by omega)
  · intro tail i hi
    by_cases early : i≤p
    · exact pre i early
    · rw [show i=(i-p)+p by omega,iterate_add_apply,sharedTail]
      exact tail _ (by omega)

/-- The exact pointwise tests on the shared tail. -/
theorem tests (u : ℕ) :
    (drops (X u) (Nat.size (X u)) (X u)=false ↔ Above (X u) (Nat.size (X u)-20) (Y u)) ∧
    (drops (Z u) (Nat.size (Z u)) (Z u)=false ↔ Above (Z u) (Nat.size (Z u)-1) (Y u)) := by
  obtain ⟨px,pz⟩ := safe_prefix u
  obtain ⟨tx,tz⟩ := times u
  obtain ⟨sx,sz⟩ := shared u
  exact ⟨survival_iff (by rw [(coordinates u).2.2.1];omega) tx px sx,
    survival_iff (by rw [(coordinates u).2.2.2];omega) tz pz sz⟩

/-- The smaller physical parent's source has the higher floor and needs
nineteen or twenty more shared-tail steps than the original source. -/
theorem tail_gap (u : ℕ) : X u<Z u ∧ Z u<Y u ∧
    (Nat.size (Z u)-1=(Nat.size (X u)-20)+19 ∨
      Nat.size (Z u)-1=(Nat.size (X u)-20)+20) := by
  have ar : X u<Z u ∧ Z u<2*X u ∧ Z u<Y u := by
    rw [(coordinates u).2.2.1,(coordinates u).2.2.2];unfold Y;omega
  have low := Nat.size_le_size ar.1.le
  have high : Nat.size (Z u)≤Nat.size (X u)+1 := Nat.size_le.mpr (by
    rw [pow_succ]
    have lim := Nat.lt_size_self (X u)
    omega)
  have first := (times u).1
  exact ⟨ar.1,ar.2.2,by omega⟩

/-- Every surviving smaller request on this progression pulls back to a
surviving larger request. -/
theorem smaller_survival_pulls_back (u : ℕ)
    (child : drops (Z u) (Nat.size (Z u)) (Z u)=false) :
    drops (X u) (Nat.size (X u)) (X u)=false ∧ S (B u) ∧ S (C u) := by
  obtain ⟨less,_,gap⟩ := tail_gap u
  have earlier : Nat.size (X u)-20≤Nat.size (Z u)-1 := by omega
  have after := (tests u).2.mp child
  have original := (tests u).1.mpr (fun i hi => less.le.trans (after i (hi.trans earlier)))
  refine ⟨original,?_,?_⟩
  · apply sparse_of_request first_mem (by decide) _ original
    change B u%144=10;rw [(coordinates u).1];omega
  · apply sparse_of_request second_mem (by decide) _ child
    change C u%144=10;rw [(coordinates u).2.1];omega

private theorem size_pos {n : ℕ} (pos : 0<n) : Nat.size n=n.log2+1 := by
  have a := Nat.lt_size.mpr ((Nat.le_log2 pos.ne').mp (le_rfl : _≤_))
  have b := Nat.size_le.mpr ((Nat.log2_lt pos.ne').mp (Nat.lt_succ_self _))
  omega

/-- A shared full-horizon survivor supplies both literal sparse memberships. -/
theorem both_of_live (u : ℕ) (alive : Live (Y u)) : S (B u) ∧ S (C u) := by
  have g := tail_gap u
  have horizon : ∀ t≤Nat.size (Y u), Y u≤ shortcutStep^[t] (Y u) := by
    rw [size_pos alive.1];exact alive.2
  have small := g.2.1.le
  have available := Nat.size_le_size small
  have child := (tests u).2.mpr (fun t ht => small.trans (horizon t (by omega)))
  exact (smaller_survival_pulls_back u child).2

private theorem two_order : (396718580736:ℕ).factorization 2=10 := by
  rw [show (396718580736:ℕ)=2^10*387420489 by decide,
    Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,
    Nat.factorization_pow_self (by decide : Nat.Prime 2),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣387420489)]

/-- Cofinal simultaneous sparse membership before the physical tariff fits. -/
theorem cofinal_joint (bound : ℕ) :
    ∃ u, bound<B u ∧ S (B u) ∧ S (C u) ∧ C u<B u ∧ B u<196609*C u := by
  have pre : ∀ i≤(396718580736:ℕ).factorization 2, 2^i ≤ shortcutSlope i 348842829359 := by
    have tested : ∀ i : Fin 11, 2^i.val ≤ shortcutSlope i.val 348842829359 := by decide +kernel
    intro i hi;exact tested ⟨i,by rw [two_order] at hi;omega⟩
  obtain ⟨k,hk,growth⟩ := exists_odd_tail_length (Nat.log2 (348842829359+2*396718580736)+1) bound
  obtain ⟨u,lo,_,alive⟩ := witness_window 348842829359 396718580736 k (by decide) pre growth
  have big : k<u := Nat.lt_two_pow_self.trans_le lo
  have sparse := both_of_live u alive
  have path := return_path u
  exact ⟨u,by rw [(coordinates u).1];omega,sparse.1,sparse.2,path.2.2.1,path.2.2.2.1⟩

/-- At u=0 the parent survives its whole test and the proposed child source
drops at its 27th step. -/
theorem unequal_tests : S (B 0) ∧ drops (X 0) (Nat.size (X 0)) (X 0)=false ∧
    drops (Z 0) (Nat.size (Z 0)) (Z 0)=true ∧
    shortcutStep^[27] (Z 0)=223763882344 ∧ 223763882344<Z 0 := by
  have yes : drops (X 0) (Nat.size (X 0)) (X 0)=false := by decide +kernel
  exact ⟨sparse_of_request first_mem (by decide) (by decide +kernel) yes,yes,by decide +kernel⟩

#print axioms tests
#print axioms smaller_survival_pulls_back
#print axioms cofinal_joint
#print axioms unequal_tests

end CollatzConjecture.OriginalPairSparseInheritance
