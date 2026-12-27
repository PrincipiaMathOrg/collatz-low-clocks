import Collatz.Community.Ledger.Row314ZeroCofinal
import Collatz.Community.Ledger.Row314Packed89
import Collatz.Community.Ledger.Row314SourcePrice
import Collatz.Community.Ledger.Row314OrbitSource

namespace CollatzConjecture.Row314RetainedStrict

open Row314ZeroCofinal (start top parameters survives_shape)
open OneFamilyRetainedSource (Keep live ForwardPaid Leaf step_odd)
open OneFamilyThirdRowSourceBypass (SStarAvoidThirdRow)
open Row314OnlyZero (buyer helper sizes incoming)
open Row314SourcePrice (Tracked)
open Row314OrbitSource (Orbit root_of invariant)
open Row314Packed (q0)
open TriplingOneFamilySparseRequests (RequestRay source parent)
open TriplingMersenneSupport (paperRequests)
open private affine_run Prefix prefix_ge odd_run survives from
  Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

set_option maxHeartbeats 30000000
set_option maxRecDepth 110000

abbrev row : Leaf := (4490,2,12)
abbrev issuer (t : ℕ) := 38939+11609505792*t

theorem receipt : row∈OneFamilyRetainedSource.rows ∧
    OneFamilyRetainedSource.term row=some (39,32) := by
  constructor
  · apply OneFamilyRetainedSource.sub_of_mem (p:=(1+4*49005,2,12)) (by decide)
    decide +kernel
  decide +kernel

theorem need {t : ℕ} (alive : live (issuer t)) : Keep (start t) := by
  refine .inr (.inr ⟨row,receipt.1,39,32,receipt.2,810+241864704*t,?_,?_,?_⟩)
  · unfold start
    omega
  · change live (59+48*(810+241864704*t))
    rw [show 59+48*(810+241864704*t)=issuer t by unfold issuer; omega]
    exact alive
  change 2*(59+48*(810+241864704*t)) ≤ 3*start t+1
  unfold start
  omega

theorem higher_prefix : Prefix 16 38939 11609505792 := by
  unfold Prefix
  decide +kernel

theorem higher_eq (t : ℕ) : shortcutStep^[16] (issuer t)=top t := by
  unfold issuer top
  rw [affine_run 16 38939 11609505792 t (by decide),
    show shortcutStep^[16] 38939=105259 by decide +kernel,
    show shortcutSlope 16 38939*(11609505792/2^16)=31381059609 by decide +kernel]

theorem kept_shape {t h : ℕ} (shape : top t+1=105260*2^h) : live (issuer t) := by
  have early (i : ℕ) (le : i≤16) : issuer t ≤ shortcutStep^[i] (issuer t) :=
    prefix_ge higher_prefix t i le
  have low := early 16 le_rfl
  rw [higher_eq] at low
  have twice : 2 * issuer t < top t := by unfold issuer top; omega
  have horizon : Nat.size (issuer t) ≤ h+16 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    change issuer t < 2^h*65536
    omega
  apply survives
  intro i hi
  by_cases small : i≤16
  · exact early i small
  let z := i-16
  have hz : z≤h := by dsimp [z]; omega
  have clock : i=z+16 := by dsimp [z]; omega
  let v := 105260*2^(h-z)
  have vp : 0<v := by unfold v; positivity
  have form : 2^z*v=105260*2^h := by
    unfold v
    rw [←Nat.mul_assoc,Nat.mul_comm (2^z) 105260,Nat.mul_assoc,←pow_add,
      Nat.add_sub_of_le hz]
  have eq : top t=2^z*v-1 := by omega
  rw [clock,Function.iterate_add_apply,higher_eq,eq,odd_run z _ vp]
  have ge := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) z)
  omega


theorem accepted {t : ℕ} (alive : live (start t)) (k : Keep (start t)) :
    SStarAvoidThirdRow (buyer t) := by
  have mem : q0∈paperRequests := by
    apply List.mem_append_left
    decide +kernel
  let j := 44+13436928*t
  have pe : parent q0 j=buyer t := by
    change 154+144*(44+13436928*t)=6490+1934917632*t
    omega
  have se : source q0 j=start t := by
    change 615+576*(44+13436928*t)=25959+7739670528*t
    omega
  have never (i : ℕ) : source q0 j ≠ SparseOwnerReturns.source i := by
    rw [se]
    unfold start SparseOwnerReturns.source
    omega
  refine ⟨q0,mem,j,by decide,pe,(sizes t).2.1,se.symm ▸ alive,se.symm ▸ k,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨i,eq⟩
    rw [se] at eq
    unfold start at eq
    omega
  · rintro ⟨m,_,eq⟩
    exact never m eq
  · rintro ⟨m,_,eq⟩
    exact never _ eq
  · rintro ⟨m,eq⟩
    exact never _ eq
  · rintro ⟨a,s,r,_,eq⟩
    exact never _ eq
  · rintro ⟨r,eq⟩
    exact never _ eq
  rintro ⟨a,s,r,_,eq⟩
  exact never _ eq

theorem removed (t : ℕ) : ¬Tracked (buyer t) := by
  rintro ⟨n,⟨h,_,q,mem,i,eq,addr⟩,_⟩
  have r := root_of h
  have f := eq.symm.trans (incoming q mem i t addr)
  obtain ⟨bp,_,_,hp,hk,ht⟩ := sizes t
  have arm : Orbit n (9*buyer t-1) := by
    rw [f]
    refine ⟨2,0,?_⟩
    change shortcutStep (shortcutStep (4*buyer t-1))=9*buyer t-1
    rw [step_odd (by omega : (4*buyer t-1)%2=1),
      show (3*(4*buyer t-1)+1)/2=6*buyer t-1 by omega,
      step_odd (by omega : (6*buyer t-1)%2=1)]
    omega
  have contact := (Row314OnlyZero.contact (invariant n) t).mp arm
  exact (not_le_of_gt (ht.trans_eq f.symm)) (r.least hp (.inr (.inl hk)) contact)

theorem strict :
    (∀ b, Tracked b → SStarAvoidThirdRow b ∧ ¬ForwardPaid b) ∧
    SStarAvoidThirdRow 6490 ∧ ¬ForwardPaid 6490 ∧ ¬Tracked 6490 := by
  refine ⟨?_,accepted (t:=0) ?_ (need ?_),Row314OnlyZero.first_unpaid,removed 0⟩
  · rintro b ⟨n,t⟩
    exact ⟨Row314SourcePrice.third t,t.1.2.1⟩
  · unfold live
    decide +kernel
  unfold live
  decide +kernel

theorem cofinal (M : ℕ) : ∃ c, M<c ∧ SStarAvoidThirdRow c ∧ ¬Tracked c := by
  obtain ⟨t,h,lt,shape⟩ := parameters M
  exact ⟨buyer t,by unfold buyer Row314OnlyZero.A Row314OnlyZero.S; omega,
    accepted (survives_shape shape) (need (kept_shape shape)),removed t⟩

#print axioms receipt
#print axioms need
#print axioms higher_eq
#print axioms kept_shape
#print axioms accepted
#print axioms removed
#print axioms strict
#print axioms cofinal
end CollatzConjecture.Row314RetainedStrict
