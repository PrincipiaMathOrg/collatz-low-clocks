import Collatz.Community.Ledger.OriginalDisjointCycleInduction
import Collatz.Community.Ledger.OriginalTransientUpperCyclePrice

/-! # Heights of the physical paths giving the two original-pair reductions

A check along a single affine class bounds every intermediate iterate.
Its bound propagates through any number of edges with the same comparison
scale, including edges that return to a positive clock on the outer arm.
-/
namespace CollatzConjecture.OriginalSeparatedRunHeights

open Function
open OriginalSeparatedCycleBlocks (Parameters Certified Node Run bounds)
open OriginalSinglePairReduction (upper)
open OriginalExpandingPairDescent (fee)
open private shortcutStep_add_double from Collatz.Ledger.MixedResiduesMore
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1800

/-- The height includes the start and both endpoints. -/
def Bounded (x n ceiling : ℕ) : Prop := ∀ i≤n, T^[i] x≤ceiling

private def check (A D : ℕ) : ℕ→ℕ→ℕ→Bool
  | 0,a,d => decide (a≤A ∧ d≤D)
  | n+1,a,d => decide (a≤A ∧ d≤D ∧ 2∣d) &&
      check A D n (T a) ((if Even a then 1 else 3)*(d/2))

private theorem check_sound {A D n a d : ℕ} (yes : check A D n a d=true) (t : ℕ) :
    Bounded (a+d*t) n (A+D*t) := by
  induction n generalizing a d with
  | zero =>
    obtain ⟨l,r⟩ : a≤A ∧ d≤D := of_decide_eq_true yes
    intro i scope
    have eqn : i=0 := by omega
    simpa [eqn] using Nat.add_le_add l (Nat.mul_le_mul_right t r)
  | succ n ih =>
    obtain ⟨first,tail⟩:=Bool.and_eq_true_iff.mp yes
    obtain ⟨l,r,dbl⟩ : a≤A ∧ d≤D ∧ 2∣d := of_decide_eq_true first
    intro i scope
    cases i with
    | zero => exact Nat.add_le_add l (Nat.mul_le_mul_right t r)
    | succ i =>
      have eqn : T (a+d*t)=T a+((if Even a then 1 else 3)*(d/2))*t := by
        obtain ⟨e,rfl⟩:=dbl
        rw [Nat.mul_assoc,shortcutStep_add_double,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.mul_assoc]
      rw [iterate_succ_apply,eqn]
      exact ih tail i (by omega)

private theorem from_check {X K r d n : ℕ} (physical : ∃ t, X=r+d*t)
    (cert : check (K*r) (K*d) n r d=true) : Bounded X n (K*X) := by
  obtain ⟨t,rfl⟩:=physical
  simpa only [Nat.mul_add,Nat.mul_assoc] using check_sound cert t

private theorem binary_child {A G q P C r : ℕ} (edge : G*C+q=A*P) (phase : P%16=10)
    (cop : Nat.Coprime (16*A) G) (small : r<16*A)
    (res : A*10 ≡ G*r+q [MOD 16*A]) : ∃ t, C=r+(16*A)*t := by
  have repr : P=10+16*(P/16) := by omega
  have base : G*C+q ≡ A*10 [MOD 16*A] := by
    rw [edge,repr,Nat.mul_add,show A*(16*(P/16))=(16*A)*(P/16) by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have near : C ≡ r [MOD 16*A] :=
    Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' q (base.trans res))
  refine ⟨C/(16*A),?_⟩
  have e:=Nat.mod_add_div C (16*A)
  change C%(16*A)=r%(16*A) at near
  rw [near,Nat.mod_eq_of_lt small] at e
  exact e.symm

private abbrev seed290 : ℕ :=
  7486526941724109881468123067128937451951822707998538731371366223892147374099820873739066
private abbrev seed328 : ℕ :=
  2529214004320908253250269916177173442515435884029827353572183915310878585978432183784350498997627706

private theorem high_class {C r d : ℕ} (rp : 0<r) (child : ∃ t, C=r+d*t) :
    ∃ t, upper C=upper r+(9*d)*t := by
  obtain ⟨t,rfl⟩:=child
  refine ⟨t,?_⟩
  unfold upper
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

private theorem lap290 {P C : ℕ} (edge : OriginalDisjointCycleChart.Edge P C) (phase : P%16=10) :
    Bounded C 292 (588*C) ∧ Bounded (upper C) 290 (4*upper C) := by
  have child:=binary_child (r:=seed290) edge phase (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨from_check child (by decide +kernel),from_check (high_class (by decide : 0<seed290) child) (by decide +kernel)⟩

private theorem lap328 {P C : ℕ} (edge : OriginalTransientUpperCycleChart.Edge P C) (phase : P%16=10) :
    Bounded C 328 (1934*C) ∧ Bounded (upper C) 332 (323*upper C) := by
  have child:=binary_child (r:=seed328) edge phase (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨from_check child (by decide +kernel),from_check (high_class (by decide : 0<seed328) child) (by decide +kernel)⟩

private theorem double (x i : ℕ) : T^[i] x≤2^i*x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have step : T x≤2*x := by unfold shortcutStep;split <;> omega
    rw [iterate_succ_apply,pow_succ,Nat.mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ step)

/-- Each lap bounds the whole return starting from the unshifted child.
Consequently the offset is paid once, even on an arbitrarily long run. -/
private theorem concatenate {f : Parameters} {lo hi H k P Z e K : ℕ} (cert : Certified f lo hi)
    (way : Run f H k P Z) (arm : ℕ→ℕ) (mono : Monotone arm) (enough : 2^e≤K)
    (visit : ∀ {H k P Z}, Run f H k P Z → T^[f.period*k+e] (arm Z)=T^[e] (arm P))
    (lap : ∀ {P C}, f.Edge P C → P%16=10 → Bounded (arm C) (f.period+e) (K*arm C)) :
    Bounded (arm Z) (f.period*k+e) (K*arm P) := by
  induction way with
  | zero last =>
    intro i scope
    have le : i≤e := by simpa using scope
    exact (double _ _).trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) le).trans enough))
  | @succ k P C Z root edge tail ih =>
    intro i scope
    have money : K*arm C ≤ K*arm P := Nat.mul_le_mul_left K (mono (bounds cert edge tail.first.large).1.le)
    by_cases early : i≤f.period*k+e
    · exact (ih _ early).trans money
    · let r:=i-(f.period*k+e)
      have split : i=r+(f.period*k+e) := by dsimp only [r];omega
      have small : r+e≤f.period+e := by rw [Nat.mul_succ] at scope;omega
      have ph:=root.profile
      have cap:=lap edge (by omega : P%16=10)
      rw [split,iterate_add_apply,visit tail,←iterate_add_apply]
      exact (cap _ small).trans money

private theorem upper_mono : Monotone upper := by intro x y h;unfold upper;omega

theorem run290 {H k P Z : ℕ} (way : OriginalDisjointCycleTerminal.Run H k P Z) :
    Bounded Z (290*k+2) (588*P) ∧ Bounded (upper Z) (290*k) (4*upper P) := by
  have cert:=OriginalDisjointCycleTerminal.certified
  exact ⟨concatenate (e:=2) cert way id monotone_id (by decide) (fun w=>w.lower_clock cert)
      (fun edge phase=>(lap290 edge phase).1),
    concatenate (e:=0) cert way upper upper_mono (by decide) (fun w=>w.upper_clock cert)
      (fun edge phase=>(lap290 edge phase).2)⟩

theorem run328 {H k P Z : ℕ} (way : OriginalTransientUpperCycleTerminal.Run H k P Z) :
    Bounded Z (328*k) (1934*P) ∧ Bounded (upper Z) (328*k+4) (323*upper P) := by
  have cert:=OriginalTransientUpperCycleTerminal.certified
  exact ⟨concatenate (e:=0) cert way id monotone_id (by decide) (fun w=>w.lower_clock cert)
      (fun edge phase=>(lap328 edge phase).1),
    concatenate (e:=4) cert way upper upper_mono (by decide) (fun w=>w.upper_clock cert)
      (fun edge phase=>(lap328 edge phase).2)⟩

#print axioms run290
#print axioms run328
end CollatzConjecture.OriginalSeparatedRunHeights
