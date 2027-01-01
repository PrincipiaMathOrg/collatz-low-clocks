import Collatz.Community.Ledger.OriginalDonorAffineRays

/-! # Ordinary donors that contract by a factor between two and seven

For a fixed halving tail m, choose the least k at which the odd prefix
of length 3k pays a factor of two. Its previous length gives an upper
bound on the contraction. This rule uses the ordinary donor start and
its forward word, independently of the auxiliary upper arm.
-/
namespace CollatzConjecture.OriginalSlowDonorRay

open OriginalDonorAffineRays (Ray Address)
open OriginalPositiveCenterTwoBlock (word lower_route even_clock address_class word_counts)
open TriplingPhysicalBitHorizonWords (Route itinerary)
open Function
local notation "T" => shortcutStep

private def fit (m k : ℕ) : Prop := 2*(8^k*2^m)≤27^k

instance (m k : ℕ) : Decidable (fit m k) := by unfold fit;infer_instance

/-- The factor-two crossing is within a single step in k. The inequality
on the length also supplies enough ternary digits for the next lift. -/
theorem crossing (m : ℕ) : ∃ k, m+1≤3*k ∧ 2*2^(3*k+m)≤3^(3*k) ∧
    4*3^(3*k)<27*2^(3*k+m) := by
  have someK : ∃ k, fit m k := by
    refine ⟨m+1,?_⟩
    change 2*(8^(m+1)*2^m)≤27^(m+1)
    calc _=8^(m+1)*2^(m+1) := by rw [pow_succ (2:ℕ) m];ring
         _=16^(m+1) := by rw [←mul_pow];rfl
         _≤27^(m+1) := Nat.pow_le_pow_left (by decide) _
  let k:=Nat.find someK
  have after : fit m k := Nat.find_spec someK
  have positive : 0<k := by
    by_contra! no
    have v : 0<(2:ℕ)^m := by positivity
    rw [show k=0 by omega] at after
    dsimp [fit] at after;omega
  have prev : ¬fit m (k-1) := Nat.find_min someK (show k-1<k by omega)
  change ¬2*(8^(k-1)*2^m)≤27^(k-1) at prev
  have gt:=Nat.lt_of_not_ge prev
  have kg : k-1+1=k := by omega
  have ea : 8^(k-1)*8=8^k := by rw [←pow_succ,kg]
  have qa : 27^(k-1)*27=27^k := by rw [←pow_succ,kg]
  have narrow : 4*27^k<27*(8^k*2^m) := calc
    _=(4*27^(k-1))*27 := by rw [←qa];ring
    _<(4*(2*(8^(k-1)*2^m)))*27 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left gt (by decide)) (by decide)
    _=_ := by rw [←ea];ring
  have tern : 3^(3*k)=27^k := by rw [pow_mul];rfl
  have binary : 2^(3*k+m)=8^k*2^m := by rw [pow_add,pow_mul];rfl
  have rate : 2*2^(3*k+m)≤3^(3*k) := by rw [binary,tern];exact after
  have depth : m+1≤3*k := by
    have h : (2:ℕ)^(3*k+m+1)≤2^(6*k) := calc
      _=2*2^(3*k+m) := by rw [pow_succ,Nat.mul_comm]
      _≤3^(3*k) := rate
      _≤(2^2)^(3*k) := Nat.pow_le_pow_left (by decide) _
      _=_ := by rw [←pow_mul];congr 1;omega
    have e:=(Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp h
    omega
  exact ⟨k,depth,rate,by simpa only [tern,binary] using narrow⟩

/-- An actual chronological odd prefix followed by halvings, with the
specific admitted donor strictly between one seventh and one half of X. -/
structure Step (k m X A : ℕ) : Prop where
  admitted : A%9=1
  path : Route (word (3*k) m) A X
  lower : 2*A<X
  upper : X<7*A

theorem Step.reaches {k m X A : ℕ} (h : Step k m X A) : T^[3*k+m] A=X := by
  rw [←(word_counts (3*k) m).1]
  exact (itinerary h.path).1

private theorem prices {k m X A v : ℕ} (long : 5≤3*k) (vp : 0<v)
    (bank : 3^(3*k)*v=2^m*X+1) (donor : A=2^(3*k)*v-1)
    (rate : 2*2^(3*k+m)≤3^(3*k)) (bound : 4*3^(3*k)<27*2^(3*k+m)) :
    2*A<X ∧ X<7*A := by
  let Q:=3^(3*k)
  let E:=2^(3*k+m)
  have qp : 0<Q := by dsimp [Q];positivity
  have ep : 0<E := by dsimp [E];positivity
  have dv : 0<2^(3*k)*v := by positivity
  have a : A+1=2^(3*k)*v := by omega
  have id : Q*(A+1)=E*X+2^(3*k) := calc
    _=2^(3*k)*(3^(3*k)*v) := by rw [a];dsimp only [Q];ring
    _=_ := by rw [bank];dsimp only [E];rw [pow_add];ring
  have base : 2^(3*k)<Q := Nat.pow_lt_pow_left (by decide) (by omega)
  have lower : E*(2*A)<E*X := calc
    _=2*E*A := by ring
    _≤Q*A := Nat.mul_le_mul_right _ rate
    _<_ := by rw [Nat.mul_add,Nat.mul_one] at id;omega
  have strong : 4*X<27*(A+1) := Nat.lt_of_mul_lt_mul_left (a:=E) <| calc
    _≤4*(Q*(A+1)) := by rw [id];nlinarith
    _=4*Q*(A+1) := by ring
    _<27*E*(A+1) := Nat.mul_lt_mul_of_pos_right bound (by omega)
    _=_ := by ring
  have minA : 27≤A := by
    have high : (2:ℕ)^5≤2^(3*k) := Nat.pow_le_pow_right (by decide) long
    have large := Nat.le_mul_of_pos_right (2^(3*k)) vp
    omega
  exact ⟨Nat.lt_of_mul_lt_mul_left lower,by omega⟩

/-- Each ray admits an arbitrarily long soft-priced word. The new ray
still has exact ternary stride grade two. -/
theorem donor (r : Ray) (M : ℕ) : ∃ (k m : ℕ) (a : Address) (c : Ray), (M < m) ∧ m+1≤3*k ∧
    c.grade=2 ∧ c.slope=2^(3*k+m)*r.slope ∧
    ∀ z, Step k m (r.eval (a.eval z)) (c.eval z) := by
  obtain ⟨m,large,phase⟩:=even_clock r.grade r.base (max M (max r.grade 5)) r.grade_pos r.base_unit
  have mg : r.grade < m := ((le_max_left r.grade 5).trans (le_max_right ..)).trans_lt large
  have ml : 5 < m := ((le_max_right r.grade 5).trans (le_max_right ..)).trans_lt large
  obtain ⟨k,deep,rate,bound⟩:=crossing m
  obtain ⟨b,_,near,all⟩:=address_class (n:=3*k) (by omega) phase
  have fit : r.grade≤3*k+2 := by omega
  obtain ⟨j,_,address⟩:=r.address fit near
  obtain ⟨v,vp,bank,ad⟩:=all (r.eval j) ((address j).mpr (Nat.ModEq.refl j))
  let a : Address:=⟨j,3*k+2-r.grade⟩
  let A:=2^(3*k)*v-1
  have adm : A%9=1 := ad
  let c : Ray:=⟨A,2,2^(3*k+m)*r.slope,by omega,by decide,Nat.mul_pos (by positivity) r.slope_pos,
    by omega,((by decide : Nat.Coprime 3 2).pow_right _).mul_right r.slope_unit⟩
  refine ⟨k,m,a,c,(le_max_left ..).trans_lt large,deep,rfl,rfl,?_⟩
  intro z
  let w:=v+9*2^m*r.slope*z
  have wp : 0<w := Nat.add_pos_left vp _
  have form : r.eval (a.eval z)=r.eval j+3^(3*k+2)*r.slope*z := by
    dsimp only [a,Address.eval,Ray.eval]
    rw [show 3^(3*k+2)=3^r.grade*3^(3*k+2-r.grade) by rw [←pow_add,Nat.add_sub_of_le fit]]
    ring
  have mass : 3^(3*k)*w=2^m*r.eval (a.eval z)+1 := by
    dsimp only [w]
    rw [form,Nat.mul_add,bank,pow_add (3:ℕ) (3*k) 2];ring
  have f : c.eval z=2^(3*k)*w-1 := by
    dsimp only [c,A,w,Ray.eval]
    rw [pow_add (2:ℕ) (3*k) m,show (3:ℕ)^2=9 by decide]
    have pos : 0<2^(3*k)*v := by positivity
    rw [show 2^(3*k)*(v+9*2^m*r.slope*z)=2^(3*k)*v+9*(2^(3*k)*2^m*r.slope)*z by ring]
    omega
  obtain ⟨l,u⟩:=prices (by omega : 5≤3*k) wp mass f rate bound
  refine ⟨?_,f ▸ lower_route wp mass,l,u⟩
  change (A+9*(2^(3*k+m)*r.slope)*z)%9=1
  rw [Nat.mul_assoc 9,Nat.add_mul_mod_self_left];exact adm

#print axioms crossing
#print axioms donor
end CollatzConjecture.OriginalSlowDonorRay
