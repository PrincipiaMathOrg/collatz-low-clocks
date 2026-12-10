import Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors

/-! # The free ternary parameter after paying one ordinary donor

A positive affine ray retains the exact power of three in its stride.
Prescribing an admissible donor refines the parameter by precisely the
remaining number of ternary digits. The donor ray then has ternary
stride valuation two, independent of both word lengths and of the
input ray's original valuation.
-/
namespace CollatzConjecture.OriginalDonorAffineRays

open OriginalPositiveCenterTwoBlock (Return)
open OriginalSignedWallIterationTariff (tariff)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

structure Address where
  start : ℕ
  digits : ℕ

def Address.eval (h : Address) (t : ℕ) : ℕ := h.start+3^h.digits*t

def Address.thenApply (a b : Address) : Address := ⟨a.eval b.start,a.digits+b.digits⟩

theorem Address.compose (a b : Address) (t : ℕ) : (a.thenApply b).eval t=a.eval (b.eval t) := by
  simp only [Address.thenApply,Address.eval,pow_add];ring

structure Ray where
  base : ℕ
  grade : ℕ
  slope : ℕ
  base_pos : 0<base
  grade_pos : 0<grade
  slope_pos : 0<slope
  base_unit : ¬3∣base
  slope_unit : Nat.Coprime 3 slope

def Ray.eval (r : Ray) (t : ℕ) : ℕ := r.base+3^r.grade*r.slope*t

theorem Ray.large (r : Ray) (t : ℕ) : t<r.eval t := by
  have p : 0<3^r.grade*r.slope := Nat.mul_pos (by positivity) r.slope_pos
  have h:=Nat.le_mul_of_pos_left t p
  dsimp only [Ray.eval];have := r.base_pos;omega

theorem Ray.unit_at (r : Ray) (t : ℕ) : ¬3∣r.eval t := by
  have v : 3∣3^r.grade*r.slope*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 r.grade_pos.ne') _) _
  intro bad
  exact r.base_unit ((Nat.dvd_add_iff_left v).mpr bad)

def Ray.restrict (r : Ray) (a : Address) : Ray where
  base := r.eval a.start
  grade := r.grade+a.digits
  slope := r.slope
  base_pos := (Nat.zero_le _).trans_lt (r.large _)
  grade_pos := Nat.add_pos_left r.grade_pos _
  slope_pos := r.slope_pos
  base_unit := r.unit_at _
  slope_unit := r.slope_unit

theorem Ray.restrict_eval (r : Ray) (a : Address) (t : ℕ) :
    (r.restrict a).eval t=r.eval (a.eval t) := by
  simp only [Ray.restrict,Ray.eval,Address.eval,pow_add];ring

/-- Pullback through a noninvertible ternary affine map cancels its exact
stride valuation; all the remaining digits determine one parameter class. -/
theorem Ray.address (r : Ray) {p a : ℕ} (deep : r.grade≤p) (near : a ≡ r.base [MOD 3^r.grade]) :
    ∃ j<3^(p-r.grade), ∀ n, r.eval n ≡ a [MOD 3^p] ↔ n ≡ j [MOD 3^(p-r.grade)] := by
  let v:=a+3^p*r.base
  have rep : v ≡ a [MOD 3^p] := by dsimp only [v];exact Nat.add_mul_mod_self_left ..
  have bv : r.base≤v := (Nat.le_mul_of_pos_left _ (by positivity : 0<3^p)).trans (Nat.le_add_left ..)
  have rem := (rep.of_dvd (pow_dvd_pow 3 deep)).trans near
  obtain ⟨q,shape⟩:=(Nat.modEq_iff_exists_eq_add bv).mp rem.symm
  obtain ⟨j,small,solve⟩:=linear_class (p:=3^(p-r.grade)) (a:=r.slope) (b:=0) (t:=q)
    (by positivity) (r.slope_unit.pow_left _)
  refine ⟨j,small,?_⟩
  intro n
  have form : r.eval n=r.base+3^r.grade*(r.slope*n) := by dsimp only [Ray.eval];ring
  have pow : 3^r.grade*3^(p-r.grade)=3^p := by rw [←pow_add,Nat.add_sub_of_le deep]
  have smallSolve : r.slope*n ≡ q [MOD 3^(p-r.grade)] ↔ n ≡ j [MOD 3^(p-r.grade)] := by
    simpa only [Nat.zero_add] using solve n
  rw [←smallSolve]
  constructor
  · intro h
    have lifted:=h.trans rep.symm
    rw [shape,form,←pow] at lifted
    exact Nat.ModEq.mul_left_cancel' (by positivity : 3^r.grade≠0) (Nat.ModEq.add_left_cancel' r.base lifted)
  · intro h
    have lifted:=(h.mul_left' (3^r.grade)).add_left r.base
    rw [←shape,←form,pow] at lifted
    exact lifted.trans rep

/-- A single input progression realizes the full two-block return for
every new parameter. The new donor's ternary grade is exactly two and
its unit slope is multiplied only by the indicated power of two. -/
theorem donor (r : Ray) (M : ℕ) :
    ∃ m>M, ∀ k≥m+24, ∃ (a : Address) (c : Ray),
      a.start<3^a.digits ∧ a.digits=3*k+2-r.grade ∧
      c.grade=2 ∧ c.slope=2^(3*k+m)*r.slope ∧
      ∀ z, ∃ D, Return k m (r.eval (a.eval z)) (c.eval z) D ∧
        9*tariff*c.eval z<r.eval (a.eval z) ∧ 9*tariff*D<r.eval (a.eval z) := by
  obtain ⟨m,mb,choices⟩:=OriginalPositiveCenterTwoDonors.refine_unit r.grade r.base M 9 24
    r.grade_pos r.base_unit (by decide)
  refine ⟨m,(le_max_left ..).trans_lt mb,?_⟩
  intro k room
  obtain ⟨b,_,near,build⟩:=choices k (by simpa only [show max 21 24=24 by decide] using room)
  have fit : r.grade≤3*k+2 := by have := (le_max_right ..).trans_lt mb;omega
  obtain ⟨j,small,test⟩:=r.address fit near
  let a : Address:=⟨j,3*k+2-r.grade⟩
  have allow (z : ℕ) : r.eval (a.eval z) ≡ b [MOD 3^(3*k+2)] := (test _).mpr (by
    dsimp only [a,Address.eval];exact Nat.add_mul_mod_self_left ..)
  obtain ⟨A,D,first,_,_⟩:=build (r.eval j) ((test j).mpr (Nat.ModEq.refl j))
  obtain ⟨v,vp,baseMass,baseA,_⟩:=first.cofactor
  have ad:=first.admitted
  let c : Ray:=⟨A,2,2^(3*k+m)*r.slope,by omega,by decide,Nat.mul_pos (by positivity) r.slope_pos,
    by omega,((by decide : Nat.Coprime 3 2).pow_right _).mul_right r.slope_unit⟩
  refine ⟨a,c,small,rfl,rfl,rfl,?_⟩
  intro z
  obtain ⟨C,E,h,price,aux⟩:=build _ (allow z)
  obtain ⟨w,_,mass,child,_⟩:=h.cofactor
  have form : r.eval (a.eval z)=r.eval j+3^(3*k+2)*r.slope*z := by
    dsimp only [a,Address.eval,Ray.eval]
    rw [show 3^(3*k+2)=3^r.grade*3^(3*k+2-r.grade) by rw [←pow_add,Nat.add_sub_of_le fit]]
    ring
  have shift : w=v+9*2^m*r.slope*z := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(3*k))
    calc 3^(3*k)*w=2^m*(r.eval j+3^(3*k+2)*r.slope*z)+1 := by rw [mass,form]
         _=3^(3*k)*v+3^(3*k)*(9*2^m*r.slope*z) := by rw [baseMass,pow_add];ring
         _=_ := by ring
  have equal : C=c.eval z := by
    dsimp only [c,Ray.eval]
    rw [child,shift,baseA,pow_add (2:ℕ) (3*k) m,show (3:ℕ)^2=9 by decide]
    have positive : 0<2^(3*k)*v := by positivity
    rw [show 2^(3*k)*(v+9*2^m*r.slope*z)=2^(3*k)*v+9*(2^(3*k)*2^m*r.slope)*z by ring]
    omega
  exact ⟨E,equal ▸ h,equal ▸ price,aux⟩

#print axioms Ray.address
#print axioms donor
end CollatzConjecture.OriginalDonorAffineRays
