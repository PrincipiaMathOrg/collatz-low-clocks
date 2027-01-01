import Collatz.Community.Ledger.WeightedCentreRawValuationLiftNow

namespace CollatzConjecture.WeightedCentreExactRawGradeNow
open WeightedCentreRawValuationLiftNow
open WeightedCentrePhysicalPhaseRebaseNow
open WeightedCentreGradeDigitLiftNow

/-- On an actual physical phase, every residue of a unit affine
function of the seed is attained on an entire grade-index class.
The proof is constructive, by the checked two ternary lifts. -/
theorem affine_lift {q J : ℕ} {f g : ℕ → ℕ} (P : Phase q J f g)
    (a b R r : ℕ) (ha : a%3≠0) (hr : r<3^R) :
    ∃ j : ℕ, j<3^R ∧ ∀ v, a*P.x (j+3^R*v)+b ≡ r [MOD 3^R] := by
  let M := (3:ℕ)^R
  have hrM : r<M := hr
  obtain ⟨z,hz,hzero⟩ := zero_residue a (b+(M-r)) ha R
  have he : a*z+b+(M-r) ≡ r+(M-r) [MOD M] := by
    change (a*z+b+(M-r))%M=(r+(M-r))%M
    have h := Nat.mod_eq_zero_of_dvd hzero
    change (a*z+(b+(M-r)))%M=0 at h
    rw [Nat.add_assoc,h,show r+(M-r)=M by omega,Nat.mod_self]
  have hzR : a*z+b ≡ r [MOD M] :=
    Nat.ModEq.add_right_cancel' (M-r) he
  obtain ⟨j,hj,hp⟩ := quotient_lift q R P.w P.c P.x P.wunit P.affineX z
  refine ⟨j,hj,?_⟩
  intro v
  exact (((hp v).mul_left a).add_right b).trans hzR

def affineDigit {q J : ℕ} {f g : ℕ → ℕ} (P : Phase q J f g)
    (a b R : ℕ) (j : Fin (3^R)) : Fin (3^R) :=
  ⟨(a*P.x j.val+b)%3^R,Nat.mod_lt _ (by positivity)⟩

/-- A finite actual grade-index period is a permutation, not an
assumed random or uniform sample of seed values. -/
theorem affine_bijective {q J : ℕ} {f g : ℕ → ℕ} (P : Phase q J f g)
    (a b R : ℕ) (ha : a%3≠0) : Function.Bijective (affineDigit P a b R) := by
  classical
  let F := affineDigit P a b R
  have hs : Function.Surjective F := by
    intro r
    obtain ⟨j,hj,hph⟩ := affine_lift P a b R r.val ha r.isLt
    refine ⟨⟨j,hj⟩,Fin.ext ?_⟩
    have h := hph 0
    simp only [mul_zero,add_zero] at h
    change (a*P.x j+b)%3^R=r.val%3^R at h
    rw [Nat.mod_eq_of_lt r.isLt] at h
    exact h
  choose G hG using hs
  have hiG : Function.Injective G := by
    intro x y e
    have h := congrArg F e
    simpa only [hG] using h
  have hsG : Function.Surjective G := ((Finite.injective_iff_bijective).1 hiG).2
  have hiF : Function.Injective F := by
    intro u v e
    obtain ⟨u',hu'⟩ := hsG u
    obtain ⟨v',hv'⟩ := hsG v
    have h : u'=v' := by
      calc
        _ = F (G u') := (hG u').symm
        _ = F u := congrArg F hu'
        _ = F v := e
        _ = F (G v') := (congrArg F hv').symm
        _ = _ := hG v'
    exact hu'.symm.trans ((congrArg G h).trans hv')
  exact ⟨hiF,fun r => ⟨G r,hG r⟩⟩

/-- Exact reduction at all indices, not just the first period. -/
theorem reduce_affine {q J : ℕ} {f g : ℕ → ℕ} (P : Phase q J f g)
    (a b R v : ℕ) :
    a*P.x v+b ≡ a*P.x (v%3^R)+b [MOD 3^R] := by
  have h := quotient_period q R P.w P.c P.x P.affineX (v%3^R) (v/3^R)
  rw [Nat.mod_add_div] at h
  exact (h.mul_left a).add_right b

theorem affine_modEq_iff {q J : ℕ} {f g : ℕ → ℕ} (P : Phase q J f g)
    (a b R u v : ℕ) (ha : a%3≠0) :
    (a*P.x u+b ≡ a*P.x v+b [MOD 3^R]) ↔ u ≡ v [MOD 3^R] := by
  constructor
  · intro h
    have h' := (reduce_affine P a b R u).symm.trans (h.trans (reduce_affine P a b R v))
    let i : Fin (3^R) := ⟨u%3^R,Nat.mod_lt _ (by positivity)⟩
    let j : Fin (3^R) := ⟨v%3^R,Nat.mod_lt _ (by positivity)⟩
    have hEq : affineDigit P a b R i=affineDigit P a b R j := Fin.ext h'
    exact congrArg Fin.val ((affine_bijective P a b R ha).1 hEq)
  · intro h
    change u%3^R=v%3^R at h
    have e := reduce_affine P a b R u
    rw [h] at e
    exact e.trans (reduce_affine P a b R v).symm

/-- The raw centred valuation is exactly one entire class of actual
grade indices, with modulus 3^R. Membership in the class is necessary
as well as sufficient; no assumption about exponential uniformity. -/
theorem whole_raw_exact {q J : ℕ} {f g : ℕ → ℕ} (P : Phase q J f g)
    (a b R : ℕ) (ha : a%3≠0) :
    ∃ j : ℕ, j<3^R ∧ ∀ v : ℕ, (3^R∣a*P.x v+b) ↔ v%3^R=j := by
  obtain ⟨j,hj,hp⟩ := whole_raw P a b R ha
  have hz : (a*P.x j+b)%3^R=0 := by
    have h := hp 0
    simp only [mul_zero,add_zero] at h
    exact Nat.mod_eq_zero_of_dvd h
  refine ⟨j,hj,?_⟩
  intro v
  constructor
  · intro h
    have he : a*P.x v+b ≡ a*P.x j+b [MOD 3^R] := by
      change (a*P.x v+b)%3^R=(a*P.x j+b)%3^R
      rw [Nat.mod_eq_zero_of_dvd h,hz]
    have h' := (affine_modEq_iff P a b R v j ha).1 he
    change v%3^R=j%3^R at h'
    simpa only [Nat.mod_eq_of_lt hj] using h'
  · intro h
    have he : v ≡ j [MOD 3^R] := by
      change v%3^R=j%3^R
      rw [h,Nat.mod_eq_of_lt hj]
    have hm := (affine_modEq_iff P a b R v j ha).2 he
    change (a*P.x v+b)%3^R=(a*P.x j+b)%3^R at hm
    rw [hz] at hm
    exact Nat.dvd_of_mod_eq_zero hm

/-- Transfer the residue class to the actual grade parameter. This
keeps the original seed tail: t=r0+3^q*v, not a new unconstrained x. -/
theorem actual_grade_exact {q J : ℕ} {f g : ℕ → ℕ} (P : Phase q J f g)
    (a b R r0 : ℕ) (ha : a%3≠0) :
    ∃ j : ℕ, j<3^R ∧ ∀ v : ℕ, (3^R∣a*P.x v+b) ↔
      ∃ i : ℕ, r0+3^q*v=r0+3^q*j+3^(q+R)*i := by
  obtain ⟨j,hj,hp⟩ := whole_raw_exact P a b R ha
  refine ⟨j,hj,?_⟩
  intro v
  rw [hp]
  constructor
  · intro h
    refine ⟨v/3^R,?_⟩
    have e : j+3^R*(v/3^R)=v := by
      rw [←h,Nat.mod_add_div]
    calc
      _ = r0+3^q*(j+3^R*(v/3^R)) := by rw [e]
      _ = _ := by rw [pow_add];ring
  · rintro ⟨i,h⟩
    have e : 3^q*v=3^q*(j+3^R*i) := by
      rw [pow_add] at h
      rw [show (3:ℕ)^q*(j+3^R*i)=3^q*j+3^q*3^R*i by ring]
      omega
    have hv : v=j+3^R*i := Nat.eq_of_mul_eq_mul_left (by positivity) e
    rw [hv,Nat.add_mod]
    have hz : (3^R*i)%(3^R)=0 := Nat.mod_eq_zero_of_dvd ⟨i,rfl⟩
    rw [hz,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hj]

#print axioms affine_lift
#print axioms affine_bijective
#print axioms reduce_affine
#print axioms affine_modEq_iff
#print axioms whole_raw_exact
#print axioms actual_grade_exact
end CollatzConjecture.WeightedCentreExactRawGradeNow
