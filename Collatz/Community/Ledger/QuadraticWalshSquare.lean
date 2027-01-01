import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace CollatzConjecture.QuadraticWalshSquare

open scoped BigOperators

abbrev Bit := ZMod 2

def sign (u : Bit) : ℤ := if u=0 then 1 else -1

private theorem sign_add (u v : Bit) : sign (u+v)=sign u * sign v := by
  revert u v
  decide

private theorem sign_sq (u : Bit) : sign u * sign u = 1 := by revert u; decide

variable {V : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]

/-- The polar identity for a quadratic Boolean readout, allowing an arbitrary constant. -/
def HasPolar (q : V → Bit) (B : V →ₗ[Bit] V →ₗ[Bit] Bit) : Prop :=
  ∀ h x, q (h+x)=q h+q x+q 0+B h x

/-- The genuine unnormalized Walsh coefficient at the trivial character. -/
def walsh (q : V → Bit) : ℤ := ∑ x, sign (q x)

/-- Signed contribution on the radical, normalized to have value one at zero. -/
noncomputable def radicalSum (q : V → Bit) (B : V →ₗ[Bit] V →ₗ[Bit] Bit) : ℤ := by
  classical
  exact ∑ h : V, if B h=0 then sign (q h+q 0) else 0

private theorem sum_zero_of_flip {A : Type*} [AddGroup A] [Fintype A]
    (g : A → ℤ) (a : A) (h : ∀ x, g (a+x) = -g x) : ∑ x, g x = 0 := by
  have t := Equiv.sum_comp (Equiv.addLeft a) g
  change (∑ x, g (a+x)) = ∑ x, g x at t
  simp_rw [h] at t
  rw [Finset.sum_neg_distrib] at t
  omega

open scoped Classical in
private theorem orthogonal (f : V →ₗ[Bit] Bit) :
    walsh f = (if f=0 then (Fintype.card V : ℤ) else 0) := by
  classical
  by_cases eq : f=0
  · simp [eq,walsh,sign]
  · rw [ite_eq_right eq]
    obtain ⟨a,ha⟩ : ∃ a, f a≠0 := by
      by_contra! h
      exact eq (LinearMap.ext (by simpa using h))
    apply sum_zero_of_flip (fun x => sign (f x)) a
    intro x
    rw [map_add, sign_add, show sign (f a) = -1 by simp [sign,ha], neg_one_mul]

/-- Squaring the Walsh coefficient kills every translation outside the radical. -/
theorem square_radical (q : V → Bit) (B : V →ₗ[Bit] V →ₗ[Bit] Bit) (quad : HasPolar q B) :
    (walsh q)^2 = (Fintype.card V : ℤ) * radicalSum q B := by
  classical
  let g := fun x => sign (q x)
  have translate (x : V) : (∑ h : V, g (h+x)) = ∑ h : V, g h := Equiv.sum_comp (Equiv.addRight x) g
  have cross (h x : V) : g (h+x) * g x = sign (q h+q 0)*sign (B h x) := by
    simp only [g, quad h x, sign_add]
    have e := sign_sq (q x)
    linear_combination (sign (q h)*sign (q 0)*sign (B h x)) * e
  calc
    (walsh q)^2 = ∑ x : V, (∑ h : V, g (h+x))*g x := by
      simp_rw [translate]
      rw [←Finset.mul_sum, pow_two]
      rfl
    _ = ∑ h : V, ∑ x : V, g (h+x)*g x := by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    _ = ∑ h : V, sign (q h+q 0) * walsh (B h) := by
      simp_rw [cross,walsh,Finset.mul_sum]
    _ = _ := by
      simp_rw [orthogonal]
      rw [radicalSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      split_ifs <;> ring

/-- Independently of the constant and linear terms, every nonzero coefficient
    with this polar form has the same square. -/
theorem zero_or_square (q : V → Bit) (B : V →ₗ[Bit] V →ₗ[Bit] Bit) (quad : HasPolar q B) :
    walsh q=0 ∨ (walsh q)^2 = (Fintype.card V : ℤ)*(Nat.card B.ker : ℤ) := by
  classical
  let : Fintype B.ker := Fintype.ofFinite _
  have subset : radicalSum q B = ∑ h : B.ker, sign (q h+q 0) := by
    rw [radicalSum, ←Finset.sum_filter]
    apply Finset.sum_subtype
    intro h
    simp [LinearMap.mem_ker]
  by_cases rad : ∀ h : B.ker, q h=q 0
  · right
    rw [square_radical q B quad, subset, Nat.card_eq_fintype_card]
    simp [rad, show ∀ u : Bit, u+u=0 by decide, sign]
  · left
    obtain ⟨a,ha⟩ := not_forall.mp rad
    have bad : sign (q a + q 0) = -1 := by
      have law : ∀ u v : Bit, u≠v → sign (u+v) = -1 := by decide
      exact law _ _ ha
    have zero : (∑ h : B.ker, sign (q h+q 0)) = 0 := by
      apply sum_zero_of_flip _ a
      intro x
      have mem : B (a:V)=0 := LinearMap.mem_ker.mp a.property
      change sign (q ((a:V)+(x:V))+q 0) = -sign (q x+q 0)
      rw [quad a x, mem]
      simp only [LinearMap.zero_apply, add_zero, sign_add] at bad ⊢
      linear_combination (sign (q x)*sign (q 0))*bad
    have eq := square_radical q B quad
    rw [subset,zero,mul_zero] at eq
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp eq

private theorem card_bits (W : Type*) [AddCommGroup W] [Module Bit W] [Fintype W]
    [Module.Finite Bit W] : Fintype.card W = 2^(Module.finrank Bit W) := by
  classical
  simpa [ZMod.card] using Fintype.card_congr (Module.finBasis Bit W).equivFun.toEquiv

/-- A common normalization for every readout with the specified polar form. -/
theorem common_exponent [Module.Finite Bit V] (B : V →ₗ[Bit] V →ₗ[Bit] Bit) :
    ∃ s ≤ Module.finrank Bit V, ∀ q : V → Bit, HasPolar q B →
      walsh q = 0 ∨ (walsh q).natAbs * 2^s = 2^(Module.finrank Bit V) := by
  classical
  let : Fintype B.ker := Fintype.ofFinite _
  let r := Module.finrank Bit V
  let k := Module.finrank Bit B.ker
  have hk : k ≤ r := B.ker.finrank_le
  refine ⟨r - (r+k)/2, Nat.sub_le _ _, ?_⟩
  intro q hq
  rcases zero_or_square q B hq with hz | hs
  · exact Or.inl hz
  right
  rw [Nat.card_eq_fintype_card, card_bits V, card_bits B.ker] at hs
  have absEq := congrArg Int.natAbs hs
  have ha : (walsh q).natAbs ^ 2 = 2^(r+k) := by
    simpa [←pow_add, r, k] using absEq
  have dvd : (walsh q).natAbs ∣ 2^(r+k) := by
    rw [←ha, pow_two]; exact dvd_mul_right _ _
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  rw [ht, ←pow_mul] at ha
  have et := Nat.pow_right_injective (by decide : 2 ≤ 2) ha
  change (walsh q).natAbs * 2^(r-(r+k)/2)=2^r
  rw [ht, ←pow_add]
  congr 1
  omega

section AlgebraicNormalForm
omit [Fintype V]

/-- Every affine Boolean readout has zero polar form. -/
theorem affine_hasPolar (l : V →ₗ[Bit] Bit) (c : Bit) : HasPolar (fun x => l x+c) 0 := by
  intro x y
  simp only [LinearMap.zero_apply, map_zero, map_add, zero_add, add_zero]
  have eq : c+c=0 := (show ∀a:Bit,a+a=0 by decide) c
  linear_combination -eq

/-- The polar form of a product of two linear Boolean coordinates. -/
def crossPolar (l m : V →ₗ[Bit] Bit) : V →ₗ[Bit] V →ₗ[Bit] Bit :=
  l.smulRight m + m.smulRight l

private theorem product_hasPolar (l m : V →ₗ[Bit] Bit) :
    HasPolar (fun x => l x*m x) (crossPolar l m) := by
  intro x y
  simp [crossPolar,LinearMap.smulRight_apply]
  ring

private theorem add_hasPolar {p q : V → Bit} {B C : V →ₗ[Bit] V →ₗ[Bit] Bit}
    (hp : HasPolar p B) (hq : HasPolar q C) : HasPolar (fun x => p x+q x) (B+C) := by
  intro h x
  simp only [hp h x,hq h x,LinearMap.add_apply]
  ring

/-- Any finite binary quadratic ANF, including mixed terms and an affine part,
    has the sum of the displayed cross forms as its polar form. -/
theorem anf_hasPolar {ι : Type*} (s : Finset ι) (l m : ι → V →ₗ[Bit] Bit)
    (a : V →ₗ[Bit] Bit) (c : Bit) :
    HasPolar (fun x => (∑ i ∈ s, l i x*m i x)+(a x+c)) (∑ i ∈ s, crossPolar (l i) (m i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using affine_hasPolar a c
  | @insert i s hi ih =>
    simpa [hi,add_assoc] using add_hasPolar (product_hasPolar (l i) (m i)) ih

end AlgebraicNormalForm

section Slices
variable {X Y : Type*} [AddCommGroup X] [Module Bit X] [AddCommGroup Y] [Module Bit Y]

/-- Restrict the polar form to two increments in the second factor. -/
def slicePolar (B : (X×Y) →ₗ[Bit] (X×Y) →ₗ[Bit] Bit) : Y →ₗ[Bit] Y →ₗ[Bit] Bit :=
  B.compl₁₂ (LinearMap.inr Bit X Y) (LinearMap.inr Bit X Y)

/-- Fixing the first input of the readout leaves a common second-factor polar form. -/
theorem slice_hasPolar (q : (X×Y) → Bit) (B : (X×Y) →ₗ[Bit] (X×Y) →ₗ[Bit] Bit)
    (hq : HasPolar q B) (x : X) : HasPolar (fun y => q (x,y)) (slicePolar B) := by
  intro a b
  have split (u : Y) : q (x,u) = q (x,0)+q (0,u)+q 0+B (x,0) (0,u) := by
    simpa using hq (x,0) (0,u)
  have ab : q (0,a+b) = q (0,a)+q (0,b)+q 0+B (0,a) (0,b) := by
    simpa using hq (0,a) (0,b)
  have lin : B (x,0) (0,a+b) = B (x,0) (0,a)+B (x,0) (0,b) := by
    simpa using (B (x,0)).map_add (0,a) (0,b)
  change q (x,a+b) = q (x,a)+q (x,b)+q (x,0)+B (0,a) (0,b)
  rw [split (a+b),split a,split b,ab,lin]
  generalize q (x,0) = c; generalize q (0,a) = d; generalize q (0,b) = e
  generalize q 0 = f; generalize B (x,0) (0,a) = i; generalize B (x,0) (0,b) = j
  generalize B (0,a) (0,b) = k
  revert c d e f i j k
  decide

/-- A single exponent works simultaneously for all Cartesian clock slices. -/
theorem cartesian_slices [Fintype Y] [Module.Finite Bit Y]
    (q : (X×Y) → Bit) (B : (X×Y) →ₗ[Bit] (X×Y) →ₗ[Bit] Bit) (hq : HasPolar q B) :
    ∃ s ≤ Module.finrank Bit Y, ∀ x : X,
      walsh (fun y => q (x,y)) = 0 ∨
      (walsh (fun y => q (x,y))).natAbs * 2^s = 2^(Module.finrank Bit Y) := by
  obtain ⟨s,hs,h⟩ := common_exponent (slicePolar B)
  exact ⟨s,hs,fun x => h _ (slice_hasPolar q B hq x)⟩
end Slices

end CollatzConjecture.QuadraticWalshSquare
