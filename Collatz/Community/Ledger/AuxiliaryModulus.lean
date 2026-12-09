import Collatz.Community.Ledger.HV18Cylinders

/-!
# Auxiliary-modulus dynamics for the restricted minima map

MID03: classical finite affine-group and harmonic-function arguments.
No physical source count, uniform spectral gap, survival bound or Collatz
obligation is asserted. Actual legal-path lifting is kept explicit.
-/
set_option maxHeartbeats 1000000
namespace CollatzConjecture.AuxiliaryModulus

section Ring
variable {R : Type*} [CommRing R]

def affine (a : Rˣ) (b : R) : Equiv.Perm R where
  toFun x := (a : R)*x+b
  invFun x := (↑a⁻¹ : R)*(x-b)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

@[simp] theorem affine_apply (a : Rˣ) (b x : R) :
    affine a b x = (a : R)*x+b := rfl

@[simp] theorem affine_inv_apply (a : Rˣ) (b x : R) :
    (affine a b)⁻¹ x = (↑a⁻¹ : R)*(x-b) := rfl

def translation (c : R) : Equiv.Perm R := Equiv.addRight c

@[simp] theorem translation_apply (c x : R) : translation c x = x+c := rfl

theorem translation_pow_apply (c : R) (n : ℕ) (x : R) :
    ((translation c)^n) x = x+(n : R)*c := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, Equiv.Perm.mul_apply, ih, translation_apply,
      Nat.cast_add, Nat.cast_one]
    ring

/-- The commutator is an explicit translation, independently of b. -/
theorem affine_commutator (a b : Rˣ) (c : R) :
    affine a 0 * affine b c * (affine a 0)⁻¹ * (affine b c)⁻¹ =
      translation ((a : R)*c-c) := by
  ext x
  simp only [Equiv.Perm.mul_apply, affine_apply, affine_inv_apply,
    translation_apply, sub_zero, add_zero]
  have hu : (a : R)*(b : R)*(↑a⁻¹ : R)*(↑b⁻¹ : R) = 1 := by
    calc
      _ = ((a : R)*(↑a⁻¹ : R))*((b : R)*(↑b⁻¹ : R)) := by ring
      _ = 1 := by simp
  calc
    _ = ((a : R)*(b : R)*(↑a⁻¹ : R)*(↑b⁻¹ : R))*(x-c)+(a : R)*c := by ring
    _ = (x-c)+(a : R)*c := by rw [hu, one_mul]
    _ = _ := by ring

end Ring

/-- A positive convex average of two permutations has no harmonic vectors
other than their common invariant vectors. This is a finite energy argument. -/
theorem harmonic_common_invariant {ι : Type*} [Fintype ι]
    (A B : Equiv.Perm ι) (f : ι → ℝ) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (harmonic : ∀ x, f x = p*f (A x)+(1-p)*f (B x)) :
    (∀ x, f (A x)=f x) ∧ (∀ x, f (B x)=f x) := by
  classical
  let gap (x : ι) := p*(f (A x))^2+(1-p)*(f (B x))^2-(f x)^2
  have hgap (x : ι) : gap x = p*(1-p)*(f (A x)-f (B x))^2 := by
    dsimp only [gap]
    rw [harmonic x]
    ring
  have hnonneg (x : ι) : 0 ≤ gap x := by
    rw [hgap]
    exact mul_nonneg (mul_nonneg hp.le (sub_pos.mpr hp1).le) (sq_nonneg _)
  have hsum : ∑ x, gap x = 0 := by
    dsimp only [gap]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Equiv.sum_comp A (fun x => (f x)^2), Equiv.sum_comp B (fun x => (f x)^2)]
    ring
  have heq (x : ι) : f (A x)=f (B x) := by
    have hzero : gap x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnonneg y)).mp hsum x
        (Finset.mem_univ x)
    rw [hgap] at hzero
    have hpos : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp1)
    have hsquare : (f (A x)-f (B x))^2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hpos)
    nlinarith [sq_nonneg (f (A x)-f (B x))]
  constructor
  · intro x
    have h := harmonic x
    rw [← heq x] at h
    nlinarith
  · intro x
    have h := harmonic x
    rw [heq x] at h
    nlinarith

end CollatzConjecture.AuxiliaryModulus

namespace CollatzConjecture.AuxiliaryModulus
section Modulus
variable {m : ℕ}

def two (h6 : Nat.Coprime 6 m) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime 2 (Nat.Coprime.of_dvd_left (by decide : 2 ∣ 6) h6)

def three (h6 : Nat.Coprime 6 m) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime 3 (Nat.Coprime.of_dvd_left (by decide : 3 ∣ 6) h6)

def leftMap (h6 : Nat.Coprime 6 m) : Equiv.Perm (ZMod m) :=
  affine (three h6*(two h6)⁻¹) 0

def rightMap (h6 : Nat.Coprime 6 m) : Equiv.Perm (ZMod m) :=
  affine ((three h6)^2*((two h6)⁻¹)^3) (↑(((two h6)⁻¹)^3) : ZMod m)

def generated (h6 : Nat.Coprime 6 m) : Subgroup (Equiv.Perm (ZMod m)) :=
  Subgroup.closure {leftMap h6, rightMap h6}

theorem actual_commutator (h6 : Nat.Coprime 6 m) :
    leftMap h6 * rightMap h6 * (leftMap h6)⁻¹ * (rightMap h6)⁻¹ =
      translation ((↑(two h6)⁻¹ : ZMod m)^4) := by
  unfold leftMap rightMap
  rw [affine_commutator]
  congr 1
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  have hrel : (three h6 : ZMod m) = (two h6 : ZMod m)+1 := by
    norm_num [two,three]
  have hu := Units.mul_inv (two h6)
  rw [hrel]
  calc
    _ = ((two h6 : ZMod m)*(↑(two h6)⁻¹ : ZMod m)-1)*
        (↑(two h6)⁻¹ : ZMod m)^3+(↑(two h6)⁻¹ : ZMod m)^4 := by ring
    _ = _ := by rw [hu]; ring

theorem unit_translation_mem (h6 : Nat.Coprime 6 m) :
    translation (1 : ZMod m) ∈ generated h6 := by
  have ha : leftMap h6 ∈ generated h6 := Subgroup.subset_closure (by simp)
  have hb : rightMap h6 ∈ generated h6 := Subgroup.subset_closure (by simp)
  have hc : translation ((↑(two h6)⁻¹ : ZMod m)^4) ∈ generated h6 := by
    rw [← actual_commutator]
    exact (generated h6).mul_mem
      ((generated h6).mul_mem ((generated h6).mul_mem ha hb)
        ((generated h6).inv_mem ha)) ((generated h6).inv_mem hb)
  have hu : (2 : ZMod m)*(↑(two h6)⁻¹ : ZMod m) = 1 := by
    simpa only [two,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using Units.mul_inv (two h6)
  have h16 : (16 : ZMod m)*(↑(two h6)⁻¹ : ZMod m)^4 = 1 := by
    calc
      _ = ((2 : ZMod m)*(↑(two h6)⁻¹ : ZMod m))^4 := by ring
      _ = 1 := by rw [hu]; norm_num
  have he : (translation ((↑(two h6)⁻¹ : ZMod m)^4))^16 =
      translation (1 : ZMod m) := by
    ext x
    rw [translation_pow_apply, translation_apply]
    norm_num only [Nat.cast_ofNat]
    rw [h16]
  rw [← he]
  exact (generated h6).pow_mem hc 16

theorem generated_transitive [NeZero m] (h6 : Nat.Coprime 6 m)
    (x y : ZMod m) : ∃ g ∈ generated h6, g x = y := by
  let n := (y-x).val
  refine ⟨(translation (1 : ZMod m))^n,
    (generated h6).pow_mem (unit_translation_mem h6) n, ?_⟩
  rw [translation_pow_apply]
  simp only [mul_one]
  dsimp only [n]
  rw [ZMod.natCast_zmod_val]
  ring

theorem common_invariant_constant [NeZero m] (h6 : Nat.Coprime 6 m)
    (f : ZMod m → ℝ) (ha : ∀ x, f (leftMap h6 x)=f x)
    (hb : ∀ x, f (rightMap h6 x)=f x) : ∀ x, f x=f 0 := by
  let S : Subgroup (Equiv.Perm (ZMod m)) := {
    carrier := {g | ∀ x, f (g x)=f x}
    one_mem' := by intro x; rfl
    mul_mem' := by
      intro g h hg hh x
      rw [Equiv.Perm.mul_apply,hg,hh]
    inv_mem' := by
      intro g hg x
      have h := hg (g⁻¹ x)
      have he : g (g⁻¹ x)=x := by
        rw [← Equiv.Perm.mul_apply,mul_inv_cancel]
        rfl
      rw [he] at h
      exact h.symm }
  have hs : generated h6 ≤ S := by
    apply (Subgroup.closure_le S).mpr
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl
    · exact ha
    · exact hb
  intro x
  obtain ⟨g,hg,hx⟩ := generated_transitive h6 0 x
  have h := (hs hg) 0
  simpa only [hx] using h

theorem harmonic_constant [NeZero m] (h6 : Nat.Coprime 6 m)
    (f : ZMod m → ℝ) {p : ℝ} (hp : 0<p) (hp1 : p<1)
    (hf : ∀ x, f x=p*f (leftMap h6 x)+(1-p)*f (rightMap h6 x)) :
    ∀ x, f x=f 0 := by
  obtain ⟨ha,hb⟩ := harmonic_common_invariant (leftMap h6) (rightMap h6) f hp hp1 hf
  exact common_invariant_constant h6 f ha hb

end Modulus
end CollatzConjecture.AuxiliaryModulus

namespace CollatzConjecture.AuxiliaryModulus
open RestrictedMinima
section LegalLifts
variable {m : ℕ} (h6 : Nat.Coprime 6 m)

@[simp] theorem two_val : (two h6 : ZMod m)=2 := by norm_num [two]
@[simp] theorem three_val : (three h6 : ZMod m)=3 := by norm_num [three]

theorem inverse_two : (2 : ZMod m)*(↑(two h6)⁻¹ : ZMod m)=1 := by
  simpa only [two_val] using Units.mul_inv (two h6)

theorem leftMap_clear (x : ZMod m) : 2*leftMap h6 x=3*x := by
  simp only [leftMap,affine_apply,Units.val_mul,three_val,add_zero]
  calc
    _ = 3*((2 : ZMod m)*(↑(two h6)⁻¹ : ZMod m))*x := by ring
    _ = _ := by rw [inverse_two]; ring

theorem rightMap_clear (x : ZMod m) : 8*rightMap h6 x=9*x+1 := by
  simp only [rightMap,affine_apply,Units.val_mul,Units.val_pow_eq_pow_val,three_val]
  calc
    _ = ((2 : ZMod m)*(↑(two h6)⁻¹ : ZMod m))^3*((3 : ZMod m)^2*x+1) := by ring
    _ = _ := by rw [inverse_two]; ring

def branch : Letter → Equiv.Perm (ZMod m)
  | .A => leftMap h6
  | .B => rightMap h6

def shadow : List Letter → ZMod m → ZMod m
  | [], x => x
  | l::W, x => shadow W (branch h6 l x)

theorem step_shadow {l : Letter} {w u : ℕ} (hs : StepOK l w u) :
    (u : ZMod m)=branch h6 l (w : ZMod m) := by
  cases l with
  | A =>
    change 2*u=3*w at hs
    have hnat : (2 : ZMod m)*(u : ZMod m)=3*(w : ZMod m) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        congrArg (fun n : ℕ => (n : ZMod m)) hs
    have he := hnat.trans (leftMap_clear h6 (w : ZMod m)).symm
    have he' := congrArg (fun z : ZMod m => (↑(two h6)⁻¹ : ZMod m)*z) he
    have hu : (↑(two h6)⁻¹ : ZMod m)*2=1 := by
      simpa only [two_val] using Units.inv_mul (two h6)
    simpa only [← mul_assoc,hu,one_mul,branch] using he'
  | B =>
    change 8*u=9*w+1 at hs
    have hnat : (8 : ZMod m)*(u : ZMod m)=9*(w : ZMod m)+1 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ZMod m)) hs
    have he := hnat.trans (rightMap_clear h6 (w : ZMod m)).symm
    have he' := congrArg (fun z : ZMod m => (↑(two h6)⁻¹ : ZMod m)^3*z) he
    have hu : (↑(two h6)⁻¹ : ZMod m)^3*8=1 := by
      calc
        _ = ((2 : ZMod m)*(↑(two h6)⁻¹ : ZMod m))^3 := by ring
        _ = 1 := by rw [inverse_two]; norm_num
    simpa only [← mul_assoc,hu,one_mul,branch] using he'

theorem path_shadow {W : List Letter} {w u : ℕ} (h : Path W w u) :
    (u : ZMod m)=shadow h6 W (w : ZMod m) := by
  induction h with
  | nil x => rfl
  | @cons l W w v u hs hp ih =>
    change (u : ZMod m)=shadow h6 W (branch h6 l (w : ZMod m))
    rw [← step_shadow h6 hs]
    exact ih

/-- Every formal positive word is attained from every auxiliary residue,
with arbitrarily large positive source. There is NO upper source bound. -/
theorem arbitrarily_large_legal_lift [NeZero m] (W : List Letter)
    (a : ZMod m) (H : ℕ) :
    ∃ w u : ℕ, H ≤ w ∧ 0<w ∧ Path W w u ∧
      (w : ZMod m)=a ∧ (u : ZMod m)=shadow h6 W a := by
  obtain ⟨x,y,hx,hpath⟩ := HV18Forward.exists_positive_path W
  let k : ZMod m := (↑(two h6)⁻¹ : ZMod m)^binaryCost W*(a-(x : ZMod m))
  let j : ℕ := k.val+m*H
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hpow : 0<(2 : ℕ)^binaryCost W := by positivity
  have hspan : H ≤ 2^binaryCost W*j := by
    calc
      H ≤ m*H := Nat.le_mul_of_pos_left H hm
      _ ≤ 2^binaryCost W*(m*H) := Nat.le_mul_of_pos_left _ hpow
      _ ≤ 2^binaryCost W*j := Nat.mul_le_mul_left _ (by dsimp [j]; omega)
  have hcastj : (j : ZMod m)=k := by
    simp only [j,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_self,zero_mul,add_zero]
  have hprod : (2 : ZMod m)^binaryCost W*(↑(two h6)⁻¹ : ZMod m)^binaryCost W=1 := by
    rw [← mul_pow,inverse_two,one_pow]
  have hcast : ((x+2^binaryCost W*j : ℕ) : ZMod m)=a := by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hcastj]
    calc
      _ = (x : ZMod m)+
          ((2 : ZMod m)^binaryCost W*(↑(two h6)⁻¹ : ZMod m)^binaryCost W)*
            (a-(x : ZMod m)) := by dsimp only [k]; ring
      _ = a := by rw [hprod]; ring
  have hp := HV18Lift.path_translate hpath j
  refine ⟨x+2^binaryCost W*j,y+3^ternaryCost W*j,by omega,by omega,hp,hcast,?_⟩
  have he := path_shadow h6 hp
  simpa only [hcast] using he

theorem permitted_moduli (m : ℕ) : Nat.Coprime 6 m ↔
    IsUnit (2 : ZMod m) ∧ IsUnit (3 : ZMod m) := by
  have h2 : IsUnit (2 : ZMod m) ↔ Nat.Coprime 2 m := by
    simpa only [Nat.cast_ofNat] using ZMod.isUnit_iff_coprime 2 m
  have h3 : IsUnit (3 : ZMod m) ↔ Nat.Coprime 3 m := by
    simpa only [Nat.cast_ofNat] using ZMod.isUnit_iff_coprime 3 m
  rw [h2,h3]
  change Nat.Coprime (2*3) m ↔ _
  exact Nat.coprime_mul_iff_left

end LegalLifts
#print axioms actual_commutator
#print axioms generated_transitive
#print axioms harmonic_constant
#print axioms arbitrarily_large_legal_lift
end CollatzConjecture.AuxiliaryModulus
