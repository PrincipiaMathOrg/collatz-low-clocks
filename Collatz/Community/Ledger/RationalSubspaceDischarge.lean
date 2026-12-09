import Mathlib
import Collatz.Community.Ledger.RationalSubspaceCore12
import Collatz.Community.Ledger.HV06CapacityLimit

/-!
# The exact rational Subspace Theorem input used by HV06

The full Subspace Theorem proof is Ralf Stephan's Apache2.0 library,
https://github.com/rwst/Subspace-Theorems at commit
2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d, ported to Lean4.36.0
and packaged in RationalSubspaceLibrary01 through RationalSubspaceLibrary07
and RationalSubspaceCore01 through RationalSubspaceCore12, with original
credit and license. Unused auxiliary results and examples are omitted.
This file supplies the exact rational three-place specialization and
the unconditional application to the previously accepted HV06 limit.
No theorem of the Subspace Theorem library is claimed as new mathematics.

`rationalSubspaceInput` has no hypotheses. All constants, dimensions,
nonprimitive integer points and exceptional rational relations match
HV06Subspace.RationalSubspaceInput literally.
The only axioms used are the standard logical axioms of Lean.

Connection to Collatz: no known implication from the fixed-root capacity
limit to either central obligation. Both central obligations remain open.
-/

/-! Specialization work for the user-requested rational Subspace Theorem.
The imported library supplies the full Subspace Theorem proof.
The following finite linear algebra steps are unconditional. -/

namespace CollatzConjecture.HV06RationalSubspace

open Finset Module
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def sumForm (c : ι → ℚ) : Dual ℚ (ι → ℚ) :=
  ∑ i, c i • (LinearMap.proj i : Dual ℚ (ι → ℚ))

@[simp] theorem sumForm_apply (c x : ι → ℚ) : sumForm c x = ∑ i, c i*x i := by
  simp [sumForm,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

noncomputable def replacement (c : ι → ℚ) (j i : ι) : Dual ℚ (ι → ℚ) := by
  classical
  exact if i=j then sumForm c else LinearMap.proj i

theorem independent_replacement (c : ι → ℚ) (j : ι) (hc : c j ≠ 0) :
    LinearIndependent ℚ (replacement c j) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hej (i : ι) : replacement c j i (Pi.single j 1) = if i=j then c j else 0 := by
    by_cases h : i=j
    · subst i
      simp [replacement,Pi.single_apply]
    · simp [replacement,h]
  have haj := congrArg (fun f : Dual ℚ (ι → ℚ) => f (Pi.single j 1)) ha
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply,hej] at haj
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ] at haj
  have haj0 : a j=0 := (mul_eq_zero.mp haj).resolve_right hc
  intro k
  have hk := congrArg (fun f : Dual ℚ (ι → ℚ) => f (Pi.single k 1)) ha
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] at hk
  have he (i : ι) : a i*replacement c j i (Pi.single k 1) = a i*((Pi.single k (1:ℚ) : ι → ℚ) i) := by
    by_cases hij : i=j
    · subst i
      simp [haj0]
    · simp [replacement,hij]
  simp only [he] at hk
  simpa [Pi.single_apply,eq_comm] using hk

theorem independent_coordinates : LinearIndependent ℚ (fun i : ι =>
    (LinearMap.proj i : Dual ℚ (ι → ℚ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  have hk := congrArg (fun f : Dual ℚ (ι → ℚ) => f (Pi.single k 1)) ha
  simpa [LinearMap.sum_apply,LinearMap.smul_apply,Pi.single_apply,smul_eq_mul,eq_comm] using hk

/-- A proper finite dimensional rational subspace is contained in a
nonzero rational hyperplane. This is the conclusion format used by HV06. -/
theorem proper_subspace_form {V : Submodule ℚ (ι → ℚ)} (hV : V ≠ ⊤) :
    ∃ a : ι → ℚ, a ≠ 0 ∧ ∀ x∈V, ∑ i,a i*x i=0 := by
  classical
  obtain ⟨f,hf0,hfV⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hV)
    inferInstance
  have hfx (x : ι → ℚ) : f x = ∑ i,(f (fun j=>if i=j then 1 else 0))*x i := by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    exact Finset.sum_congr rfl (fun i _=>by rw [smul_eq_mul,mul_comm])
  refine ⟨fun i=>f (fun j=>if i=j then 1 else 0),?_,?_⟩
  · intro hz
    apply hf0
    apply LinearMap.ext
    intro x
    rw [hfx x,LinearMap.zero_apply]
    exact Finset.sum_eq_zero (fun i _=>by rw [show f (fun j=>if i=j then 1 else 0)=0 from congrFun hz i,zero_mul])
  · intro x hx
    have h : f x∈V.map f := Submodule.mem_map_of_mem hx
    rw [hfV,Submodule.mem_bot] at h
    rwa [←hfx x]

end CollatzConjecture.HV06RationalSubspace


namespace CollatzConjecture.HV06RationalSubspace

open Finset NumberField Height
open scoped Classical

noncomputable def dyadicPlace : FinitePlace ℚ := Rat.finitePlace ⟨2,by decide⟩
noncomputable def ternaryPlace : FinitePlace ℚ := Rat.finitePlace ⟨3,by decide⟩

theorem dyadic_ne_ternary : dyadicPlace ≠ ternaryPlace := by
  intro h
  have hh := Rat.finitePlace_injective h
  have := congrArg (fun p : Nat.Primes=>p.val) hh
  norm_num at this

@[simp] theorem dyadicPlace_apply (q : ℚ) : dyadicPlace q = HV06Subspace.pnorm 2 q := by
  unfold dyadicPlace HV06Subspace.pnorm
  exact Rat.finitePlace_apply _ _

@[simp] theorem ternaryPlace_apply (q : ℚ) : ternaryPlace q = HV06Subspace.pnorm 3 q := by
  unfold ternaryPlace HV06Subspace.pnorm
  exact Rat.finitePlace_apply _ _

variable {ι : Type*} [Fintype ι]

noncomputable def forms (c : ι → ℚ) (j : ι) (v : AbsoluteValue ℚ ℝ) (i : ι) :
    Module.Dual ℚ (ι → ℚ) := by
  classical
  exact if v=dyadicPlace.1 then replacement c j i else LinearMap.proj i

theorem forms_independent_infinite (c : ι → ℚ) (j : ι) :
    LinearIndependent ℚ (forms c j Rat.infinitePlace.1) := by
  classical
  have hn : Rat.infinitePlace.1 ≠ dyadicPlace.1 := by
    rw [show dyadicPlace.1=Rat.AbsoluteValue.padic 2 from Rat.finitePlace_val _]
    exact Rat.infinitePlace_val_ne_padic ⟨2,by decide⟩
  have heq : forms c j Rat.infinitePlace.1 = (fun i=>(LinearMap.proj i : Module.Dual ℚ (ι → ℚ))) := by
    funext i
    exact ite_eq_right hn
  rw [heq]
  exact independent_coordinates

theorem forms_independent_finite (c : ι → ℚ) (j : ι) (hc : c j ≠ 0)
    (v : FinitePlace ℚ) (hv : v∈({dyadicPlace,ternaryPlace}:Finset (FinitePlace ℚ))) :
    LinearIndependent ℚ (forms c j v.1) := by
  classical
  rcases Finset.mem_insert.mp hv with hv | hv
  · subst v
    have heq : forms c j dyadicPlace.1 = replacement c j := by
      funext i
      exact ite_eq_left rfl
    rw [heq]
    exact independent_replacement c j hc
  · have he : v=ternaryPlace := Finset.mem_singleton.mp hv
    subst v
    have hn : ternaryPlace.1 ≠ dyadicPlace.1 := fun h=>dyadic_ne_ternary (Subtype.ext h.symm)
    have heq : forms c j ternaryPlace.1 = (fun i=>(LinearMap.proj i : Module.Dual ℚ (ι → ℚ))) := by
      funext i
      exact ite_eq_right hn
    rw [heq]
    exact independent_coordinates

/-- The projective height of an integer point is bounded by the part at
infinity and any selected finite places. This is the normalization step
of the external library, specialized without a primitivity assumption. -/
theorem integer_height_le (S : Finset (FinitePlace ℚ)) {x : ι → ℤ}
    (hx : (fun i=>(x i:ℚ)) ≠ 0) :
    mulHeight (fun i=>(x i:ℚ)) ≤ (⨆ i,|(x i:ℝ)|)*∏v∈S,⨆i,v (x i:ℚ) := by
  classical
  have harch : (∏ v : InfinitePlace ℚ,(⨆i,v (x i:ℚ))^v.mult) = ⨆i,|(x i:ℝ)| := by
    rw [Fintype.prod_unique]
    have hd : (default : InfinitePlace ℚ)=Rat.infinitePlace := Subsingleton.elim _ _
    rw [hd,NumberField.InfinitePlace.IsReal.mult_eq_one Rat.isReal_infinitePlace,pow_one]
    simp only [Rat.infinitePlace_apply,Rat.cast_abs,Rat.cast_intCast]
  let M : FinitePlace ℚ → ℝ := fun v=>⨆i,v (x i:ℚ)
  let G : FinitePlace ℚ → ℝ := fun v=>if v∈S then M v else 1
  have hM0 : ∀ v,0 ≤ M v := fun v=>Real.iSup_nonneg (fun i=>AbsoluteValue.nonneg _ _)
  have hsupp : Function.mulSupport G ⊆ (S:Set (FinitePlace ℚ)) := by
    intro v hv
    by_contra h
    exact hv (by simp only [G]; rw [ite_eq_right (by simpa using h)])
  have hMG : M ≤ G := by
    intro v
    by_cases hv : v∈S
    · simp only [G,ite_eq_left hv]
      exact le_rfl
    · simp only [G,ite_eq_right hv]
      exact Real.iSup_le (fun i=>v.apply_intCast_le_one (x i)) zero_le_one
  have hMsupp : Function.HasFiniteMulSupport M := by
    have hx' : (fun i=>(x i:ℚ)) ≠ 0 := hx
    obtain ⟨i₀,hi₀⟩ := Function.ne_iff.mp hx'
    have hsingle := NumberField.FinitePlace.hasFiniteMulSupport hi₀
    apply hsingle.subset
    intro v hv
    by_contra h
    have hxeq : v (x i₀:ℚ)=1 := by simpa only [Function.mem_mulSupport] using not_not.mp h
    have hone : M v=1 := le_antisymm
      (Real.iSup_le (fun i=>v.apply_intCast_le_one (x i)) zero_le_one)
      (by
        have hlo : v (x i₀:ℚ) ≤ M v :=
          le_ciSup (f:=fun i=>v (x i:ℚ)) (Finite.bddAbove_range _) i₀
        simpa only [hxeq] using hlo)
    exact hv hone
  have hfin : (∏ᶠ v,M v) ≤ ∏v∈S,M v := by
    calc
      _ ≤ ∏ᶠ v,G v := finprod_le_finprod₀
        hMsupp hM0
        (S.finite_toSet.subset hsupp) hMG
      _ = ∏v∈S,G v := finprod_eq_finsetProd_of_mulSupport_subset G hsupp
      _ = _ := Finset.prod_congr rfl (fun v hv=>by simp only [G,ite_eq_left hv])
  rw [NumberField.mulHeight_eq hx,harch]
  exact mul_le_mul_of_nonneg_left hfin (Real.iSup_nonneg (fun i=>abs_nonneg (x i:ℝ)))

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable def rawProduct (c : ι → ℚ) (j : ι) (x : ι → ℤ) : ℝ :=
  (∏ i,|(x i:ℝ)|)*(HV06Subspace.pnorm 2 (∑ i,c i*(x i:ℚ))*
    (∏ i,HV06Subspace.pnorm 2 (x i:ℚ))/HV06Subspace.pnorm 2 (x j:ℚ))*
      ∏ i,HV06Subspace.pnorm 3 (x i:ℚ)

theorem rawProduct_nonneg (c : ι → ℚ) (j : ι) (x : ι → ℤ) : 0 ≤ rawProduct c j x := by
  unfold rawProduct
  exact mul_nonneg (mul_nonneg (prod_nonneg (fun i _=>abs_nonneg _))
    (div_nonneg (mul_nonneg (HV06Subspace.pnorm_nonneg _ _) (prod_nonneg
      (fun i _=>HV06Subspace.pnorm_nonneg _ _))) (HV06Subspace.pnorm_nonneg _ _)))
    (prod_nonneg (fun i _=>HV06Subspace.pnorm_nonneg _ _))

theorem rawProduct_scale (d : ℚ) (c : ι → ℚ) (j : ι) (x : ι → ℤ) :
    rawProduct (fun i=>d*c i) j x = HV06Subspace.pnorm 2 d*rawProduct c j x := by
  have he : (∑ i,d*c i*(x i:ℚ))=d*(∑ i,c i*(x i:ℚ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold rawProduct
  rw [he,HV06Subspace.pnorm_mul]
  ring

/-- Scaling just the dyadic replacement form absorbs ANY positive
constant in the exact HV06 input, without discarding bounded heights. -/
theorem exists_dyadic_scale (C : ℝ) :
    ∃ d : ℚ,d ≠ 0 ∧ HV06Subspace.pnorm 2 d*C ≤ 1 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
  refine ⟨(2:ℚ)^k,by positivity,?_⟩
  have htwo : HV06Subspace.pnorm 2 (2:ℚ) = (2:ℝ)⁻¹ := by
    unfold HV06Subspace.pnorm
    change ((padicNorm 2 ((2:ℕ):ℚ):ℚ):ℝ) = (2:ℝ)⁻¹
    rw [padicNorm.padicNorm_p_of_prime]
    norm_num
  rw [HV06Subspace.pnorm_pow,htwo,inv_pow]
  calc
    _ ≤ ((2:ℝ)^k)⁻¹*((2:ℝ)^k) := mul_le_mul_of_nonneg_left hk.le (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

end CollatzConjecture.HV06RationalSubspace


namespace CollatzConjecture.HV06RationalSubspace

open Finset NumberField Height Module
open scoped Classical

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {ι : Type*} [Fintype ι]

noncomputable def sourceSize (x : ι → ℤ) : ℝ := ⨆i,|(x i:ℝ)|
noncomputable def selectedHeight (x : ι → ℤ) : ℝ := sourceSize x*
  ((⨆i,dyadicPlace (x i:ℚ))*(⨆i,ternaryPlace (x i:ℚ)))

theorem height_le_selected {x : ι → ℤ} (hx : (fun i=>(x i:ℚ)) ≠ 0) :
    mulHeight (fun i=>(x i:ℚ)) ≤ selectedHeight x := by
  have hh := integer_height_le {dyadicPlace,ternaryPlace} hx
  simpa only [Finset.prod_pair dyadic_ne_ternary,sourceSize,selectedHeight] using hh

theorem height_le_source {x : ι → ℤ} (hx : (fun i=>(x i:ℚ)) ≠ 0) :
    mulHeight (fun i=>(x i:ℚ)) ≤ sourceSize x := by
  simpa only [Finset.prod_empty,mul_one,sourceSize] using integer_height_le ∅ hx

theorem dyadic_product (c : ι → ℚ) (j : ι) (x : ι → ℤ) (hxj : x j ≠ 0) :
    (∏i,dyadicPlace (replacement c j i (fun k=>(x k:ℚ)))) =
      HV06Subspace.pnorm 2 (∑i,c i*(x i:ℚ))*(∏i,HV06Subspace.pnorm 2 (x i:ℚ))/
        HV06Subspace.pnorm 2 (x j:ℚ) := by
  have hn : HV06Subspace.pnorm 2 (x j:ℚ) ≠ 0 :=
    (HV06Subspace.pnorm_pos 2 (by exact_mod_cast hxj)).ne'
  have hsplit := Finset.mul_prod_erase (Finset.univ : Finset ι)
    (fun i=>dyadicPlace (replacement c j i (fun k=>(x k:ℚ)))) (mem_univ j)
  rw [←hsplit]
  have hj : replacement c j j=sumForm c := ite_eq_left rfl
  rw [hj,sumForm_apply,dyadicPlace_apply]
  have he : (∏i∈univ.erase j,dyadicPlace (replacement c j i (fun k=>(x k:ℚ)))) =
      ∏i∈univ.erase j,HV06Subspace.pnorm 2 (x i:ℚ) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij := (Finset.mem_erase.mp hi).1
    have hh : replacement c j i=LinearMap.proj i := ite_eq_right hij
    rw [hh,LinearMap.proj_apply,dyadicPlace_apply]
  rw [he]
  have hsplit' := Finset.mul_prod_erase (Finset.univ : Finset ι)
    (fun i=>HV06Subspace.pnorm 2 (x i:ℚ)) (mem_univ j)
  apply (eq_div_iff hn).mpr
  rw [←hsplit']
  ring

theorem approx_eq_raw_div_height (c : ι → ℚ) (j : ι) (x : ι → ℤ) (hxj : x j ≠ 0) :
    approxProd {Rat.infinitePlace} {dyadicPlace,ternaryPlace} (fun v=>v) (forms c j)
      (fun i=>(x i:ℚ)) = rawProduct c j x/(selectedHeight x)^Fintype.card ι := by
  have hInfNe : Rat.infinitePlace.1 ≠ dyadicPlace.1 := by
    rw [show dyadicPlace.1=Rat.AbsoluteValue.padic 2 from Rat.finitePlace_val _]
    exact Rat.infinitePlace_val_ne_padic ⟨2,by decide⟩
  have hn3 : ternaryPlace.1 ≠ dyadicPlace.1 :=
    fun h=>dyadic_ne_ternary (Subtype.ext h.symm)
  have hinf (i : ι) : Rat.infinitePlace.1
      (forms c j Rat.infinitePlace.1 i (fun k=>(x k:ℚ))) = |(x i:ℝ)| := by
    have hh : forms c j Rat.infinitePlace.1 i=LinearMap.proj i := ite_eq_right hInfNe
    rw [hh,LinearMap.proj_apply]
    change Rat.infinitePlace (x i:ℚ)=_
    rw [Rat.infinitePlace_apply]
    simp only [Rat.cast_abs,Rat.cast_intCast]
  have h3 (i : ι) : ternaryPlace.1
      (forms c j ternaryPlace.1 i (fun k=>(x k:ℚ))) = HV06Subspace.pnorm 3 (x i:ℚ) := by
    have hh : forms c j ternaryPlace.1 i=LinearMap.proj i := ite_eq_right hn3
    rw [hh,LinearMap.proj_apply]
    exact ternaryPlace_apply _
  have h2 (i : ι) : forms c j dyadicPlace.1 i=replacement c j i := ite_eq_left rfl
  have harch : (⨆i,Rat.infinitePlace (x i:ℚ))=sourceSize x := by
    simp only [Rat.infinitePlace_apply,Rat.cast_abs,Rat.cast_intCast,sourceSize]
  unfold approxProd
  simp only [Finset.prod_singleton,Finset.prod_pair dyadic_ne_ternary,
    NumberField.InfinitePlace.IsReal.mult_eq_one Rat.isReal_infinitePlace,pow_one,
    Algebra.algebraMap_self_apply,hinf,h3,h2]
  simp only [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ]
  rw [harch]
  change (∏i,|(x i:ℝ)|)/(sourceSize x)^Fintype.card ι *
    (((∏i,dyadicPlace (replacement c j i (fun k=>(x k:ℚ))))/
      (⨆i,dyadicPlace (x i:ℚ))^Fintype.card ι)*
    ((∏i,HV06Subspace.pnorm 3 (x i:ℚ))/(⨆i,ternaryPlace (x i:ℚ))^Fintype.card ι)) = _
  rw [dyadic_product c j x hxj]
  unfold rawProduct selectedHeight
  simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

end CollatzConjecture.HV06RationalSubspace


namespace CollatzConjecture.HV06RationalSubspace

open Finset NumberField Height Module
open scoped Classical

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {ι : Type*} [Fintype ι] [Nontrivial ι]

theorem finite_integer_cover (c : ι → ℚ) (j : ι) (hc : c j ≠ 0)
    (C : ℝ) (_hC : 0 < C) (η : ℝ) (hη : 0 < η) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V∈T,V ≠ ⊤) ∧
      ∀ x : ι → ℤ,x j ≠ 0 → rawProduct c j x ≤ C*(sourceSize x)^(-η) →
        ∃ V∈T,(fun i=>(x i:ℚ))∈V := by
  obtain ⟨d,hd,hscale⟩ := exists_dyadic_scale C
  let cd : ι → ℚ := fun i=>d*c i
  obtain ⟨T,hT,hcov⟩ := NumberField.exists_finset_submodule_of_approxProd_le
    {Rat.infinitePlace} {dyadicPlace,ternaryPlace} (forms cd j)
    (fun v hv=>by
      have he : v=Rat.infinitePlace := Finset.mem_singleton.mp hv
      subst v
      exact forms_independent_infinite cd j)
    (forms_independent_finite cd j (mul_ne_zero hd hc)) hη
  refine ⟨T,hT,?_⟩
  intro x hxj hraw
  have hx : (fun i=>(x i:ℚ)) ≠ 0 := by
    intro he
    have hj := congrFun he j
    simp only [Pi.zero_apply] at hj
    exact hxj (by exact_mod_cast hj)
  let H := mulHeight (fun i=>(x i:ℚ))
  have hH : 0 < H := mulHeight_pos _
  have hHD : H ≤ selectedHeight x := height_le_selected hx
  have hHM : H ≤ sourceSize x := height_le_source hx
  have hD : 0 < selectedHeight x := hH.trans_le hHD
  have hM : 0 < sourceSize x := hH.trans_le hHM
  have hraw' : rawProduct cd j x ≤ (sourceSize x)^(-η) := by
    rw [rawProduct_scale]
    calc
      _ ≤ HV06Subspace.pnorm 2 d*(C*(sourceSize x)^(-η)) :=
        mul_le_mul_of_nonneg_left hraw (HV06Subspace.pnorm_nonneg _ _)
      _ = (HV06Subspace.pnorm 2 d*C)*(sourceSize x)^(-η) := by ring
      _ ≤ 1*(sourceSize x)^(-η) := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hM.le _)
      _ = _ := one_mul _
  apply hcov (fun i=>(x i:ℚ)) hx
  rw [approx_eq_raw_div_height cd j x hxj]
  calc
    _ ≤ (sourceSize x)^(-η)/(selectedHeight x)^Fintype.card ι :=
      div_le_div_of_nonneg_right hraw' (pow_nonneg hD.le _)
    _ ≤ H^(-η)/(selectedHeight x)^Fintype.card ι :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hH hHM (by linarith))
        (pow_nonneg hD.le _)
    _ ≤ H^(-η)/H^Fintype.card ι :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hH.le _) (pow_pos hH _)
        (pow_le_pow_left₀ hH.le hHD _)
    _ = H^(-(Fintype.card ι:ℝ)-η) := by
      rw [←Real.rpow_natCast,←Real.rpow_sub hH]
      congr 1
      ring

/-- The exact outside input of the accepted HV06 proof, now derived from
the ported full rational three-place Subspace Theorem. -/
theorem rationalSubspaceInput : HV06Subspace.RationalSubspaceInput := by
  intro I hcard c hc j hj C hC η hη
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp
    (by simpa only [Fintype.card_coe] using (show 1<I.card by omega))
  let ji : I := ⟨j,hj⟩
  let ci : I → ℚ := fun i=>c i.val
  obtain ⟨T,hT,hcover⟩ := finite_integer_cover ci ji (hc j hj) C hC η hη
  have hforms : ∀ V : T,∃ a : I → ℚ,a ≠ 0 ∧ ∀ x∈(V.val:Submodule ℚ (I → ℚ)),∑i,a i*x i=0 := by
    intro V
    exact proper_subspace_form (hT V.val V.property)
  choose a ha0 haV using hforms
  let coeff : T → ℕ → ℚ := fun V n=>if h:n∈I then a V ⟨n,h⟩ else 0
  let R := (univ : Finset T).image coeff
  refine ⟨R,?_,?_⟩
  · intro b hb
    obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (ha0 V)
    change a V i ≠ 0 at hi
    refine ⟨i.val,i.property,?_⟩
    simpa only [coeff,dite_eq_left i.property] using hi
  · intro x hx hp
    let xi : I → ℤ := fun i=>x i.val
    have hxj : xi ji ≠ 0 := hx j hj
    have hxi : (fun i=>(xi i:ℚ)) ≠ 0 := by
      intro he
      have he' := congrFun he ji
      simp only [Pi.zero_apply] at he'
      exact hxj (by exact_mod_cast he')
    have hMpos : 0 < sourceSize xi := (mulHeight_pos _).trans_le (height_le_source hxi)
    have hM : sourceSize xi ≤ (HV06Subspace.maxHeight I x:ℝ) := by
      apply ciSup_le
      intro i
      have hi : (x i.val).natAbs ≤ HV06Subspace.maxHeight I x :=
        Finset.le_sup (f:=fun k=>(x k).natAbs) i.property
      have hab : |(x i.val:ℝ)| = ((x i.val).natAbs:ℝ) := by
        rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
      change |(x i.val:ℝ)| ≤ _
      rw [hab]
      exact_mod_cast hi
    have heq : rawProduct ci ji xi = HV06Subspace.localProduct I c j x := by
      unfold rawProduct HV06Subspace.localProduct HV06Subspace.outside HV06Subspace.value
      dsimp only [ci,ji,xi]
      rw [Finset.sum_coe_sort I (fun i=>c i*(x i:ℚ)),
        Finset.prod_coe_sort I (fun i=>|(x i:ℝ)|),
        Finset.prod_coe_sort I (fun i=>HV06Subspace.pnorm 2 (x i:ℚ)),
        Finset.prod_coe_sort I (fun i=>HV06Subspace.pnorm 3 (x i:ℚ))]
      simp only [Finset.prod_mul_distrib]
      ring
    have hraw : rawProduct ci ji xi ≤ C*(sourceSize xi)^(-η) := by
      rw [heq]
      exact hp.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hMpos hM (by linarith)) hC.le)
    obtain ⟨V,hVT,hxV⟩ := hcover xi hxj hraw
    let vt : T := ⟨V,hVT⟩
    refine ⟨coeff vt,Finset.mem_image.mpr ⟨vt,mem_univ _,rfl⟩,?_⟩
    unfold HV06Subspace.value
    rw [←Finset.sum_coe_sort]
    have hh := haV vt (fun i=>(xi i:ℚ)) hxV
    convert hh using 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [coeff,dite_eq_left i.property,xi]

end CollatzConjecture.HV06RationalSubspace


namespace CollatzConjecture.HV06RationalSubspace
open Filter
open scoped Topology
/-- The original HV06 full physical capacity limit, with its outside
Subspace Theorem hypothesis discharged by the proof above. -/
theorem capacity_loglog_tendsto_zero :
    ∀ C : ℝ, Tendsto (fun N : ℕ => HV06PhysicalCapacity.fullWordCapacity
      ⌈C*Real.log (Real.log (N:ℝ))⌉₊ N) atTop (𝓝 0) :=
  HV06CapacityLimit.capacity_loglog_tendsto_zero rationalSubspaceInput
end CollatzConjecture.HV06RationalSubspace
