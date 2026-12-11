import Collatz.Community.Ledger.OriginalDyadicReferenceCover

/-! # Vanishing short-clock density at a positive dyadic upper reference

A fixed number of possible positive integral endpoints and odd counts
indexes the final dyadic word. For each reference source and prefix length,
the physical visits have the ordinary ternary multiplicity bound. Their
normalized total tends to zero even when an integral endpoint is periodic.
-/
namespace CollatzConjecture.OriginalDyadicReferenceShort

open Finset Filter Function
open WidePaidProgression WidePaidEnumeration WidePaidShortPaths WidePaidShortClasses WidePaidWordMass
open OriginalRowZeroTwelveShortPath (Short accepts mem_accepts)
open OriginalDyadicWordClearance (PositiveTail)
open OriginalDyadicReferenceEscape (Possible charge total weight)
open private threshold_weight from Collatz.Community.Ledger.OriginalTransientShortPath
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000

private theorem union_bound {ι : Type*} (F : Finset ι) (sets : ι→Finset ℕ) :
    ((F.biUnion sets).card:ℝ) ≤ ∑ i∈F, ((sets i).card:ℝ) := by
  exact_mod_cast card_biUnion_le (s:=F) (t:=sets)

private noncomputable def indices (q N m v z e w b r : ℕ) : Finset ℕ := by
  classical exact (range (count m)).filter fun t=>((z:ℝ)/(N+1:ℕ))*2^e ≤ (3:ℝ)^shortcutOddCount e r ∧
    z+2^(suffixLength w (10*m-b) z)*(3*(v+2^(1000*m+109+q)*t)) ≡ T^[e] r [MOD 3^shortcutOddCount e r]

private noncomputable def fiber (q N m v z e w b : ℕ) : Finset ℕ := by
  classical exact if Possible q N m z e then (range (2^e)).biUnion (indices q N m v z e w b) else ∅

private noncomputable def tags (q N m v z e : ℕ) : Finset ℕ :=
  (range (N+1)).biUnion fun w=>(range (q+1)).biUnion (fiber q N m v z e w)

private def pairs (N m : ℕ) : Finset (ℕ×ℕ) := (Icc 1 (N*2^(100*m))) ×ˢ range (100*m+1)

private noncomputable def envelope (q N m v : ℕ) : Finset ℕ :=
  (pairs N m).biUnion fun key=>tags q N m v key.1 key.2

/-- The only input concerning cheap low-odd words. It is needed only
through the short physical prefix horizon. -/
def High (m A : ℕ) : Prop := ∀ t < count m, ∀ {y j : ℕ}, 0 < y → 196609*y ≤ A+stride m*t →
  j ≤ 100*m → T^[j] y=9*(A+stride m*t)-1 → 10*m ≤ shortcutOddCount j y

private theorem cover {q N m A v : ℕ} (positive : PositiveTail q N) (qm : q ≤ 10*m)
    (far : 2*N ≤ 9*A-1) (big : 2^(1000*m) ≤ A)
    (phase : ∀ t, 2^q*(9*(A+stride m*t)-1)=N+3^(10*m)*(3*(v+2^(1000*m+109+q)*t)))
    (high : High m A) : accepts m A ⊆ envelope q N m v := by
  classical
  intro t member
  obtain ⟨ht,y,j,yp,fee,clock,hit⟩:=mem_accepts.mp member
  have floor : 2*N ≤ 9*(A+stride m*t)-1 := by omega
  obtain ⟨w,b,z,e,r,ww,bb,zp,zz,ee,rr,poss,eligible,orbit⟩:=
    OriginalDyadicReferenceCover.key positive qm floor big (Nat.le_add_right ..) (phase t)
      yp fee clock hit (high t ht yp fee clock hit)
  apply mem_biUnion.mpr
  refine ⟨(z,e),mem_product.mpr ⟨mem_Icc.mpr ⟨zp,zz⟩,mem_range.mpr (by omega)⟩,?_⟩
  unfold tags
  apply mem_biUnion.mpr
  refine ⟨w,mem_range.mpr (by omega),mem_biUnion.mpr ⟨b,mem_range.mpr (by omega),?_⟩⟩
  change t∈fiber q N m v z e w b
  rw [fiber,ite_eq_left poss]
  refine mem_biUnion.mpr ⟨r,mem_range.mpr rr,mem_filter.mpr ⟨mem_range.mpr ht,?_,orbit⟩⟩
  simpa only [Nat.cast_add,Nat.cast_one] using eligible

private theorem class_bound {m e : ℕ} (q N v z w b r : ℕ) (hm : 4 ≤ m) (he : e ≤ 100*m) :
    ((indices q N m v z e w b r).card:ℝ) ≤ (count m:ℝ)*6*
      (if ((z:ℝ)/(N+1:ℕ))*2^e ≤ (3:ℝ)^shortcutOddCount e r then ((3:ℝ)^shortcutOddCount e r)⁻¹ else 0) := by
  classical
  let a:=shortcutOddCount e r
  have size : 3^a ≤ count m := calc
    _ ≤ 3^e := Nat.pow_le_pow_right (by decide) (shortcutOddCount_le e r)
    _ ≤ (2^2)^e := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*e) := (pow_mul ..).symm
    _ ≤ 2^(200*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := count_lower hm
  split_ifs with h
  · have price:=multiplicity (b:=a) (s:=suffixLength w (10*m-b) z) (A:=1000*m+109+q)
      (z:=z) (u:=v) (r:=T^[e] r) (indices q N m v z e w b r) (Or.inr rfl : (3:ℕ)=1 ∨ 3=3) size
      (fun _ hi=>mem_range.mp (mem_filter.mp hi).1) (fun _ hi=>(mem_filter.mp hi).2.2)
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm 6] using price :
      (indices q N m v z e w b r).card*3^a ≤ count m*6)
  · have empty : indices q N m v z e w b r=∅ := eq_empty_iff_forall_notMem.mpr fun _ hi=>
      h ((mem_filter.mp hi).2.1)
    simp [empty]

private noncomputable def cost (N : ℕ) : ℝ := 6*((N+1:ℕ):ℝ)*Real.sqrt (N+1:ℕ)

private theorem fiber_bound {m e : ℕ} (q N v z w b : ℕ) (hm : 4 ≤ m) (he : e ≤ 100*m) (zp : 0 < z) :
    ((fiber q N m v z e w b).card:ℝ) ≤ (count m:ℝ)*cost N*charge q N m (z,e) := by
  classical
  by_cases onSite : Possible q N m z e
  · rw [fiber,ite_eq_left onSite,charge,ite_eq_left onSite]
    calc
      _ ≤ ∑ r∈range (2^e), ((indices q N m v z e w b r).card:ℝ) := union_bound .. 
      _ ≤ (count m:ℝ)*6*WideShortClockCount.eligibleSum e ((z:ℝ)/(N+1:ℕ)) := by
        rw [←residue_sum,Finset.mul_sum]
        exact sum_le_sum fun r _=>class_bound q N v z w b r hm he
      _ ≤ (count m:ℝ)*6*((((z:ℝ)/(N+1:ℕ))*Real.sqrt ((z:ℝ)/(N+1:ℕ)))⁻¹*WideShortClockCount.ρ^e) :=
        mul_le_mul_of_nonneg_left (WideShortClockCount.eligible_word_sum e _ (by positivity)) (by positivity)
      _ = _ := by rw [threshold_weight zp (Nat.zero_lt_succ N)];unfold cost weight;ring
  · simp [fiber,charge,onSite]

private noncomputable def factor (q N : ℕ) : ℝ := (N+1:ℕ)*(q+1:ℕ)*cost N

private theorem tags_bound {m e : ℕ} (q N v z : ℕ) (hm : 4 ≤ m) (he : e ≤ 100*m) (zp : 0 < z) :
    ((tags q N m v z e).card:ℝ) ≤ (count m:ℝ)*factor q N*charge q N m (z,e) := by
  classical
  unfold tags
  calc
    _ ≤ ∑ w∈range (N+1), (((range (q+1)).biUnion (fiber q N m v z e w)).card:ℝ) := union_bound ..
    _ ≤ ∑ w∈range (N+1), ∑ b∈range (q+1), ((fiber q N m v z e w b).card:ℝ) :=
      sum_le_sum fun w _=>union_bound ..
    _ ≤ ∑ _w∈range (N+1), ∑ _b∈range (q+1), (count m:ℝ)*cost N*charge q N m (z,e) :=
      sum_le_sum fun w _=>sum_le_sum fun b _=>fiber_bound q N v z w b hm he zp
    _ = _ := by simp [factor];ring

private theorem envelope_bound (q N m v : ℕ) (hm : 4 ≤ m) :
    ((envelope q N m v).card:ℝ) ≤ (count m:ℝ)*factor q N*total q N m := by
  classical
  unfold envelope
  calc
    _ ≤ ∑ key∈pairs N m, ((tags q N m v key.1 key.2).card:ℝ) := union_bound ..
    _ ≤ ∑ key∈pairs N m, (count m:ℝ)*factor q N*charge q N m key := by
      apply sum_le_sum
      rintro ⟨z,e⟩ h
      obtain ⟨hs,ht⟩:=mem_product.mp h
      exact tags_bound q N v z hm (by have :=mem_range.mp ht;omega) (mem_Icc.mp hs).1
    _ = ((count m:ℝ)*factor q N)*∑ key∈pairs N m, charge q N m key := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (OriginalDyadicReferenceEscape.finite_sum_le q N m _)
      (by unfold factor cost;positivity)

/-- Uniform vanishing on every large block with this dyadic reference and
the stated exclusion of affordable low-odd incoming paths. -/
theorem scaled (q N K : ℕ) (positive : PositiveTail q N) :
    ∀ᶠ m in atTop, ∀ A : ℕ, 2^(1000*m) ≤ A →
    2^q*(9*A-1) ≡ N [MOD 3^(10*m+1)] → High m A →
    K*(accepts m A).card ≤ count m := by
  have lim : Tendsto (fun m=>((K:ℝ)*factor q N)*total q N m) atTop (nhds 0) := by
    simpa only [mul_zero] using (OriginalDyadicReferenceEscape.vanishes q N).const_mul ((K:ℝ)*factor q N)
  filter_upwards [eventually_ge_atTop (2*N+q+4),lim.eventually_lt_const (by norm_num : (0:ℝ)<1)] with m large nearZero
  intro A big near high
  have base:=Nat.lt_two_pow_self (n:=1000*m)
  have far : 2*N ≤ 9*A-1 := by omega
  have room : N ≤ 2^q*(9*A-1) := (show N ≤ 9*A-1 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨v,phase⟩:=OriginalDyadicReferenceCover.address (by omega : 1 ≤ m) (by omega : 0 < A) room near
  have subset:=card_le_card (cover positive (by omega : q ≤ 10*m) far big phase high)
  have bound:=envelope_bound q N m v (by omega)
  have result : (K:ℝ)*((accepts m A).card:ℝ) ≤ (count m:ℝ) := calc
    _ ≤ (K:ℝ)*(((count m:ℝ)*factor q N)*total q N m) :=
      mul_le_mul_of_nonneg_left ((by exact_mod_cast subset : ((accepts m A).card:ℝ) ≤ (envelope q N m v).card).trans bound) (by positivity)
    _ = (count m:ℝ)*(((K:ℝ)*factor q N)*total q N m) := by ring
    _ ≤ (count m:ℝ)*1 := mul_le_mul_of_nonneg_left nearZero.le (by positivity)
    _ = _ := mul_one _
  exact_mod_cast result

#print axioms scaled
end CollatzConjecture.OriginalDyadicReferenceShort
