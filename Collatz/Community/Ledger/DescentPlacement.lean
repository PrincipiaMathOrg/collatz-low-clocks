import Collatz.Community.Ledger.CompleteRunNormalization
import Collatz.Community.Ledger.ThreeHeavyMinimaSharpness

/-!
Sharp fixed-excess placement bounds for actual descent offsets.
The generic descent identities and offset definition are imported unchanged
from the separate CompleteRunNormalization author.
-/
namespace CollatzConjecture.DescentPlacement
open Finset CompleteRunNormalization
set_option maxHeartbeats 2000000

def early (b : ℕ) (i : ℕ) : ℕ := if i=0 then 2+b else 2
def late (n b : ℕ) (i : ℕ) : ℕ := if i=n then 2+b else 2

/-- Identifies the imported recurrence with the offset sum in MID01. -/
theorem intercept_sum (e : ℕ → ℕ) (n : ℕ) :
    intercept e n=∑ j∈range n,3^(n-1-j)*2^valuationSum e j := by
  induction n with
  | zero => simp [intercept]
  | succ n ih =>
    rw [intercept,ih,sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have he : n-j=(n-1-j)+1 := by have := mem_range.mp hj;omega
    rw [he,pow_succ]
    ring

theorem prefix_congr {e f : ℕ → ℕ} {n : ℕ} (h : ∀ i<n,e i=f i) :
    valuationSum e n=valuationSum f n := by
  apply sum_congr rfl
  intro i hi
  exact h i (mem_range.mp hi)

theorem prefix_gap (e : ℕ → ℕ) (n j : ℕ) (hj : j≤n)
    (he : ∀ i<n,2≤e i) :
    valuationSum e j+2*(n-j)≤valuationSum e n := by
  induction n with
  | zero =>
    have h0 : j=0 := by omega
    subst j
    simp [valuationSum]
  | succ n ih =>
    by_cases h : j=n+1
    · subst j;simp
    · have hjn : j≤n := by omega
      have hprev := ih hjn (fun i hi => he i (by omega))
      have hlast := he n (by omega)
      rw [valuationSum_succ]
      omega

theorem offset_mono (e f : ℕ → ℕ) (n : ℕ)
    (h : ∀ j<n,valuationSum e j≤valuationSum f j) :
    intercept e n ≤ intercept f n := by
  induction n with
  | zero => simp [intercept]
  | succ n ih =>
    have hc := ih (fun j hj => h j (by omega))
    have hp := Nat.pow_le_pow_right (by decide : 0<2) (h n (by omega))
    simp only [intercept]
    omega

theorem offset_eq_iff_prefixes (e f : ℕ → ℕ) (n : ℕ)
    (h : ∀ j<n,valuationSum e j≤valuationSum f j) :
    intercept e n=intercept f n ↔ ∀ j<n,valuationSum e j=valuationSum f j := by
  revert h
  induction n with
  | zero => simp [intercept]
  | succ n ih =>
    intro h
    have hprev : ∀ j<n,valuationSum e j≤valuationSum f j := fun j hj => h j (by omega)
    constructor
    · intro hc
      have hm := offset_mono e f n hprev
      have hp := Nat.pow_le_pow_right (by decide : 0<2) (h n (by omega))
      simp only [intercept] at hc
      have hco : intercept e n=intercept f n := by omega
      have hpow : (2:ℕ)^valuationSum e n=2^valuationSum f n := by omega
      have hsum := Nat.pow_right_injective (by decide : 2≤(2:ℕ)) hpow
      intro j hj
      by_cases heq : j=n
      · simpa only [heq] using hsum
      · exact (ih hprev).mp hco j (by omega)
    · intro heq
      simp only [intercept]
      rw [(ih hprev).mpr (fun j hj => heq j (by omega)),heq n (by omega)]

theorem offset_eq_iff_vector (e f : ℕ → ℕ) (n : ℕ)
    (h : ∀ j<n,valuationSum e j≤valuationSum f j)
    (htotal : valuationSum e n=valuationSum f n) :
    intercept e n=intercept f n ↔ ∀ i<n,e i=f i := by
  constructor
  · intro hc
    have hp := (offset_eq_iff_prefixes e f n h).mp hc
    have allp (j : ℕ) (hj : j≤n) : valuationSum e j=valuationSum f j := by
      by_cases hjn : j<n
      · exact hp j hjn
      · have heq : j=n := by omega
        simpa only [heq] using htotal
    intro i hi
    have h₀ := allp i (by omega)
    have h₁ := allp (i+1) (by omega)
    rw [valuationSum_succ,valuationSum_succ] at h₁
    omega
  · intro he
    apply (offset_eq_iff_prefixes e f n h).mpr
    intro j hj
    exact prefix_congr (fun i hi => he i (by omega))

theorem base_prefix (n : ℕ) : valuationSum (fun _ => 2) n=2*n := by
  simp [valuationSum,mul_comm]

theorem early_prefix (b n : ℕ) : valuationSum (early b) (n+1)=2*(n+1)+b := by
  induction n with
  | zero => simp [valuationSum,early]
  | succ n ih => rw [valuationSum_succ,ih];simp [early];omega

theorem late_prefix (n b j : ℕ) (hj : j≤n) : valuationSum (late n b) j=2*j := by
  rw [←base_prefix j]
  exact prefix_congr (fun i hi => by
    have hne : i≠n := by omega
    simp [late,hne])

theorem late_total (n b : ℕ) : valuationSum (late n b) (n+1)=2*(n+1)+b := by
  rw [valuationSum_succ,late_prefix n b n le_rfl]
  simp [late]
  omega

theorem base_offset (n : ℕ) : intercept (fun _ => 2) n+3^n=4^n := by
  induction n with
  | zero => simp [intercept]
  | succ n ih =>
    have hp : (2:ℕ)^valuationSum (fun _ => 2) n=4^n := by
      rw [base_prefix,pow_mul];norm_num
    rw [intercept,hp,pow_succ,pow_succ]
    omega

theorem late_offset (n b : ℕ) : intercept (late n b) (n+1)=4^(n+1)-3^(n+1) := by
  have hm : ∀ j<n+1,valuationSum (late n b) j≤valuationSum (fun _ => 2) j := by
    intro j hj;rw [late_prefix n b j (by omega),base_prefix]
  have he := (offset_eq_iff_prefixes (late n b) (fun _ => 2) (n+1) hm).mpr
    (fun j hj => by rw [late_prefix n b j (by omega),base_prefix])
  have hb := base_offset (n+1)
  omega

theorem gap_recurrence (n : ℕ) :
    4^(n+1)-3^(n+1)=3*(4^n-3^n)+4^n := by
  have h : (3:ℕ)^n≤4^n := Nat.pow_le_pow_left (by decide) n
  rw [pow_succ,pow_succ]
  omega

def upper (n b : ℕ) := 3^n+4*2^b*(4^n-3^n)

theorem early_offset (n b : ℕ) : intercept (early b) (n+1)=upper n b := by
  induction n with
  | zero => simp [intercept,valuationSum,upper]
  | succ n ih =>
    have hp : (2:ℕ)^valuationSum (early b) (n+1)=4^(n+1)*2^b := by
      rw [early_prefix,pow_add,pow_mul];norm_num
    rw [intercept,ih,hp]
    unfold upper
    rw [gap_recurrence,pow_succ,pow_succ]
    ring

theorem upper_formula (n b : ℕ) :
    upper n b=3^n+2^b*(4^(n+1)-3^(n+1)-3^n) := by
  have h : (3:ℕ)^n≤4^n := Nat.pow_le_pow_left (by decide) n
  have he : 4^(n+1)-3^(n+1)-3^n=4*(4^n-3^n) := by
    rw [pow_succ,pow_succ];omega
  rw [he]
  unfold upper
  ring

theorem late_majorization (e : ℕ → ℕ) (n b : ℕ)
    (he : ∀ i<n+1,2≤e i) :
    ∀ j<n+1,valuationSum (late n b) j≤valuationSum e j := by
  intro j hj
  rw [late_prefix n b j (by omega)]
  exact valuation_lower e j (fun i hi => he i (by omega))

theorem early_majorization (e : ℕ → ℕ) (n b : ℕ)
    (he : ∀ i<n+1,2≤e i) (htotal : valuationSum e (n+1)=2*(n+1)+b) :
    ∀ j<n+1,valuationSum e j≤valuationSum (early b) j := by
  intro j hj
  cases j with
  | zero => simp [valuationSum]
  | succ j =>
    rw [early_prefix]
    have hgap := prefix_gap e (n+1) (j+1) (by omega) he
    omega

theorem sharp_bounds (e : ℕ → ℕ) (n b : ℕ)
    (he : ∀ i<n+1,2≤e i) (htotal : valuationSum e (n+1)=2*(n+1)+b) :
    4^(n+1)-3^(n+1) ≤ intercept e (n+1) ∧ intercept e (n+1)≤upper n b := by
  have hl := offset_mono (late n b) e (n+1) (late_majorization e n b he)
  have hu := offset_mono e (early b) (n+1) (early_majorization e n b he htotal)
  rw [late_offset] at hl
  rw [early_offset] at hu
  exact ⟨hl,hu⟩

theorem lower_eq_iff (e : ℕ → ℕ) (n b : ℕ)
    (he : ∀ i<n+1,2≤e i) (htotal : valuationSum e (n+1)=2*(n+1)+b) :
    intercept e (n+1)=4^(n+1)-3^(n+1) ↔ ∀ i<n+1,e i=late n b i := by
  have hf := offset_eq_iff_vector (late n b) e (n+1)
    (late_majorization e n b he) ((late_total n b).trans htotal.symm)
  rw [late_offset] at hf
  constructor
  · intro h
    exact fun i hi => ((hf.mp h.symm) i hi).symm
  · intro h
    exact (hf.mpr (fun i hi => (h i hi).symm)).symm

theorem upper_eq_iff (e : ℕ → ℕ) (n b : ℕ)
    (he : ∀ i<n+1,2≤e i) (htotal : valuationSum e (n+1)=2*(n+1)+b) :
    intercept e (n+1)=upper n b ↔ ∀ i<n+1,e i=early b i := by
  have hf := offset_eq_iff_vector e (early b) (n+1)
    (early_majorization e n b he htotal) (htotal.trans (early_prefix b n).symm)
  rw [early_offset] at hf
  exact hf

theorem upper_budget_identity (n b : ℕ) :
    upper n b+(4*2^b-1)*3^n=2^(2*(n+1)+b) := by
  have hq : 1≤4*(2:ℕ)^b := by
    have hpos : 0<4*(2:ℕ)^b := by positivity
    omega
  have hp : (3:ℕ)^n≤4^n := Nat.pow_le_pow_left (by decide) n
  calc
    upper n b+(4*2^b-1)*3^n =
        4*2^b*(4^n-3^n)+((4*2^b-1)+1)*3^n := by unfold upper;ring
    _ = 4*2^b*((4^n-3^n)+3^n) := by rw [Nat.sub_add_cancel hq];ring
    _ = 4*2^b*4^n := by rw [Nat.sub_add_cancel hp]
    _ = 2^(2*(n+1)+b) := by rw [pow_add,pow_mul,pow_succ];norm_num;ring

theorem coarse_bound_exact_loss (n b : ℕ) :
    upper n b+4*(2^b-1)*3^n+3^(n+1)=2^(2*(n+1)+b) := by
  have hq : 1≤(2:ℕ)^b := one_le_pow₀ (by decide)
  have he : 4*2^b-1=4*(2^b-1)+3 := by omega
  calc
    upper n b+4*(2^b-1)*3^n+3^(n+1) =
        upper n b+(4*(2^b-1)+3)*3^n := by rw [pow_succ];ring
    _ = upper n b+(4*2^b-1)*3^n := by rw [he]
    _ = _ := upper_budget_identity n b

theorem coarse_bound_strict_iff (n b : ℕ) :
    upper n b<2^(2*(n+1)+b)-3^(n+1) ↔ 0<b := by
  have h := coarse_bound_exact_loss n b
  cases b with
  | zero =>
    simp only [pow_zero,Nat.sub_self,mul_zero,zero_mul,add_zero] at h ⊢
    omega
  | succ b =>
    have hq : 2≤(2:ℕ)^(b+1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤b+1 by omega)
    have hsub : 0<(2:ℕ)^(b+1)-1 := by omega
    have hpos : 0<4*(2^(b+1)-1)*3^n :=
      mul_pos (mul_pos (by decide) hsub) (by positivity)
    omega

/-- This uses the existing arbitrary-word integer realizer, with its
original author's credit. OddOrbitAbove records actual positive odd
states, and each displayed power of two is exact because the next state
is odd. The added valuation-one steps make the descent complete. -/
theorem odd_path_of_affine {w : List ℕ} {x y : ℕ} (p : AffineWord w x y)
    (he : ∀ a∈w,0<a) (hy : Odd y) : HeavySharp.OddOrbitAbove 1 w x y := by
  revert he hy
  induction p with
  | nil x =>
    intro _ hx
    have hmod := Nat.odd_iff.mp hx
    exact .nil (by omega) hx
  | @cons a w x z y hs p ih =>
    intro he hy
    have ha := he a (by simp)
    have hx := HeavySharp.input_odd ha hs
    have hmod := Nat.odd_iff.mp hx
    exact .cons (by omega) hx ha hs (ih (fun b hb => he b (by simp [hb])) hy)

def word (e : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map e

theorem wrapped_realizable (e : ℕ → ℕ) (n H : ℕ) (he : ∀ i<n,0<e i) :
    ∃ x y : ℕ, H≤x ∧ HeavySharp.OddOrbitAbove 1 ([1]++word e n++[1]) x y := by
  let w := [1]++word e n++[1]
  have hw : ∀ a∈w,0<a := by
    intro a ha
    simp only [w,word,List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at ha
    rcases ha with (rfl|⟨i,hi,rfl⟩)|rfl
    · decide
    · exact he i hi
    · decide
  obtain ⟨x,y,hx,hy,p⟩ := HeavySharp.realize w H
  exact ⟨x,y,hx,odd_path_of_affine p hw hy⟩

theorem extrema_realizable (n b H : ℕ) :
    (∃ x y : ℕ, H≤x ∧ HeavySharp.OddOrbitAbove 1 ([1]++word (late n b) (n+1)++[1]) x y) ∧
    (∃ x y : ℕ, H≤x ∧ HeavySharp.OddOrbitAbove 1 ([1]++word (early b) (n+1)++[1]) x y) := by
  constructor
  · apply wrapped_realizable
    intro i _
    unfold late
    split_ifs <;> omega
  · apply wrapped_realizable
    intro i _
    unfold early
    split_ifs <;> omega

/-- The actual cofactor master comes from the imported descent proof.
Only its offset budget is strengthened here using fixed excess. -/
theorem cofactor_bounds (x e : ℕ → ℕ) (n b u u' a d : ℕ)
    (h : Descends x e (n+1)) (htotal : valuationSum e (n+1)=2*(n+1)+b)
    (hp : x 0+1=2*3^u*a) (hy : x (n+1)+1=2^(u'+1)*d) :
    ∃ c : ℕ, 0<c ∧ a*3^(u+(n+1))+c=d*2^(u'+valuationSum e (n+1)) ∧
      2^valuationSum e (n+1)+4^(n+1)≤2*c+2*3^(n+1) ∧
      c+(2^(b+1)+1)*3^n≤2^valuationSum e (n+1) := by
  obtain ⟨c,hc,_hrough,hm⟩ := cofactor_master x e (n+1) h (by omega) u u' a d hp hy
  have hs := composed x e (n+1) h
  have hl : 2^valuationSum e (n+1)*(x (n+1)+1)=
      2*(d*2^(u'+valuationSum e (n+1))) := by
    rw [hy]
    simp only [pow_add,pow_one]
    ring
  have hr : 3^(n+1)*(x 0+1)=2*(a*3^(u+(n+1))) := by
    rw [hp,pow_add]
    ring
  have htw : 2*c+3^(n+1)=2^valuationSum e (n+1)+intercept e (n+1) := by
    nlinarith
  have he : ∀ i<n+1,2≤e i := fun i hi => (h i hi).1
  obtain ⟨hmin,hmax⟩ := sharp_bounds e n b he htotal
  have hp34 : (3:ℕ)^(n+1)≤4^(n+1) := Nat.pow_le_pow_left (by decide) _
  have hbudget := upper_budget_identity n b
  rw [←htotal] at hbudget
  have hq : 1≤(2:ℕ)^b := one_le_pow₀ (by decide)
  have hcoef : (4*2^b-1)+3=2*(2^(b+1)+1) := by rw [pow_succ];omega
  have hmul := congrArg (fun t : ℕ => t*3^n) hcoef
  rw [add_mul,mul_assoc] at hmul
  refine ⟨c,hc,hm,?_,?_⟩
  · omega
  · rw [pow_succ] at htw
    nlinarith

theorem concrete_minimum :
    HeavySharp.OddOrbitAbove 1 [1,2,2,4,1] 43 11 ∧
    intercept (late 2 2) 3=37 ∧ 11*3^4+133=4*2^8 := by
  have hp : AffineWord [1,2,2,4,1] 43 11 :=
    .cons (by decide : 2^1*65=3*43+1)
      (.cons (by decide : 2^2*49=3*65+1)
      (.cons (by decide : 2^2*37=3*49+1)
      (.cons (by decide : 2^4*7=3*37+1)
      (.cons (by decide : 2^1*11=3*7+1) (.nil 11)))))
  exact ⟨odd_path_of_affine hp (by simp) (by decide),by decide,by decide⟩

theorem concrete_maximum :
    HeavySharp.OddOrbitAbove 1 [1,4,2,2,1] 1027 245 ∧
    intercept (early 2) 3=121 ∧ 257*3^4+175=82*2^8 := by
  have hp : AffineWord [1,4,2,2,1] 1027 245 :=
    .cons (by decide : 2^1*1541=3*1027+1)
      (.cons (by decide : 2^4*289=3*1541+1)
      (.cons (by decide : 2^2*217=3*289+1)
      (.cons (by decide : 2^2*163=3*217+1)
      (.cons (by decide : 2^1*245=3*163+1) (.nil 245)))))
  exact ⟨odd_path_of_affine hp (by simp) (by decide),by decide,by decide⟩

private def maxNodes : ℕ → ℕ
  | 0 => 1541
  | 1 => 289
  | 2 => 217
  | _ => 163

/-- An actual complete descent attains c=175. The imported coarse
intercept bound would only imply c<=229; the new cap saves54. -/
theorem concrete_cofactor_budget : 175+(2^3+1)*3^2≤2^8 := by
  have hd : Descends maxNodes (early 2) 3 := by
    intro k hk
    interval_cases k <;> decide
  have ht : valuationSum (early 2) 3=2*3+2 := by decide
  obtain ⟨c,_hc,hm,_hl,hu⟩ :=
    cofactor_bounds maxNodes (early 2) 2 2 1 0 257 82 hd ht (by decide) (by decide)
  have hcv : c=175 := by
    rw [ht] at hm
    norm_num at hm
    omega
  subst c
  simpa only [ht] using hu

#print axioms sharp_bounds
#print axioms intercept_sum
#print axioms lower_eq_iff
#print axioms upper_eq_iff
#print axioms coarse_bound_exact_loss
#print axioms coarse_bound_strict_iff
#print axioms extrema_realizable
#print axioms cofactor_bounds
#print axioms concrete_minimum
#print axioms concrete_maximum
#print axioms concrete_cofactor_budget

end CollatzConjecture.DescentPlacement
