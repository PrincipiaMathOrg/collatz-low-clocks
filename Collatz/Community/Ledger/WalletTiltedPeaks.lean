import Collatz.Community.Ledger.WalletOffsetDouble
namespace CollatzConjecture.WalletTiltedPeaks
open WalletInverseDebt (ones)
open WalletOffsetPeaks (offset offset_unique)
open WalletOffsetDouble (family all mem_all)

theorem geometric (x : ℝ) (n : ℕ) :
    (x-1)*∑ i∈Finset.range n,x^i = x^n-1 :=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,mul_add,ih,pow_succ];ring

theorem maximum_mass {F : Finset (List Bool)} {m : List Bool} {r : ℕ}
    (lengths : ∀ w∈F,w.length=r)
    (equal : ∀ w∈F,offset w=offset m) (top : ∀ w∈F,ones w≤ones m)
    (x : ℝ) (pos : 1<x) :
    (x-1)*(∑ w∈F,x^ones w) ≤ x*x^ones m :=by
  classical
  have inj : Set.InjOn ones (F : Set (List Bool)) :=by
    intro w hw v hv eq
    exact offset_unique ((lengths w hw).trans (lengths v hv).symm) eq
      ((equal w hw).trans (equal v hv).symm)
  have weights : (∑ w∈F,x^ones w)=∑ i∈F.image ones,x^i :=by
    rw [Finset.sum_image]
    exact inj
  have sub : F.image ones ⊆ Finset.range (ones m+1) :=by
    intro i hi
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (top w hw))
  have h := Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _=>pow_nonneg (by linarith : 0≤x) i)
  have cor:=mul_le_mul_of_nonneg_left h (by linarith : 0≤x-1)
  rw [←weights,geometric,pow_succ] at cor
  linarith

def peak (F : Finset (List Bool)) (w : List Bool) : Prop :=
  ∀ v∈F,offset v=offset w → ones v≤ones w

open scoped Classical in
theorem weighted {F : Finset (List Bool)} {r : ℕ} (len : ∀ w∈F,w.length=r)
    (x : ℝ) (pos : 1<x) :
    (x-1)*(∑ w∈F,x^ones w)≤x*(∑ w∈F,if peak F w then x^ones w else 0) :=by
  classical
  let S:=F.image offset
  let G (a : ℤ):=F.filter (fun w=>offset w=a)
  have small (a : ℤ) (ha : a∈S) :
      (x-1)*(∑ w∈G a,x^ones w) ≤ x*(∑ w∈G a,if peak F w then x^ones w else 0) :=by
    obtain ⟨b,bf,ba⟩:=Finset.mem_image.mp ha
    have ne : (G a).Nonempty:=⟨b,Finset.mem_filter.mpr ⟨bf,ba⟩⟩
    obtain ⟨m,hm,top⟩:=Finset.exists_max_image (G a) ones ne
    have addr : offset m=a:=(Finset.mem_filter.mp hm).2
    have pay : peak F m:=by
      intro v vf eq
      exact top v (Finset.mem_filter.mpr ⟨vf,eq.trans addr⟩)
    have bound:=maximum_mass (F:=G a) (m:=m)
      (fun w hw=>len w (Finset.mem_filter.mp hw).1)
      (fun w hw=>(Finset.mem_filter.mp hw).2.trans addr.symm) top x pos
    have one : (if peak F m then x^ones m else 0) ≤
        ∑ w∈G a,if peak F w then x^ones w else 0 :=by
      apply Finset.single_le_sum _ hm
      intro w _
      split <;> positivity
    rw [if_pos pay] at one
    exact bound.trans (mul_le_mul_of_nonneg_left one (by linarith))
  have partition (f : List Bool→ℝ) :
      (∑ a∈S,∑ w∈G a,f w)=∑ w∈F,f w :=
    Finset.sum_fiberwise_of_maps_to (fun _=>Finset.mem_image_of_mem offset) f
  have total:=Finset.sum_le_sum small
  simpa only [←Finset.mul_sum,partition] using total

#print axioms maximum_mass
#print axioms weighted
end CollatzConjecture.WalletTiltedPeaks
