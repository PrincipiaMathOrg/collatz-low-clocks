import Collatz.Community.Ledger.WalletTiltedPeaks
namespace CollatzConjecture.WalletTiltedTwo
open WalletInverseDebt (ones)
open WalletOffsetPeaks (offset offset_unique)
open WalletOffsetDouble (family Near pair mem_all)
open scoped Classical

theorem weighted (r : ℕ) (hr : 0<r) (x : ℝ) (pos : 1<x) :
    (x^2-1)*(∑ w∈family r,x^ones w)≤x^2*(∑ w∈family r,if Near r w then x^ones w else 0) :=by
  classical
  let F:=family r
  let S:=F.image offset
  let G (a : ℤ):=F.filter (fun w=>offset w=a)
  have len (w : List Bool) (h : w∈F) : w.length=r+1 :=by
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp h
    simp [(mem_all _ _).mp ht]
  have small (a : ℤ) (ha : a∈S) :
      (x^2-1)*(∑ w∈G a,x^ones w) ≤ x^2*(∑ w∈G a,if Near r w then x^ones w else 0) :=by
    obtain ⟨w,hf,addr⟩:=Finset.mem_image.mp ha
    have ne : (G a).Nonempty:=⟨w,Finset.mem_filter.mpr ⟨hf,addr⟩⟩
    obtain ⟨m,hm,top⟩:=Finset.exists_max_image (G a) ones ne
    obtain ⟨mf,ma⟩:=Finset.mem_filter.mp hm
    have mt : Near r m:=⟨mf,fun v vf eq=>Nat.le_succ_of_le
      (top v (Finset.mem_filter.mpr ⟨vf,eq.trans ma⟩))⟩
    obtain ⟨u,v,hu,hv,ua,va,uv⟩:=pair hr hf
    have ug : u∈G a:=Finset.mem_filter.mpr ⟨hu.1,ua.trans addr⟩
    have vg : v∈G a:=Finset.mem_filter.mpr ⟨hv.1,va.trans addr⟩
    have gu:=hu.2 m mf (ma.trans (ua.trans addr).symm)
    have gv:=hv.2 m mf (ma.trans (va.trans addr).symm)
    have split : ones u≠ones v:=fun eq=>uv (offset_unique
      ((len u hu.1).trans (len v hv.1).symm) eq (ua.trans va.symm))
    obtain ⟨k,kg,kn,step⟩ : ∃ k,k∈G a ∧ Near r k ∧ ones k+1=ones m:=by
      have uu:=top u ug
      have vv:=top v vg
      by_cases eq : ones u=ones m
      · exact ⟨v,vg,hv,by omega⟩
      · exact ⟨u,ug,hu,by omega⟩
    have mk : m≠k:=by intro h;subst k;omega
    have gain : x^ones m+x^ones k≤∑ w∈G a,if Near r w then x^ones w else 0 :=by
      have sub : ({m,k} : Finset (List Bool)) ⊆G a:=by
        intro i hi
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl
        · exact hm
        · exact kg
      have b:=Finset.sum_le_sum_of_subset_of_nonneg sub (f:=fun w=>if Near r w then x^ones w else 0)
        (fun i _ _=>by split <;> positivity)
      simpa [mk,mt,kn] using b
    have bound:=WalletTiltedPeaks.maximum_mass (F:=G a) (m:=m)
      (fun v hv=>len v (Finset.mem_filter.mp hv).1)
      (fun v hv=>(Finset.mem_filter.mp hv).2.trans ma.symm) top x pos
    calc
      _ = (x+1)*((x-1)*(∑ w∈G a,x^ones w)) :=by ring
      _ ≤ (x+1)*(x*x^ones m) :=mul_le_mul_of_nonneg_left bound (by linarith)
      _ = x^2*(x^ones m+x^ones k) :=by rw [←step,pow_succ];ring
      _ ≤ _ :=mul_le_mul_of_nonneg_left gain (sq_nonneg _)
  have partition (f : List Bool→ℝ) :
      (∑ a∈S,∑ w∈G a,f w)=∑ w∈F,f w :=
    Finset.sum_fiberwise_of_maps_to (fun _=>Finset.mem_image_of_mem offset) f
  have total:=Finset.sum_le_sum small
  simpa only [←Finset.mul_sum,partition] using total

#print axioms weighted
end CollatzConjecture.WalletTiltedTwo
