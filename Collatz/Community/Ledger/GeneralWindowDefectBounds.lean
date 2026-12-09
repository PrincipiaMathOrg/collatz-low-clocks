import Collatz.Community.Ledger.SingleWindowCycles
import Collatz.Community.Ledger.IntegralShiftSeparation
import Mathlib
import Collatz.Community.Ledger.IntegralCycleObstructions
import Collatz.Community.Ledger.EffectivePeriodCounts

/-!
# General upper-window complexity of integral Collatz cycle words

For an arbitrary positive integral word of length k and total exponent s,
set q=floor(hs/k)+1, delta=kq-hs, and let m count the h-windows whose
sum is different from q. The finite and eventual restrictions are derived
from the actual word with no width, height, matching, alphabet, coprimality
or analytic estimate supplied as a hypothesis.

The finite bound retains the proved dyadic logarithmic-form loss.
The asymptotic result gives (19/12-epsilon)k <= m(m+delta), uniformly in
the word and window. A reduced Farey window has more than every fixed
polylogarithmically many defects at sufficiently large primitive periods.

The width argument adapts Theorem 5A in the rStation paper by Lyapunov
Weaver, Cassian Mahler, and Fourier Wren, Sparse block-sum and ordered-state
complexity in positive Collatz cycles, version 4.
https://rstation.ai/problems/collatz/papers/22
Its antecedents and novelty discussion are retained there. No literature
priority is claimed here. The present arithmetic consumer uses a
defect-free window run, actual common prefixes and ternary endpoint
separation instead of the manuscript's sparse signed numerator.

The existing project modules supply the affine cycle model, separation,
phase integrality, common denominator and pooled defect estimates.
The logarithmic-form input is the proved port of Eric Merle's CC BY4.0
two-logarithm formalization, imported through IntegralCycleObstructions.
All imported source credits and hypotheses are preserved.
-/

namespace CollatzConjecture.WindowCyclicPrefix
open Finset BinaryAlphabet

/-- A prefix of a rotated word is the corresponding cyclic interval in the
periodically extended cumulative exponent clock. -/
theorem rotate_prefix_sum (w : List ℕ) (i j : ℕ) (hi : i<w.length) (hj : j≤w.length) :
    ((w.rotate i).take j).sum+(w.take i).sum =
      (w.take ((i+j)%w.length)).sum+((i+j)/w.length)*w.sum := by
  have hk : 0<w.length := by omega
  rw [List.rotate_eq_drop_append_take hi.le]
  by_cases hshort : i+j<w.length
  · rw [Nat.mod_eq_of_lt hshort,Nat.div_eq_of_lt hshort]
    simp only [Nat.zero_mul,Nat.add_zero]
    rw [List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
    have he := congrArg List.sum (List.take_add (l:=w) (i:=i) (j:=j))
    simp only [List.sum_append] at he
    omega
  · have hdiv : (i+j)/w.length=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod : (i+j)%w.length=i+j-w.length := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [hdiv,hmod,List.take_append]
    have ht : (w.drop i).length≤j := by simp only [List.length_drop]; omega
    rw [List.take_of_length_le ht]
    simp only [List.length_drop,List.take_take]
    have hji : j - (w.length - i) ≤ i := by omega
    rw [min_eq_left hji]
    have he := List.sum_take_add_sum_drop w i
    have heq : j-(w.length-i)=i+j-w.length := by omega
    rw [heq]
    simp only [List.sum_append,Nat.one_mul]
    omega

private theorem exponent_at (w : List ℕ) (i : Fin w.length) : phaseExponent w i=w[i.val] := by
  simp only [phaseExponent,List.headD_eq_head?_getD,List.head?_rotate i.isLt,
    List.getElem?_eq_getElem i.isLt,Option.getD_some]

private theorem rotated_get (w : List ℕ) (i : Fin w.length) (j : ℕ) (hj : j<w.length) :
    (w.rotate i.val)[j]'(by simpa using hj) =
      phaseExponent w (SingleWindowCycles.shift w j i) := by
  rw [exponent_at]
  let : NeZero w.length := ⟨by have := i.isLt; omega⟩
  rw [SingleWindowCycles.shift_eq_add]
  simp only [List.getElem_rotate,Fin.val_add,Fin.val_natCast]
  congr 1
  rw [Nat.mod_eq_of_lt hj]
  simp [Nat.add_comm]

/-- The actual phase-family window is the sum of the rotated exponent prefix. -/
theorem window_eq_take (w : List ℕ) (i : Fin w.length) (j : ℕ) (hj : j≤w.length) :
    SingleWindowCycles.window w j i=((w.rotate i.val).take j).sum := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j<(w.rotate i.val).length := by simp only [List.length_rotate]; omega
    rw [SingleWindowCycles.window_succ,ih (by omega),List.take_succ_eq_append_getElem hj']
    simp only [List.sum_append,List.sum_singleton]
    rw [rotated_get w i j (by omega)]

/-- The two existing actual-window representations agree. -/
theorem periodic_window_sum (w : List ℕ) (i : Fin w.length) (h : ℕ) (hh : h≤w.length) :
    (w.take ((i.val+h)%w.length)).sum+((i.val+h)/w.length)*w.sum =
      (w.take i.val).sum+SingleWindowCycles.window w h i := by
  rw [window_eq_take w i h hh]
  exact (rotate_prefix_sum w i.val h i.isLt hh).symm.trans (by omega)

end CollatzConjecture.WindowCyclicPrefix

/-!
# Upper-window defect control of cyclic discrepancy width

For a positive word with exponent sum below twice its length, every upper
window with determinant δ bounds the full floor-discrepancy span by m+δ−1,
where m is the number of windows whose sums differ from the upper target.
No coprimality or alphabet bound is required.

This formalizes a weaker-constant version of the canonical-root width argument
credited to Cassian Mahler in Lyapunov Weaver, Cassian Mahler and Fourier Wren,
*Sparse block-sum and ordered-state complexity in positive Collatz cycles*,
rStation paper 22, Theorem 5A.
https://rstation.ai/problems/collatz/papers/22

The proof here works at every cut. Within each discrepancy fiber, the least
modular residue must occur at a defect or a carry, giving a finite descent
cover. Chronological upward steps are at most one, so all intermediate integer
levels occur. Summing the modular residue update gives exactly δ carries.
-/

namespace CollatzConjecture.WindowDefectWidth
open Finset
open Fin.CommRing

/-- A decreasing natural rank forces every value to occur on the marked set. -/
theorem image_cover {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (next : α → α) (rank : α → ℕ) (value : α → β) (E : Finset α)
    (h : ∀ i, i ∉ E → value (next i)=value i ∧ rank (next i)<rank i) :
    univ.image value ⊆ E.image value := by
  have claim (n : ℕ) : ∀ i, rank i=n → value i ∈ E.image value := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      by_cases he : i ∈ E
      · exact mem_image.mpr ⟨i,he,rfl⟩
      · obtain ⟨hv,hr⟩ := h i he
        rw [←hv]
        exact ih _ (by omega) _ rfl
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact claim _ i rfl

/-- Integer paths with upward steps at most one visit each intermediate level. -/
theorem discrete_intermediate (f : ℕ→ℤ) (N : ℕ) (v : ℤ)
    (h0 : f 0 ≤ v) (hN : v ≤ f N) (hs : ∀ n<N, f (n+1) ≤ f n+1) :
    ∃ n ≤ N, f n=v := by
  have hh : ∃ n, n ≤ N ∧ v ≤ f n := ⟨N,le_rfl,hN⟩
  let n := Nat.find hh
  have hn : n ≤ N ∧ v ≤ f n := Nat.find_spec hh
  refine ⟨n,hn.1,?_⟩
  by_cases hz : n=0
  · have he : f n=f 0 := congrArg f hz
    rw [he]; exact le_antisymm h0 (he ▸ hn.2)
  obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hbefore : f p<v := by
    have hnot := Nat.find_min hh (by omega : p<n)
    exact lt_of_not_ge (fun h => hnot ⟨by omega,h⟩)
  have ht := hs p (by omega)
  rw [hp] at hn ⊢
  change f (p+1)=v
  change _ ∧ v ≤ f (p+1) at hn
  omega

/-- Centered integer discrepancy at a cyclic phase. -/
def height (w : List ℕ) (i : Fin w.length) : ℤ :=
  ((i.val*w.sum/w.length:ℕ):ℤ) - ((w.take i.val).sum:ℤ)

def phase (w : List ℕ) (h : ℕ) (i : Fin w.length) : Fin w.length :=
  ⟨(i.val+h)%w.length,Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- Positions where the actual cyclic block sum differs from its target. -/
def defects (w : List ℕ) (h q : ℕ) : Finset (Fin w.length) :=
  univ.filter (fun i => SingleWindowCycles.window w h i ≠ q)

def carry (w : List ℕ) (δ : ℕ) : Finset (Fin w.length) :=
  univ.filter (fun i => (i.val*w.sum)%w.length<δ)

private theorem residue_step {k s h q δ i : ℕ} (hk : 0<k)
    (hδ : h*s+δ=k*q) (hδpos : 0<δ) (hr : δ ≤ i*s%k) :
    ((i+h)%k*s)%k < (i*s)%k ∧ 
    (((i+h)%k*s/k:ℕ):ℤ) + (((i+h)/k*s:ℕ):ℤ) = ((i*s/k+q:ℕ):ℤ) := by
  have hi := Nat.mod_add_div (i*s) k
  have hj := Nat.mod_add_div (((i+h)%k)*s) k
  have hx := Nat.mod_add_div (i+h) k
  have hr₁ := Nat.mod_lt (i*s) hk
  have hr₂ := Nat.mod_lt (((i+h)%k)*s) hk
  have he : (((i+h)%k)*s)+k*((i+h)/k*s) = i*s+h*s := by nlinarith only [hx]
  have hsum : (((i+h)%k*s)%k)+k*(((i+h)%k*s)/k+(i+h)/k*s)+δ =
      i*s%k+k*(i*s/k+q) := by nlinarith only [hi,hj,he,hδ]
  have hdiff : ((i+h)%k*s)/k+(i+h)/k*s=i*s/k+q := by
    apply le_antisymm
    · by_contra! hn
      have hm := Nat.mul_le_mul_left k (show i*s/k+q+1 ≤ ((i+h)%k*s)/k+(i+h)/k*s by omega)
      nlinarith only [hsum,hm,hr₁,hk,hδpos,Nat.zero_le ((i+h)%k*s%k)]
    · by_contra! hn
      have hm := Nat.mul_le_mul_left k (show ((i+h)%k*s)/k+(i+h)/k*s+1 ≤ i*s/k+q by omega)
      nlinarith only [hsum,hm,hr₂,hr]
  have hres : ((i+h)%k*s)%k+δ=i*s%k := by nlinarith only [hsum,hdiff]
  constructor
  · omega
  · exact_mod_cast hdiff

private theorem next_step (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hs : w.sum<2*w.length) (i : Fin w.length) :
    height w (phase w 1 i) ≤ height w i+1 := by
  have hk : 0<w.length := by have := i.isLt; omega
  have hq : (i.val*w.sum/w.length+3)*w.length > (i.val+1)*w.sum := by
    have hmod := Nat.mod_add_div (i.val*w.sum) w.length
    have hrem := Nat.mod_lt (i.val*w.sum) hk
    nlinarith
  have hfloor : (i.val+1)*w.sum/w.length ≤ i.val*w.sum/w.length+2 := by
    have hh := Nat.div_mul_le_self ((i.val+1)*w.sum) w.length
    by_contra! hn
    have hh2 := Nat.mul_le_mul_right w.length (show i.val*w.sum/w.length+3 ≤ (i.val+1)*w.sum/w.length by omega)
    nlinarith only [hh,hh2,hq]
  have hprefix := congrArg List.sum (List.take_succ_eq_append_getElem i.isLt)
  simp only [List.sum_append,List.sum_singleton] at hprefix
  have hp := ha _ (List.getElem_mem i.isLt)
  by_cases hi : i.val+1<w.length
  · have he : (phase w 1 i).val=i.val+1 := Nat.mod_eq_of_lt hi
    dsimp [height]
    rw [he]
    have hfi : (((i.val+1)*w.sum/w.length:ℕ):ℤ) ≤ ((i.val*w.sum/w.length:ℕ):ℤ)+2 := by exact_mod_cast hfloor
    have hpi : ((w.take (i.val+1)).sum:ℤ) = ((w.take i.val).sum:ℤ)+(w[i.val]:ℤ) := by exact_mod_cast hprefix
    have hpos : (1:ℤ) ≤ w[i.val] := by exact_mod_cast hp
    simp only [Int.natCast_div,Int.natCast_mul,Nat.cast_add,Nat.cast_one] at hfi
    simp only [Nat.cast_add,Nat.cast_one]
    linarith only [hfi,hpi,hpos]
  · have he : i.val+1=w.length := by omega
    have hpv : (phase w 1 i).val=0 := by simp [phase,he]
    have hfull : (w.take (i.val+1)).sum=w.sum := by rw [he,List.take_length]
    have hf : (i.val+1)*w.sum/w.length=w.sum := by rw [he,Nat.mul_div_cancel_left _ hk]
    simp only [height,hpv,List.take_zero,List.sum_nil,Nat.zero_mul,Nat.zero_div,Nat.cast_zero,sub_self]
    omega

/-- A cyclic integer function with upward increments at most one has a connected range. -/
theorem span_le_image (w : List ℕ) (z : Fin w.length→ℤ)
    (hs : ∀ i, z (phase w 1 i) ≤ z i+1) (i j : Fin w.length) :
    z i-z j+1 ≤ ((univ.image z).card:ℤ) := by
  classical
  by_cases hz : z i<z j
  · have hn := Nat.cast_nonneg (α:=ℤ) ((univ.image z).card)
    omega
  have hk : 0<w.length := by have := i.isLt; omega
  let n := (i.val+w.length-j.val)%w.length
  let f : ℕ→ℤ := fun t => z (phase w t j)
  have h0 : f 0=z j := by simp [f,phase,Nat.mod_eq_of_lt j.isLt]
  have hn : f n=z i := by
    have he : (j.val+n)%w.length=i.val := by
      dsimp [n]
      rw [Nat.add_mod_mod,show j.val+(i.val+w.length-j.val)=i.val+w.length by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
    have heq : phase w n j=i := Fin.ext he
    simp [f,heq]
  have hstep (t : ℕ) : f (t+1) ≤ f t+1 := by
    have he : phase w (t+1) j=phase w 1 (phase w t j) := by
      apply Fin.ext
      dsimp [phase]
      rw [Nat.mod_add_mod]
      congr 1
    simpa only [f,he] using hs (phase w t j)
  have hsubset : Icc (z j) (z i) ⊆ univ.image z := by
    intro v hv
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hv
    obtain ⟨t,_,he⟩ := discrete_intermediate f n v (by rwa [h0]) (by rwa [hn])
      (fun t ht => hstep t)
    exact mem_image.mpr ⟨phase w t j,mem_univ _,he⟩
  have hc := card_le_card hsubset
  rw [Int.card_Icc] at hc
  have hnonneg : 0 ≤ z i+1-z j := by omega
  have hcast := Int.toNat_of_nonneg hnonneg
  omega


private theorem residue_update {k s h q δ i : ℕ} (hk : 0<k)
    (hδ : h*s+δ=k*q) (hδpos : 0<δ) (hδle : δ ≤ k) :
    ((i+h)%k*s)%k+δ=i*s%k+if i*s%k<δ then k else 0 := by
  by_cases hr : i*s%k<δ
  · rw [ite_eq_left hr]
    have hi := Nat.mod_add_div (i*s) k
    have hj := Nat.mod_add_div (((i+h)%k)*s) k
    have hx := Nat.mod_add_div (i+h) k
    have hr₁ := Nat.mod_lt (i*s) hk
    have hr₂ := Nat.mod_lt (((i+h)%k)*s) hk
    have he : (((i+h)%k)*s)+k*((i+h)/k*s) = i*s+h*s := by nlinarith only [hx]
    have hsum : (((i+h)%k*s)%k)+k*(((i+h)%k*s)/k+(i+h)/k*s)+δ =
        i*s%k+k*(i*s/k+q) := by nlinarith only [hi,hj,he,hδ]
    have hdiff : ((i+h)%k*s)/k+(i+h)/k*s+1=i*s/k+q := by
      apply le_antisymm
      · by_contra! hn
        have hm := Nat.mul_le_mul_left k (show i*s/k+q ≤ ((i+h)%k*s)/k+(i+h)/k*s by omega)
        nlinarith only [hsum,hm,hr,Nat.zero_le ((i+h)%k*s%k)]
      · by_contra! hn
        have hm := Nat.mul_le_mul_left k (show ((i+h)%k*s)/k+(i+h)/k*s+2 ≤ i*s/k+q by omega)
        nlinarith only [hsum,hm,hr₂,hδle,Nat.zero_le (i*s%k)]
    nlinarith only [hsum,hdiff]
  · rw [ite_eq_right hr,Nat.add_zero]
    have hstep := residue_step hk hδ hδpos (by omega : δ ≤ i*s%k)
    have hi := Nat.mod_add_div (i*s) k
    have hj := Nat.mod_add_div (((i+h)%k)*s) k
    have hx := Nat.mod_add_div (i+h) k
    have he : (((i+h)%k)*s)+k*((i+h)/k*s) = i*s+h*s := by nlinarith only [hx]
    have hdiff : ((i+h)%k*s)/k+(i+h)/k*s=i*s/k+q := by exact_mod_cast hstep.2
    nlinarith only [hi,hj,he,hδ,hdiff]

private theorem phase_bijective (w : List ℕ) (h : ℕ) : Function.Bijective (phase w h) := by
  by_cases hk : w.length=0
  · constructor
    · intro i; have := i.isLt; omega
    · intro i; have := i.isLt; omega
  let : NeZero w.length := ⟨hk⟩
  have he (i : Fin w.length) : phase w h i=i+(h:Fin w.length) := by
    apply Fin.ext
    simp [phase,Fin.val_add,Nat.add_mod]
  constructor
  · intro i j hij
    rw [he,he] at hij
    exact add_right_cancel hij
  · intro j
    refine ⟨j-(h:Fin w.length),?_⟩
    rw [he,sub_add_cancel]

/-- The modular carry set has exactly the upper-window determinant many elements. -/
theorem carry_card (w : List ℕ) (h q δ : ℕ) (hk : 0<w.length)
    (hδ : h*w.sum+δ=w.length*q) (hδpos : 0<δ) (hδle : δ ≤ w.length) :
    (carry w δ).card=δ := by
  classical
  let r (i : Fin w.length) := i.val*w.sum%w.length
  have hi (i : Fin w.length) : r (phase w h i)+δ=r i+if r i<δ then w.length else 0 :=
    residue_update hk hδ hδpos hδle
  have hsum := sum_congr rfl (fun i (_ : i ∈ univ) => hi i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hperm : ∑ i,r (phase w h i)=∑ i,r i :=
    Equiv.sum_comp (Equiv.ofBijective (phase w h) (phase_bijective w h)) r
  have hif : ∑ i:Fin w.length, (if r i<δ then w.length else 0) = (carry w δ).card*w.length := by
    simp [carry,r,Finset.sum_ite]
  rw [hperm,hif] at hsum
  nlinarith


/-- Every discrepancy value appears at a window defect or a modular carry. -/
theorem image_card_bound (w : List ℕ) (h q δ : ℕ) (hk : 0<w.length)
    (hh : h ≤ w.length) (hδ : h*w.sum+δ=w.length*q)
    (hδpos : 0<δ) (hδle : δ ≤ w.length) :
    (univ.image (height w)).card ≤ (defects w h q).card+δ := by
  classical
  let E:=defects w h q ∪ carry w δ
  have hcov : univ.image (height w) ⊆ E.image (height w) := by
    apply image_cover (phase w h) (fun i => i.val*w.sum%w.length) (height w) E
    intro i hi
    have hiI : i ∉ defects w h q := fun hmem => hi (mem_union_left _ hmem)
    have hiJ : i ∉ carry w δ := fun hmem => hi (mem_union_right _ hmem)
    have hwindow : SingleWindowCycles.window w h i=q := by
      by_contra! hn
      exact hiI (mem_filter.mpr ⟨mem_univ _,hn⟩)
    have hres : δ ≤ i.val*w.sum%w.length := by
      by_contra! hn
      exact hiJ (mem_filter.mpr ⟨mem_univ _,hn⟩)
    have hs := residue_step hk hδ hδpos hres
    refine ⟨?_,hs.1⟩
    have hc := WindowCyclicPrefix.periodic_window_sum w i h hh
    rw [hwindow] at hc
    have hc' : ((w.take ((i.val+h)%w.length)).sum:ℤ)+
        (((i.val+h)/w.length*w.sum:ℕ):ℤ)=((w.take i.val).sum:ℤ)+(q:ℤ) := by exact_mod_cast hc
    have hs' := hs.2
    push_cast at hc' hs'
    simp only [height,phase]
    push_cast
    linarith only [hc',hs']
  calc
    _ ≤ (E.image (height w)).card := card_le_card hcov
    _ ≤ E.card := card_image_le
    _ ≤ (defects w h q).card+(carry w δ).card := card_union_le _ _
    _ = _ := by rw [carry_card w h q δ hk hδ hδpos hδle]

/-- Every upper window controls the full discrepancy span, with arbitrary gcd. -/
theorem span_bound (w : List ℕ) (h q δ : ℕ) (ha : ∀ a ∈ w,0<a)
    (hshi : w.sum<2*w.length) (hk : 0<w.length) (hh : h ≤ w.length)
    (hδ : h*w.sum+δ=w.length*q) (hδpos : 0<δ) (hδle : δ ≤ w.length)
    (i j : Fin w.length) :
    height w i-height w j+1 ≤ ((defects w h q).card+δ:ℕ) := by
  have hs := span_le_image w (height w) (next_step w ha hshi) i j
  have hc := image_card_bound w h q δ hk hh hδ hδpos hδle
  exact hs.trans (by exact_mod_cast hc)


end CollatzConjecture.WindowDefectWidth

namespace CollatzConjecture.WindowPhaseHeight
open Finset BinaryAlphabet

private theorem numerator_sum (w : List ℕ) :
    wordNumerator w = ∑ j ∈ range w.length, 3^(w.length-1-j)*2^(w.take j).sum := by
  induction w with
  | nil => simp [wordNumerator]
  | cons a w ih =>
    rw [wordNumerator,ih,List.length_cons,sum_range_succ']
    simp only [List.take_zero,List.sum_nil,pow_zero,mul_one,Nat.sub_zero,Nat.add_sub_cancel]
    rw [Nat.add_comm (3^w.length)]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simp only [List.take_succ_cons,List.sum_cons,pow_add]
    have hex : w.length-(j+1)=w.length-1-j := by omega
    rw [hex]
    ring

/-- A bound on all scaled prefix deviations gives an integral numerator bound.
No alphabet or primitivity premise enters the estimate. -/
theorem numerator_bound (w : List ℕ) (W : ℕ) (hw : 0<w.length)
    (hd : 0<cycleDenominator w)
    (hprefix : ∀ j<w.length, w.length*(w.take j).sum ≤ j*w.sum+w.length*(W+1)) :
    wordNumerator w ≤ w.length*2^(w.sum+W+1) := by
  have hden : (3:ℕ)^w.length ≤ 2^w.sum := by
    have hh : (3:ℤ)^w.length < 2^w.sum := sub_pos.mp hd
    exact_mod_cast hh.le
  rw [numerator_sum]
  calc
    _ ≤ ∑ _j ∈ range w.length, 2^(w.sum+W+1) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      apply (Nat.pow_le_pow_iff_left hw.ne').mp
      calc
        (3^(w.length-1-j)*2^(w.take j).sum)^w.length =
            (3^w.length)^(w.length-1-j)*2^(w.length*(w.take j).sum) := by
              rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]; ring_nf
        _ ≤ (2^w.sum)^(w.length-1-j)*2^(w.length*(w.take j).sum) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hden _)
        _ = 2^(w.sum*(w.length-1-j)+w.length*(w.take j).sum) := by rw [←pow_mul,←pow_add]
        _ ≤ 2^(w.length*(w.sum+W+1)) := by
          apply Nat.pow_le_pow_right (by decide)
          have hp := hprefix j hj'
          have hsub : w.length-1-j+j+1=w.length := by omega
          calc
            _ ≤ w.sum*(w.length-1-j)+(j*w.sum+w.length*(W+1)) := Nat.add_le_add_left hp _
            _ = w.sum*(w.length-1-j+j)+w.length*(W+1) := by ring
            _ ≤ w.sum*w.length+w.length*(W+1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
            _ = _ := by ring
        _ = (2^(w.sum+W+1))^w.length := by rw [←pow_mul]; ring_nf
    _ = _ := by simp

/-- The checked two-logarithm estimate turns a prefix-width bound into an actual
phase-height bound, with no external logarithmic estimate supplied. -/
theorem integral_value_bound (w : List ℕ) (W : ℕ) (hw : 0<w.length)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hprefix : ∀ j<w.length, w.length*(w.take j).sum ≤ j*w.sum+w.length*(W+1)) :
    cycleValue w ≤ w.length*2^(W+MerleArc.loss w.length+2) := by
  have hn := numerator_bound w W hw hd hprefix
  have hD := MerleArc.denominator_bound w hw hd
  have hval : cycleValue w * cycleDenominatorNat w = wordNumerator w := by
    exact Nat.div_mul_cancel ((cycleRoot_den_eq_one_iff_dvd _ hd).mp hi)
  have hDpos : 0<cycleDenominatorNat w := by
    exact_mod_cast (show (0:ℤ)<(cycleDenominatorNat w:ℤ) by rw [cycleDenominatorNat_cast w hd]; exact hd)
  have hpow : 2^(MerleArc.loss w.length)+1 ≤ (2:ℕ)^(MerleArc.loss w.length+1) := by
    rw [pow_succ]; have hh := Nat.one_le_two_pow (n:=MerleArc.loss w.length); omega
  have hh : cycleValue w * cycleDenominatorNat w ≤
      (w.length*2^(W+MerleArc.loss w.length+2))*cycleDenominatorNat w := by
    rw [hval]
    calc
      _ ≤ w.length*2^(w.sum+W+1) := hn
      _ = w.length*2^(W+1)*2^w.sum := by rw [pow_add]; ring
      _ ≤ w.length*2^(W+1)*((2^(MerleArc.loss w.length)+1)*cycleDenominatorNat w) :=
        Nat.mul_le_mul_left _ hD
      _ ≤ w.length*2^(W+1)*(2^(MerleArc.loss w.length+1)*cycleDenominatorNat w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
      _ = _ := by
        rw [show W+MerleArc.loss w.length+2=(W+1)+(MerleArc.loss w.length+1) by omega,pow_add]
        ring
  exact Nat.le_of_mul_le_mul_right hh hDpos

/-- A global discrepancy span bounds the exponent cost of every rotated prefix. -/
theorem rotated_prefix_bound (w : List ℕ) (W : ℕ)
    (hspan : ∀ i j : Fin w.length,
      WindowDefectWidth.height w i-WindowDefectWidth.height w j≤W)
    (i : Fin w.length) (j : ℕ) (hj : j≤w.length) :
    w.length*((w.rotate i.val).take j).sum ≤ j*w.sum+w.length*(W+1) := by
  let r : Fin w.length := ⟨(i.val+j)%w.length,Nat.mod_lt _ (by have := i.isLt; omega)⟩
  have hh := hspan i r
  unfold WindowDefectWidth.height at hh
  have hs := WindowCyclicPrefix.rotate_prefix_sum w i.val j i.isLt hj
  have hsZ : (((w.rotate i.val).take j).sum:ℤ)+(w.take i.val).sum =
      (w.take r.val).sum+(((i.val+j)/w.length:ℕ):ℤ)*w.sum := by
    exact_mod_cast hs
  have hiq := Nat.lt_mul_div_succ (i.val*w.sum) (show 0<w.length by have := i.isLt; omega)
  have hiZ : ((i.val:ℤ)*w.sum) <
      ((w.length:ℤ)*(((i.val*w.sum/w.length:ℕ):ℤ)+1)) := by exact_mod_cast hiq
  have hrq := Nat.div_mul_le_self (r.val*w.sum) w.length
  have hrZ : (((r.val*w.sum/w.length:ℕ):ℤ))*(w.length:ℤ) ≤ (r.val:ℤ)*w.sum := by exact_mod_cast hrq
  have hid : (r.val:ℤ)+(w.length:ℤ)*((i.val+j)/w.length:ℕ) = (i.val:ℤ)+j := by
    exact_mod_cast Nat.mod_add_div (i.val+j) w.length
  have hids := congrArg (fun v:ℤ => v*(w.sum:ℤ)) hid
  have hhs := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℤ) w.length)
  have hss := congrArg (fun v:ℤ => (w.length:ℤ)*v) hsZ
  have goalZ : (w.length:ℤ)*((w.rotate i.val).take j).sum ≤
      (j:ℤ)*w.sum+(w.length:ℤ)*(W+1) := by
    nlinarith only [hhs,hss,hiZ,hrZ,hids]
  exact_mod_cast goalZ

/-- Every actual phase has an explicit height bound in terms of the word's
canonical prefix span and the proved two-logarithm loss. -/
theorem all_phase_heights (w : List ℕ) (W : ℕ)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hspan : ∀ i j : Fin w.length,
      WindowDefectWidth.height w i-WindowDefectWidth.height w j≤W) :
    ∀ i : Fin w.length, phaseHeight w i ≤ w.length*2^(W+MerleArc.loss w.length+2) := by
  intro i
  have hdt : 0<cycleDenominator (w.rotate i.val) := by rwa [cycleDenominator_list_rotate]
  have hit : (cycleRoot (w.rotate i.val)).den=1 := (cycleRoot_den_list_rotate w i.val hd).trans hi
  have hv := integral_value_bound (w.rotate i.val) W
    (by simp only [List.length_rotate]; have := i.isLt; omega) hdt hit
    (fun j hj => by
      simpa only [List.length_rotate,(List.rotate_perm w i.val).sum_eq] using
        rotated_prefix_bound w W hspan i j (by simpa only [List.length_rotate] using hj.le))
  rw [PrimitiveCycleReduction.phaseHeight_eq_cycleValue_rotate w hd hi i]
  simpa only [List.length_rotate] using hv


end CollatzConjecture.WindowPhaseHeight

namespace CollatzConjecture.WindowGapCover

open Finset Fin.CommRing

/-- A circular set with too few marked sites leaves a prescribed empty run.
The estimate counts all possible offsets from the marked sites. -/
theorem empty_run_of_card {k L : ℕ} [NeZero k] (E : Finset (Fin k))
    (hsmall : E.card*(L+1)<k) :
    ∃ i : Fin k, ∀ t<L+1, i+(t:Fin k)∉E := by
  classical
  by_contra! h
  let f : E × Fin (L+1) → Fin k := fun p => p.1.val-(p.2.val:Fin k)
  have hf : Function.Surjective f := by
    intro i
    obtain ⟨t,ht,he⟩ := h i
    refine ⟨⟨⟨i+(t:Fin k),he⟩,⟨t,ht⟩⟩,?_⟩
    simp [f]
  have hc := Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hc
  omega

/-- If every run of L+1 sites meets the marked set, the circumference is bounded
by the number of marked sites times that run length. -/
theorem length_le_marked_mul {k L : ℕ} [NeZero k] (E : Finset (Fin k))
    (hcover : ∀ i : Fin k, ∃ t<L+1, i+(t:Fin k)∈E) :
    k≤E.card*(L+1) := by
  by_contra! h
  obtain ⟨i,hi⟩ := empty_run_of_card E h
  obtain ⟨t,ht,he⟩ := hcover i
  exact hi t ht he

end CollatzConjecture.WindowGapCover

namespace CollatzConjecture.WindowSparseNumerator

open BinaryAlphabet SingleWindowCycles
open Fin.CommRing

theorem phase_get_rotate (w : List ℕ) [NeZero w.length] (i : Fin w.length)
    (t : ℕ) (ht : t<w.length) :
    phaseExponent w (i+(t:Fin w.length)) = (w.rotate i.val)[t]'(by simpa using ht) := by
  have hh (j : Fin w.length) : phaseExponent w j = w[j.val] := by
    simp only [phaseExponent,List.headD_eq_head?_getD,List.head?_rotate j.isLt,
      List.getElem?_eq_getElem j.isLt,Option.getD_some]
  rw [hh,List.getElem_rotate]
  congr 1
  simp only [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt ht]
  rw [Nat.add_comm]

/-- Consecutive equal window sums recover every exponent in the intervening run. -/
theorem common_prefix_of_empty_run (w : List ℕ) [NeZero w.length] (h q : ℕ)
    (i : Fin w.length) (L : ℕ) (hL : L≤w.length)
    (he : ∀ t<L+1, window w h (i+(t:Fin w.length))=q) :
    (w.rotate i.val).take L = (w.rotate (i.val+h)).take L := by
  apply List.ext_getElem (by simp)
  intro t ht hs
  have htL : t<L := by simpa only [List.length_take,List.length_rotate,Nat.min_eq_left hL] using ht
  have htk : t<w.length := by omega
  have ha:=he t (by omega)
  have hb:=he (t+1) (by omega)
  have hh:=window_next_balance w h (i+(t:Fin w.length))
  have hnext : (finRotate w.length) (i+(t:Fin w.length)) = i+((t+1:ℕ):Fin w.length) := by
    rw [finRotate_apply,Nat.cast_add,Nat.cast_one]
    abel
  have hbb : window w h ((finRotate w.length) (i+(t:Fin w.length)))=q := by rw [hnext]; exact hb
  rw [hbb,ha] at hh
  have hletter : phaseExponent w (i+(t:Fin w.length)) =
      phaseExponent w (i+((t+h:ℕ):Fin w.length)) := by
    have hx : phaseExponent w (i+(t:Fin w.length)) =
        phaseExponent w (shift w h (i+(t:Fin w.length))) := by omega
    simpa only [shift_eq_add,Nat.cast_add,add_assoc] using hx
  rw [List.getElem_take,List.getElem_take]
  have hleft:=phase_get_rotate w i t htk
  have hright:=phase_get_rotate w (i+(h:Fin w.length)) t htk
  have hr : w.rotate (i+(h:Fin w.length)).val = w.rotate (i.val+h) := by
    rw [show (i+(h:Fin w.length)).val=(i.val+h)%w.length by simp [Fin.val_add,Fin.val_natCast,Nat.add_mod]]
    exact List.rotate_mod w (i.val+h)
  have hright' : phaseExponent w ((i+(h:Fin w.length))+(t:Fin w.length)) = (w.rotate (i.val+h))[t]' (by simpa using htk) := by
    simpa only [hr] using hright
  have heq : i+((t+h:ℕ):Fin w.length) = (i+(h:Fin w.length))+(t:Fin w.length) := by
    push_cast
    abel
  rw [heq,hleft,hright'] at hletter
  exact hletter

private theorem phase_shift_eq_of_rotate_eq (w : List ℕ) [NeZero w.length] (h : ℕ)
    (hr : w.rotate h=w) (i : Fin w.length) :
    phaseExponent w (shift w h i)=phaseExponent w i := by
  rw [shift_eq_add]
  have heq : w.rotate (i+(h:Fin w.length)).val=w.rotate i.val := by
    have hh : (i+(h:Fin w.length)).val=(i.val+h)%w.length := by
      simp only [Fin.val_add,Fin.val_natCast]
      exact Nat.add_mod_mod i.val h w.length
    rw [hh,List.rotate_mod,←List.rotate_rotate,show (w.rotate i.val).rotate h = (w.rotate h).rotate i.val by
      simp only [List.rotate_rotate,Nat.add_comm]]
    rw [hr]
  exact congrArg (fun u : List ℕ => u.headD 0) heq

/-- An actual upper window with at least one zero defect cannot be an exact
rotation period. This permits repeated words in the final complexity estimate. -/
theorem shift_ne_of_one_good_window (w : List ℕ) [NeZero w.length] (h q : ℕ)
    (hupper : h*w.sum<w.length*q)
    (hgood : ∃ i : Fin w.length,window w h i=q) : w.rotate h≠w := by
  intro hr
  have hnext (j : Fin w.length) : window w h ((finRotate w.length) j)=window w h j := by
    have hh:=window_next_balance w h j
    rw [phase_shift_eq_of_rotate_eq w h hr j] at hh
    omega
  obtain ⟨i,hi⟩:=hgood
  have hall (j : Fin w.length) : window w h j=q := by
    have run (n : ℕ) : window w h ((finRotate w.length)^[n] i)=window w h i := by
      induction n with
      | zero => rfl
      | succ n ih => simpa only [Function.iterate_succ_apply',hnext] using ih
    obtain ⟨n,hn⟩:=next_transitive w i j
    rw [←hn,run,hi]
  have hsum:=sum_window w h
  simp_rw [hall] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hsum
  omega


end CollatzConjecture.WindowSparseNumerator

namespace CollatzConjecture.WindowFiniteComplexity

open BinaryAlphabet SingleWindowCycles PrimitiveCycleReduction Finset
open Fin.CommRing

noncomputable def defects (w : List ℕ) (h q : ℕ) : Finset (Fin w.length) :=
  univ.filter (fun i => window w h i≠q)

theorem defects_pos (w : List ℕ) (h q : ℕ) (hupper : h*w.sum<w.length*q) :
    0<(defects w h q).card := by
  classical
  by_contra! hz
  have hall (i : Fin w.length) : window w h i=q := by
    by_contra hh
    have hm : i∈defects w h q := by simp [defects,hh]
    have := card_pos.mpr ⟨i,hm⟩
    omega
  have hs:=sum_window w h
  simp_rw [hall] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  omega

/-- A single actual bound on all phase heights forces a quantitative complexity
bound for every upper window. Repetitions and unbounded alphabets are allowed. -/
theorem period_bound_of_phase_bound (w : List ℕ) (h q W : ℕ)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hupper : h*w.sum<w.length*q)
    (hphase : ∀ i : Fin w.length, phaseHeight w i ≤
      w.length*2^(W+MerleArc.loss w.length+2)) :
    w.length ≤ (defects w h q).card*(W+MerleArc.loss w.length+Nat.log 2 w.length+5) := by
  classical
  have hw : 0<w.length := by
    by_contra! h
    have he : w=[] := List.length_eq_zero_iff.mp (by omega)
    simp [he,cycleDenominator] at hd
  let : NeZero w.length := ⟨by omega⟩
  let m:=(defects w h q).card
  let L:=W+MerleArc.loss w.length+Nat.log 2 w.length+4
  have hm : 0 < m := defects_pos w h q hupper
  by_contra! hbad
  have hs : m*(L+1)<w.length := by dsimp [m,L]; omega
  have hL : L≤w.length := by
    have hp : L+1≤ m*(L+1) := Nat.le_mul_of_pos_left _ hm
    omega
  obtain ⟨i,hrun⟩:=WindowGapCover.empty_run_of_card (defects w h q) hs
  have hrun' (t : ℕ) (ht:t<L+1) : window w h (i+(t:Fin w.length))=q := by
    have hh:=hrun t ht
    simpa [defects] using hh
  have heq:=WindowSparseNumerator.common_prefix_of_empty_run w h q i L hL hrun'
  have hneq:=WindowSparseNumerator.shift_ne_of_one_good_window w h q hupper
    ⟨i,by simpa using hrun' 0 (by omega)⟩
  have hrot : w.rotate i.val ≠ w.rotate (i.val+h) := by
    intro he
    apply hneq
    have he' : w.rotate i.val=(w.rotate h).rotate i.val := by
      simpa only [List.rotate_rotate,Nat.add_comm] using he
    exact (List.rotate_eq_rotate.mp he').symm
  have hthree:=ThreeGapEndpoint.matching_endpoint_bound w i.val (i.val+h) L ha hd hi hL heq hrot
  have hbound (n : ℕ) : cycleValue (w.rotate n) ≤ w.length*2^(W+MerleArc.loss w.length+2) := by
    let j : Fin w.length:=⟨n%w.length,Nat.mod_lt _ hw⟩
    have hj:=hphase j
    rw [phaseHeight_eq_cycleValue_rotate w hd hi] at hj
    simpa only [j,List.rotate_mod] using hj
  have hmax:=max_le (hbound (i.val+L)) (hbound (i.val+h+L))
  have htwo : 2^L≤(3:ℕ)^L := Nat.pow_le_pow_left (by decide) _
  have hpow:=Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) w.length
  have hexp : Nat.log 2 w.length+1+(W+MerleArc.loss w.length+2)<L := by dsimp [L]; omega
  have hsmall : w.length*2^(W+MerleArc.loss w.length+2)<(2:ℕ)^L := calc
    _ < 2^(Nat.log 2 w.length+1)*2^(W+MerleArc.loss w.length+2) :=
      Nat.mul_lt_mul_of_pos_right hpow (by positivity)
    _ = 2^(Nat.log 2 w.length+1+(W+MerleArc.loss w.length+2)) := by simp only [pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) hexp
  omega


end CollatzConjecture.WindowFiniteComplexity

namespace CollatzConjecture.WindowFiniteComplexity

open BinaryAlphabet SingleWindowCycles PrimitiveCycleReduction Finset
open Fin.CommRing

/-- Every sufficiently long defect-free window run would force an endpoint
higher than the supplied actual phase bound. -/
theorem length_le_defects_mul (w : List ℕ) (h q T L : ℕ)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hupper : h*w.sum<w.length*q)
    (hphase : ∀ i : Fin w.length,phaseHeight w i≤T) (hTL : T<3^L) :
    w.length≤(defects w h q).card*(L+1) := by
  classical
  have hw : 0<w.length := by
    by_contra! hz
    have he : w=[] := List.length_eq_zero_iff.mp (by omega)
    simp [he,cycleDenominator] at hd
  let : NeZero w.length:=⟨by omega⟩
  have hm: 0 < (defects w h q).card:=defects_pos w h q hupper
  by_contra! hsmall
  have hL:L≤w.length := by
    have hp:=Nat.le_mul_of_pos_left (L+1) hm
    omega
  obtain ⟨i,hrun⟩:=WindowGapCover.empty_run_of_card (defects w h q) hsmall
  have hrun' (t : ℕ) (ht:t<L+1) : window w h (i+(t:Fin w.length))=q := by
    simpa [defects] using hrun t ht
  have heq:=WindowSparseNumerator.common_prefix_of_empty_run w h q i L hL hrun'
  have hneq:=WindowSparseNumerator.shift_ne_of_one_good_window w h q hupper
    ⟨i,by simpa using hrun' 0 (by omega)⟩
  have hrot:w.rotate i.val≠w.rotate (i.val+h) := by
    intro he
    apply hneq
    have he':w.rotate i.val=(w.rotate h).rotate i.val := by
      simpa only[List.rotate_rotate,Nat.add_comm] using he
    exact (List.rotate_eq_rotate.mp he').symm
  have hs:=ThreeGapEndpoint.matching_endpoint_bound w i.val (i.val+h) L ha hd hi hL heq hrot
  have hb (n:ℕ) : cycleValue (w.rotate n)≤T := by
    let j:Fin w.length:=⟨n%w.length,Nat.mod_lt _ hw⟩
    have hh:=hphase j
    rw[phaseHeight_eq_cycleValue_rotate w hd hi] at hh
    simpa only[j,List.rotate_mod] using hh
  have hmax:=max_le (hb (i.val+L)) (hb (i.val+h+L))
  omega

theorem two_pow_lt_three_pow (P L : ℕ) (h : 12*P<19*L) :
    (2:ℕ)^P<3^L := by
  by_contra! hbad
  have hpow:=Nat.pow_le_pow_left hbad 12
  have hbig : (2:ℕ)^(19*L)≤3^(12*L) := by
    simpa only [pow_mul] using Nat.pow_le_pow_left (by decide : (2:ℕ)^19≤3^12) L
  have hlt : (2:ℕ)^(12*P)<2^(19*L) := Nat.pow_lt_pow_right (by decide) h
  rw[←pow_mul,←pow_mul,Nat.mul_comm L 12,Nat.mul_comm P 12] at hpow
  omega

/-- Retaining ternary endpoint separation improves the leading constant from
one to 19/12, with all finite logarithmic costs explicit. -/
theorem period_bound_ternary (w : List ℕ) (h q W : ℕ)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hupper : h*w.sum<w.length*q)
    (hphase : ∀ i : Fin w.length,phaseHeight w i≤w.length*2^(W+MerleArc.loss w.length+2)) :
    19*w.length≤(defects w h q).card*
      (12*(W+MerleArc.loss w.length+Nat.log 2 w.length+3)+38) := by
  let P:=W+MerleArc.loss w.length+Nat.log 2 w.length+3
  let L:=(12*P)/19+1
  have hdv:=Nat.mod_add_div (12*P) 19
  have hmod:=Nat.mod_lt (12*P) (by decide : 0<19)
  have h12:12*P<19*L := by dsimp[L]; omega
  have h3:=two_pow_lt_three_pow P L h12
  have hkpow:=Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) w.length
  have hbound : w.length*2^(W+MerleArc.loss w.length+2)<(2:ℕ)^P := calc
    _ < 2^(Nat.log 2 w.length+1)*2^(W+MerleArc.loss w.length+2) :=
      Nat.mul_lt_mul_of_pos_right hkpow (by positivity)
    _ = _ := by dsimp[P]; simp only[pow_add]; ring
  have hc:=length_le_defects_mul w h q (w.length*2^(W+MerleArc.loss w.length+2)) L
    ha hd hi hupper hphase (hbound.trans h3)
  have hL:19*(L+1)≤12*P+38 := by dsimp[L]; omega
  calc
    _ ≤ 19*((defects w h q).card*(L+1)) := Nat.mul_le_mul_left 19 hc
    _ = (defects w h q).card*(19*(L+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hL


end CollatzConjecture.WindowFiniteComplexity

namespace CollatzConjecture.WindowComplexityRate
open Filter

def overhead (k : ℕ) : ℕ := MerleArc.loss k+Nat.log 2 k+5

/-- The explicit, proved logarithmic-form cost is negligible on the square-root
scale. All constants in the finite cost have already been fixed. -/
theorem overhead_small {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ k : ℕ in atTop, (overhead k:ℝ) ≤ ε*Real.sqrt k := by
  let C : ℝ := 243*(2*10^12+5)
  have hC : 0<C := by norm_num [C]
  have hlittle := (isLittleO_log_rpow_rpow_atTop (5:ℝ) (by norm_num : (0:ℝ)<1/2)).bound
    (show 0<ε/C by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlittle,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    Filter.eventually_ge_atTop (2^334)] with k hk hL hlarge
  change 1≤Real.log (k:ℝ) at hL
  change ‖Real.log (k:ℝ)^(5:ℝ)‖ ≤ (ε/C)*‖(k:ℝ)^(1/2:ℝ)‖ at hk
  rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    ←Real.sqrt_eq_rpow] at hk
  have hdyad := Real.natLog_le_logb k 2
  unfold Real.logb at hdyad
  norm_num only [Nat.cast_ofNat] at hdyad
  have hlin : Real.log k/Real.log 2 ≤ 2*Real.log k := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    nlinarith [mul_nonneg (zero_le_one.trans hL)
      (show 0≤Real.log 2-1/2 by linarith [Real.log_two_gt_d9])]
  have hν : (Nat.log 2 k:ℝ)+1 ≤ 3*Real.log k := by linarith
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(Nat.log 2 k:ℝ)+1) hν 5
  rw [mul_pow] at hp
  have hν1 : (1:ℝ)≤(Nat.log 2 k:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 k)]
  have hν5 : (Nat.log 2 k:ℝ)+1 ≤ ((Nat.log 2 k:ℝ)+1)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hν1 (by decide : 1≤5)
  have hover : (overhead k:ℝ) ≤ C*Real.log (k:ℝ)^5 := by
    simp only [overhead,MerleArc.loss,ite_eq_right (by omega : ¬k<2^334)]
    push_cast
    dsimp [C]
    nlinarith only [hp,hν5]
  calc
    (overhead k:ℝ) ≤ C*Real.log (k:ℝ)^5 := hover
    _ ≤ ε*Real.sqrt k := by
      have hmul := mul_le_mul_of_nonneg_left hk hC.le
      field_simp at hmul
      nlinarith only [hmul]

/-- A finite window complexity bound forces an asymptotically sharp quadratic
constraint uniformly over every window and every determinant. -/
theorem eventual_quadratic {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m δ : ℕ,
      k ≤ m * (m + δ + overhead k) → (1 - ε) * (k : ℝ) ≤ (m : ℝ) * (m + δ) := by
  filter_upwards [overhead_small hε] with k hk
  intro m δ h
  have h' : (k:ℝ) ≤ (m:ℝ)*(m+δ+(overhead k:ℝ)) := by exact_mod_cast h
  have hk0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hk0
  have hsp := Real.sqrt_nonneg (k:ℝ)
  have hm : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hd : 0≤(δ:ℝ) := Nat.cast_nonneg _
  by_cases hb : (m:ℝ)≤Real.sqrt k
  · have he := mul_le_mul hb hk (Nat.cast_nonneg (overhead k)) hsp
    have hsε := congrArg (fun x : ℝ => ε*x) hs
    nlinarith only [h',he,hsε]
  · have hb' : Real.sqrt k≤(m:ℝ) := (lt_of_not_ge hb).le
    have hsq := mul_self_le_mul_self hsp hb'
    nlinarith only [hs,hsq,mul_nonneg hm hd,mul_nonneg hε.le hk0]

end CollatzConjecture.WindowComplexityRate

namespace CollatzConjecture.WindowComplexityRate

/-- Ternary separation preserves the factor 19/12 in the asymptotic quadratic
restriction. The finite additive cost is negligible uniformly in m and δ. -/
theorem eventual_ternary {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ m δ : ℕ,
      19*k ≤ 12*m*(m+δ+overhead k+2) →
      (19/12-ε)*(k:ℝ) ≤ (m:ℝ)*(m+δ) := by
  filter_upwards [overhead_small (show 0<ε/6 by positivity)] with k hk
  intro m δ h
  have h' : (19:ℝ)*k ≤ 12*m*(m+δ+(overhead k:ℝ)+2) := by exact_mod_cast h
  have hE : (overhead k:ℝ)+2 ≤ 3*(overhead k:ℝ) := by
    have hlow : 5≤overhead k := by unfold overhead; omega
    have hlowR : (5:ℝ)≤overhead k := by exact_mod_cast hlow
    linarith
  have hk' : (overhead k:ℝ)+2 ≤ ε/2*Real.sqrt k := by linarith only [hk,hE]
  have hk0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hk0
  have hsp := Real.sqrt_nonneg (k:ℝ)
  have hm : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hd : 0≤(δ:ℝ) := Nat.cast_nonneg _
  by_cases hb : (m:ℝ)≤2*Real.sqrt k
  · have he := mul_le_mul hb hk' (by positivity : 0≤(overhead k:ℝ)+2) (by positivity : 0≤2*Real.sqrt k)
    have hsε := congrArg (fun x : ℝ => ε*x) hs
    nlinarith only [h',he,hsε]
  · have hb' : 2*Real.sqrt k≤(m:ℝ) := (lt_of_not_ge hb).le
    have hsq := mul_self_le_mul_self (by positivity : 0≤2*Real.sqrt k) hb'
    nlinarith only [hs,hsq,mul_nonneg hm hd,mul_nonneg hε.le hk0]

end CollatzConjecture.WindowComplexityRate

namespace CollatzConjecture.WindowCycleComplexity

/-- The first integer above the mean sum in a window of h odd steps. -/
def upperValue (w : List ℕ) (h : ℕ) : ℕ := h*w.sum/w.length+1

/-- The positive determinant of the upper window and the full cycle shape. -/
def determinant (w : List ℕ) (h : ℕ) : ℕ := w.length*upperValue w h-h*w.sum

/-- The number of actual h-step windows which miss the upper mean sum. -/
noncomputable def defectCount (w : List ℕ) (h : ℕ) : ℕ :=
  (WindowFiniteComplexity.defects w h (upperValue w h)).card

theorem upper_parameters (w : List ℕ) (h : ℕ) (hk : 0<w.length) :
    h*w.sum+determinant w h=w.length*upperValue w h ∧
      0<determinant w h ∧ determinant w h≤w.length := by
  have hlt := Nat.lt_mul_div_succ (h*w.sum) hk
  have hlow := Nat.div_mul_le_self (h*w.sum) w.length
  have hq : w.length*upperValue w h = (h*w.sum/w.length)*w.length+w.length := by
    simp only [upperValue,Nat.mul_add,Nat.mul_one]; ring
  have hlt' : h*w.sum<w.length*upperValue w h := by
    simpa only [upperValue,Nat.mul_comm] using hlt
  change h*w.sum+(w.length*upperValue w h-h*w.sum)=w.length*upperValue w h ∧
    0<w.length*upperValue w h-h*w.sum ∧ w.length*upperValue w h-h*w.sum≤w.length
  constructor
  · omega
  · constructor <;> omega

/-- Every upper window in every nontrivial positive integral cycle obeys this
pointwise complexity bound. The exponent alphabet and common divisors are unrestricted. -/
theorem finite_bound (w : List ℕ) (h : ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hh : h≤w.length) :
    w.length ≤ defectCount w h *
      (defectCount w h+determinant w h+WindowComplexityRate.overhead w.length) := by
  have hw : 0<w.length := by
    by_contra! h
    have he : w=[] := List.length_eq_zero_iff.mp (by omega)
    simp [he,cycleDenominator] at hd
  have hshi := (cycleWord_sum_range_of_nontrivial_integral_root hd hi hne).2
  obtain ⟨hδ,hδpos,hδle⟩ := upper_parameters w h hw
  have hspan (i j : Fin w.length) :
      WindowDefectWidth.height w i-WindowDefectWidth.height w j ≤
        (defectCount w h+determinant w h:ℕ) := by
    have hs := WindowDefectWidth.span_bound w h (upperValue w h) (determinant w h)
      ha hshi hw hh hδ hδpos hδle i j
    change WindowDefectWidth.height w i-WindowDefectWidth.height w j+1 ≤
      (defectCount w h+determinant w h:ℕ) at hs
    omega
  have hp := WindowPhaseHeight.all_phase_heights w (defectCount w h+determinant w h) hd hi hspan
  have hm := WindowFiniteComplexity.period_bound_of_phase_bound w h (upperValue w h)
    (defectCount w h+determinant w h) ha hd hi (by omega) hp
  simpa only [defectCount,WindowComplexityRate.overhead,Nat.add_assoc] using hm

/-- The quadratic restriction is uniform in the candidate word and window length. -/
theorem eventual_quadratic {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (w : List ℕ) (h : ℕ), w.length=k →
      (∀ a∈w,0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 →
      cycleRoot w≠1 → h≤k →
      (1-ε)*(k:ℝ) ≤ (defectCount w h:ℝ)*(defectCount w h+determinant w h) := by
  filter_upwards [WindowComplexityRate.eventual_quadratic hε] with k hk
  intro w h hw ha hd hi hne hh
  subst k
  exact hk (defectCount w h) (determinant w h) (finite_bound w h ha hd hi hne hh)


/-- Keeping the full ternary separation gives the sharper finite coefficient. -/
theorem finite_ternary_bound (w : List ℕ) (h : ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hh : h≤w.length) :
    19*w.length ≤ defectCount w h *
      (12*(defectCount w h+determinant w h+MerleArc.loss w.length+
        Nat.log 2 w.length+3)+38) := by
  have hw : 0<w.length := by
    by_contra! h
    have he : w=[] := List.length_eq_zero_iff.mp (by omega)
    simp [he,cycleDenominator] at hd
  have hshi := (cycleWord_sum_range_of_nontrivial_integral_root hd hi hne).2
  obtain ⟨hδ,hδpos,hδle⟩ := upper_parameters w h hw
  have hspan (i j : Fin w.length) :
      WindowDefectWidth.height w i-WindowDefectWidth.height w j ≤
        (defectCount w h+determinant w h:ℕ) := by
    have hs := WindowDefectWidth.span_bound w h (upperValue w h) (determinant w h)
      ha hshi hw hh hδ hδpos hδle i j
    change WindowDefectWidth.height w i-WindowDefectWidth.height w j+1 ≤
      (defectCount w h+determinant w h:ℕ) at hs
    omega
  have hp := WindowPhaseHeight.all_phase_heights w (defectCount w h+determinant w h) hd hi hspan
  have hm := WindowFiniteComplexity.period_bound_ternary w h (upperValue w h)
    (defectCount w h+determinant w h) ha hd hi (by omega) hp
  simpa only [defectCount,Nat.add_assoc] using hm

/-- Uniformly over all candidate words, every upper window satisfies the
sharper quadratic obstruction at sufficiently large periods. -/
theorem eventual_ternary {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (w : List ℕ) (h : ℕ), w.length=k →
      (∀ a∈w,0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 →
      cycleRoot w≠1 → h≤k →
      (19/12-ε)*(k:ℝ) ≤ (defectCount w h:ℝ)*(defectCount w h+determinant w h) := by
  filter_upwards [WindowComplexityRate.eventual_ternary hε] with k hk
  intro w h hw ha hd hi hne hh
  subst k
  apply hk (defectCount w h) (determinant w h)
  have hf := finite_ternary_bound w h ha hd hi hne hh
  have hc : 12*(defectCount w h+determinant w h+MerleArc.loss w.length+
      Nat.log 2 w.length+3)+38 ≤
      12*(defectCount w h+determinant w h+WindowComplexityRate.overhead w.length+2) := by
    unfold WindowComplexityRate.overhead
    omega
  calc
    _ ≤ _ := hf
    _ ≤ defectCount w h*(12*(defectCount w h+determinant w h+
        WindowComplexityRate.overhead w.length+2)) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring



end CollatzConjecture.WindowCycleComplexity

/-! The reduced denominator of the division-count/odd-period ratio in a
primitive integral cycle. The logarithmic separation comes from Merle's
two-log estimate; uniform upper budgets come from periodic-state sparsity. -/

namespace CollatzConjecture.ReducedShapeGrowth

open BinaryAlphabet RealizedCyclePeriods
set_option exponentiation.threshold 400

theorem budget_le : budget ≤ (2:ℝ)^18 := by
  have h22 : ((2:ℝ)^(-(1/22):ℝ))^22 = 1/2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsmall : (2:ℝ)^(-(1/22):ℝ) ≤ 63/64 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (22:ℕ) ≠ 0)).mp
    rw [h22]
    norm_num
  have hfrac : (2:ℝ)^(21/22:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (21/22:ℝ) ≤ 1)
  unfold budget CycleHarmonicTail.tailConstant
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

private theorem quotient_data (w : List ℕ) (hd : 0 < cycleDenominator w)
    {g : ℕ} (hk : g ∣ w.length) (hs : g ∣ w.sum) :
    0 < g ∧ 0 < w.length / g ∧
      0 < ((w.sum/g : ℕ):ℝ)*Real.log 2-((w.length/g:ℕ):ℝ)*Real.log 3 ∧
      defect w = g * (((w.sum/g : ℕ):ℝ)*Real.log 2-((w.length/g:ℕ):ℝ)*Real.log 3) := by
  have hlen : 0 < w.length := List.length_pos_iff.mpr (by rintro rfl; simp [cycleDenominator] at hd)
  have hgk := Nat.mul_div_cancel' hk
  have hgs := Nat.mul_div_cancel' hs
  have hgp : 0 < g * (w.length/g) := hgk.symm ▸ hlen
  have hg : 0 < g := Nat.pos_of_mul_pos_right hgp
  have hq : 0 < w.length / g := Nat.pos_of_mul_pos_left hgp
  have heq : defect w = g * (((w.sum/g : ℕ):ℝ)*Real.log 2-((w.length/g:ℕ):ℝ)*Real.log 3) := by
    have hkr : (g:ℝ)*((w.length/g:ℕ):ℝ) = w.length := by exact_mod_cast hgk
    have hsr : (g:ℝ)*((w.sum/g:ℕ):ℝ) = w.sum := by exact_mod_cast hgs
    unfold defect
    rw [← hkr, ← hsr]
    ring
  have hp : (3:ℝ)^w.length < 2^w.sum := by exact_mod_cast sub_pos.mp hd
  have hp' := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow,Real.log_pow] at hp'
  have hdef : 0 < defect w := sub_pos.mpr hp'
  rw [heq] at hdef
  exact ⟨hg,hq,pos_of_mul_pos_right hdef (Nat.cast_nonneg _),heq⟩

/-- Any common divisor multiplies the full Merle separation at the reduced
period, at the same actual height floor as the periodic-state estimate. -/
theorem multiplicity_budget (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hp : PrimitiveRotations w) {g : ℕ} (hk : g ∣ w.length) (hs : g ∣ w.sum)
    {M : ℕ} (hM : 0 < M) (hmin : ∀ i, M ≤ phaseHeight w i) :
    (g:ℝ) / (2:ℝ)^(MerleArc.loss (w.length/g)) ≤
      budget * (M:ℝ)^(-(1/22):ℝ) := by
  obtain ⟨_,hq,hgap,heq⟩ := quotient_data w hd hk hs
  have hL := MerleArc.inverse_dyadic_le_gap (w.sum/g) (w.length/g) hq
  rw [abs_of_pos hgap] at hL
  calc
    _ = g * (1 / (2:ℝ)^(MerleArc.loss (w.length/g))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg g)
    _ = _ := heq.symm
    _ ≤ _ := by simpa only [budget,mul_assoc] using defect_bound w ha hd hi hp hM hmin

/-- Explicit upper bound on the multiplicity, for all periods. -/
theorem multiplicity_le (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hp : PrimitiveRotations w) {g : ℕ} (hk : g ∣ w.length) (hs : g ∣ w.sum) :
    g ≤ 2^(18 + MerleArc.loss (w.length/g)) := by
  have h := multiplicity_budget w ha hd hi hp hk hs (M:=1) (by decide) (phaseHeight_pos w hd)
  simp only [Nat.cast_one,Real.one_rpow,mul_one] at h
  have hh := (div_le_iff₀ (by positivity)).mp (h.trans budget_le)
  rw [← pow_add] at hh
  exact_mod_cast hh

/-- The binary length of k is at most a fixed fifth power of the binary
length of its reduced shape denominator q, uniformly over all actual
primitive integral cycle words. In particular q grows faster than every
fixed power of log k. -/
theorem binary_length_bound (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hp : PrimitiveRotations w) {g : ℕ} (hk : g ∣ w.length) (hs : g ∣ w.sum) :
    Nat.log 2 w.length < (2*10^12+19)*(Nat.log 2 (w.length/g)+1)^5 := by
  let q := w.length/g
  let j := Nat.log 2 q
  have hg := multiplicity_le w ha hd hi hp hk hs
  have hq0 := (quotient_data w hd hk hs).2.1
  have hq := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have he : g*q = w.length := Nat.mul_div_cancel' hk
  have H : w.length < 2^(18+MerleArc.loss q + (j+1)) := by
    rw [pow_add, ← he]
    exact Nat.mul_lt_mul_of_le_of_lt hg hq (by positivity)
  have hpos : w.length ≠ 0 := by rintro hh; have := List.length_eq_zero_iff.mp hh; simp [this,cycleDenominator] at hd
  have hh := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hpos).mpr H
  have h1 : 1 ≤ (j+1)^5 := Nat.one_le_pow _ _ (by omega)
  have hj : j+1 ≤ (j+1)^5 := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (show 1 ≤ j+1 by omega) (show 1 ≤ 5 by decide)
  have hLoss : MerleArc.loss q ≤ 2*10^12*(j+1)^5 := by
    unfold MerleArc.loss
    split_ifs <;> dsimp [j] at * <;> omega
  change Nat.log 2 w.length < (2*10^12+19)*(j+1)^5
  omega

theorem polynomial_vs_dyadic (a d : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, a * t^d < 2^t := by
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)).eventually_lt_const
    (show (0:ℝ)<1/(a+1) by positivity)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hh
  refine ⟨N,fun t ht => ?_⟩
  have h := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^t) (by positivity : (0:ℝ)<a+1)).mp (hN t ht)
  have h' : (a:ℝ)*(t:ℝ)^d < (2:ℝ)^t := by nlinarith only [h, pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) d]
  exact_mod_cast h'

/-- The true reduced denominator of the shape ratio of a primitive integral
word eventually exceeds every fixed power of the logarithm of its period,
uniformly over all words of that period. -/
theorem reduced_period_beats_polylog (A d : ℕ) :
    ∃ K : ℕ, ∀ w : List ℕ, K ≤ w.length → (∀ a ∈ w, 0 < a) →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → PrimitiveRotations w →
      A * (Nat.log 2 w.length)^d < w.length / Nat.gcd w.length w.sum := by
  let C : ℕ := 2*10^12+19
  obtain ⟨N,hN⟩ := polynomial_vs_dyadic (2 * (A * C^d)) (5*d)
  refine ⟨2^(C*(N+1)^5),fun w hK ha hd hi hp => ?_⟩
  let g := Nat.gcd w.length w.sum
  let q := w.length/g
  let j := Nat.log 2 q
  have hk : g ∣ w.length := Nat.gcd_dvd_left _ _
  have hs : g ∣ w.sum := Nat.gcd_dvd_right _ _
  have hq := (quotient_data w hd hk hs).2.1
  have he : Nat.log 2 w.length < C*(j+1)^5 := binary_length_bound w ha hd hi hp hk hs
  have hK' := Nat.le_log_of_pow_le (by decide : 1<2) hK
  have hJ : N ≤ j+1 := by
    by_contra! h
    have hbad := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show j+1 ≤ N+1 by omega) 5)
    omega
  have ha' := hN (j+1) hJ
  have hz : A * (C*(j+1)^5)^d < 2^j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2)
    calc
      2*(A*(C*(j+1)^5)^d) = (2*(A*C^d))*(j+1)^(5*d) := by rw [mul_pow,pow_mul]; ring
      _ < _ := ha'
      _ = _ := by ring
  exact (Nat.mul_le_mul_left A (Nat.pow_le_pow_left he.le d)).trans_lt
    (hz.trans_le (Nat.pow_log_le_self 2 hq.ne'))

end CollatzConjecture.ReducedShapeGrowth

namespace CollatzConjecture.WindowShapeComplexity

open Filter BinaryAlphabet

/-- A fixed polynomial in the binary logarithm is negligible on the
square-root scale, with an exact natural-number cutoff. -/
theorem polylog_square_small (A e : ℕ) :
    ∃ K : ℕ, ∀ k≥K, 4*(A*(Nat.log 2 k+2)^e)^2≤k := by
  obtain ⟨N,hN⟩ := ReducedShapeGrowth.polynomial_vs_dyadic (4*A^2*3^(2*e)) (2*e)
  refine ⟨2^(max N 1),?_⟩
  intro k hk
  let t:=Nat.log 2 k
  have ht : max N 1≤t := Nat.le_log_of_pow_le (by decide : 1<(2:ℕ)) hk
  have ht1 : 1≤t := (le_max_right N 1).trans ht
  have htN : N≤t := (le_max_left N 1).trans ht
  have hpoly := hN t htN
  have hsub : t+2≤3*t := by omega
  have hpow := Nat.pow_le_pow_left hsub (2*e)
  have hbound : 4*(A*(t+2)^e)^2≤(4*A^2*3^(2*e))*t^(2*e) := by
    calc
      4*(A*(t+2)^e)^2 = 4*A^2*(t+2)^(2*e) := by rw [mul_pow,←pow_mul]; ring
      _ ≤ 4*A^2*(3*t)^(2*e) := Nat.mul_le_mul_left _ hpow
      _ = _ := by rw [mul_pow]; ring
  have hkpos : 0<k := lt_of_lt_of_le (by positivity : (0:ℕ)<2^(max N 1)) hk
  exact hbound.trans (hpoly.le.trans (Nat.pow_log_le_self 2 hkpos.ne'))

/-- The general window bound and the actual primitive shape bound together
force every reduced-Farey window to have more than any fixed polylogarithmic
number of defects. The finite complexity premise is supplied by the actual
window theorem in the final consumer. -/
theorem eventual_defects_of_finite_bound (A e : ℕ) :
    ∃ K : ℕ, ∀ (w : List ℕ) (m : ℕ), K≤w.length →
      (∀ a∈w,0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 →
      PrimitiveRotations w →
      w.length ≤ m * (m + Nat.gcd w.length w.sum + WindowComplexityRate.overhead w.length) →
      A * (Nat.log 2 w.length + 2)^e < m := by
  obtain ⟨K₁,hK₁⟩ := Filter.eventually_atTop.mp
    (WindowComplexityRate.eventual_quadratic (by norm_num : (0:ℝ)<1/2))
  obtain ⟨K₂,hK₂⟩ := ReducedShapeGrowth.reduced_period_beats_polylog (4*A*3^e) e
  obtain ⟨K₃,hK₃⟩ := polylog_square_small A e
  refine ⟨max (max K₁ K₂) (max K₃ 2),?_⟩
  intro w m hk ha hd hi hp hfinite
  have hk₁ : K₁≤w.length := (le_trans (le_max_left K₁ K₂) (le_max_left _ _)).trans hk
  have hk₂ : K₂≤w.length := (le_trans (le_max_right K₁ K₂) (le_max_left _ _)).trans hk
  have hk₃ : K₃≤w.length := (le_trans (le_max_left K₃ 2) (le_max_right _ _)).trans hk
  have hk2 : 2≤w.length := (le_trans (le_max_right K₃ 2) (le_max_right _ _)).trans hk
  let g:=Nat.gcd w.length w.sum
  let P:=A*(Nat.log 2 w.length+2)^e
  have hg : 0<g := Nat.gcd_pos_of_pos_left w.sum (by omega)
  have hdivide : g∣w.length := Nat.gcd_dvd_left _ _
  have he : g*(w.length/g)=w.length := Nat.mul_div_cancel' hdivide
  have ht : 1≤Nat.log 2 w.length := Nat.le_log_of_pow_le (by decide : 1<(2:ℕ)) hk2
  have hlog : Nat.log 2 w.length+2≤3*Nat.log 2 w.length := by omega
  have hP : 4*P < w.length/g := by
    have hq := hK₂ w hk₂ ha hd hi hp
    apply lt_of_le_of_lt _ hq
    dsimp [P]
    calc
      4*(A*(Nat.log 2 w.length+2)^e)
          ≤ 4*(A*(3*Nat.log 2 w.length)^e) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hlog e))
      _ = (4*A*3^e)*(Nat.log 2 w.length)^e := by rw [mul_pow]; ring
  have hsmall := hK₃ w.length hk₃
  have hhalf := hK₁ w.length hk₁ m g hfinite
  have hhalf' : w.length≤2*(m*(m+g)) := by
    have hreal : (w.length:ℝ)≤2*((m:ℝ)*(m+g)) := by linarith only [hhalf]
    exact_mod_cast hreal
  by_contra! hm
  change m≤P at hm
  have hprod : 4*m*g<w.length := by
    have hmq : 4*m<w.length/g := (Nat.mul_le_mul_left 4 hm).trans_lt hP
    have hh := Nat.mul_lt_mul_of_pos_left hmq hg
    rw [he] at hh
    nlinarith only [hh]
  have hsq : 4*m^2≤w.length := by
    have hm' := Nat.pow_le_pow_left hm 2
    have hh := Nat.mul_le_mul_left 4 hm'
    change 4*P^2≤w.length at hsmall
    exact hh.trans hsmall
  nlinarith only [hhalf',hprod,hsq]


end CollatzConjecture.WindowShapeComplexity

namespace CollatzConjecture.WindowShapeComplexity

open BinaryAlphabet WindowCycleComplexity

/-- The actual reduced-Farey window complexity of every sufficiently long
primitive integral cycle exceeds every fixed polynomial in the binary
logarithm of its period. Neither the exponent alphabet nor gcd is restricted. -/
theorem eventual_farey_defects (A e : ℕ) :
    ∃ K : ℕ, ∀ (w : List ℕ) (h : ℕ), K≤w.length →
      (∀ a∈w,0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 →
      cycleRoot w≠1 → PrimitiveRotations w → h≤w.length →
      determinant w h=Nat.gcd w.length w.sum →
      A * (Nat.log 2 w.length + 2)^e < defectCount w h := by
  obtain ⟨K,hK⟩ := eventual_defects_of_finite_bound A e
  refine ⟨K,?_⟩
  intro w h hk ha hd hi hne hp hh hδ
  apply hK w (defectCount w h) hk ha hd hi hp
  simpa only [hδ] using finite_bound w h ha hd hi hne hh


/-- Every nontrivial shape has a proper upper window whose determinant is
exactly the common divisor of the total period and exponent sum. -/
theorem exists_reduced_farey_window (w : List ℕ) (hk : 0<w.length)
    (hslo : w.length<w.sum) (hshi : w.sum<2*w.length) :
    ∃ h : ℕ, 0<h ∧ h<w.length ∧ determinant w h=Nat.gcd w.length w.sum := by
  let g:=Nat.gcd w.length w.sum
  let r:=w.length/g
  let p:=w.sum/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left w.sum hk
  have hgk : g∣w.length := Nat.gcd_dvd_left _ _
  have hgs : g∣w.sum := Nat.gcd_dvd_right _ _
  have hr : g*r=w.length := Nat.mul_div_cancel' hgk
  have hp : g*p=w.sum := Nat.mul_div_cancel' hgs
  have hrpos : 0<r := Nat.pos_of_mul_pos_left (show 0<g*r by omega)
  have hr2 : 1<r := by
    by_contra! hn
    have he : r=1 := by omega
    rw [he,Nat.mul_one] at hr
    have hp2 : 2≤p := by
      by_contra! hn
      have hh := Nat.mul_le_mul_left g (show p≤1 by omega)
      nlinarith only [hh,hp,hr,hslo]
    have hh := Nat.mul_le_mul_left g hp2
    nlinarith only [hh,hp,hr,hshi]
  have hcop : Nat.Coprime p r :=
    (Nat.coprime_div_gcd_div_gcd (m:=w.length) (n:=w.sum) hg).symm
  obtain ⟨h,hhr,hmod⟩ := Nat.exists_mul_mod_eq_of_coprime (r-1) hcop (by omega)
  have hmod' : h*p%r=r-1 := by simpa [Nat.mul_comm,Nat.mod_eq_of_lt (show r-1<r by omega)] using hmod
  have hpos : 0<h := by by_contra! hn; simp only [show h=0 by omega,Nat.zero_mul,Nat.zero_mod] at hmod'; omega
  let Q:=h*p/r+1
  have hQ : h*p+1=r*Q := by
    have he := Nat.mod_add_div (h*p) r
    dsimp [Q]
    nlinarith only [he,hmod',Nat.sub_add_cancel (show 1≤r by omega)]
  have hbig : h*w.sum+g=w.length*Q := by nlinarith only [hQ,hr,hp]
  have hgk' : g≤w.length := Nat.le_of_dvd hk hgk
  have hrle : r≤w.length := by
    have hh := Nat.le_mul_of_pos_left r hg
    omega
  obtain ⟨hδ,hδpos,hδle⟩ := upper_parameters w h hk
  have hqeq : upperValue w h=Q := by
    apply le_antisymm
    · by_contra! hn
      have hh := Nat.mul_le_mul_left w.length (show Q+1≤upperValue w h by omega)
      nlinarith only [hh,hδ,hbig,hδle,hg]
    · by_contra! hn
      have hh := Nat.mul_le_mul_left w.length (show upperValue w h+1≤Q by omega)
      nlinarith only [hh,hδ,hbig,hδpos,hgk']
  refine ⟨h,hpos,hhr.trans_le hrle,?_⟩
  rw [hqeq] at hδ
  omega

/-- The existence statement has no selected-window premise. Every sufficiently
long actual primitive cycle supplies a proper reduced-Farey window with more
than any fixed polylogarithmic number of defects. -/
theorem exists_superpolylog_window (A e : ℕ) :
    ∃ K : ℕ, ∀ w : List ℕ, K≤w.length →
      (∀ a∈w,0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 →
      cycleRoot w≠1 → PrimitiveRotations w →
      ∃ h : ℕ, 0<h ∧ h<w.length ∧
        determinant w h=Nat.gcd w.length w.sum ∧
        A * (Nat.log 2 w.length + 2)^e < defectCount w h := by
  obtain ⟨K,hK⟩ := eventual_farey_defects A e
  refine ⟨K,?_⟩
  intro w hk ha hd hi hne hp
  have hpos : 0<w.length := by
    by_contra! h
    have he : w=[] := List.length_eq_zero_iff.mp (by omega)
    simp [he,cycleDenominator] at hd
  obtain ⟨hslo,hshi⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hne
  obtain ⟨h,hhpos,hhlt,hδ⟩ := exists_reduced_farey_window w hpos hslo hshi
  exact ⟨h,hhpos,hhlt,hδ,hK w h hk ha hd hi hne hp hhlt.le hδ⟩


end CollatzConjecture.WindowShapeComplexity
