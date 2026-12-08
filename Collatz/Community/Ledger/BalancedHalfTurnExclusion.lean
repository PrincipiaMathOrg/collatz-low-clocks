import Collatz.Community.Ledger.IntegralCycleObstructions
import Collatz.Community.Ledger.EffectivePeriodCounts
import Collatz.Ledger.CycleRealization
import Collatz.Ledger.CycleComparison
import Mathlib
import Collatz.Community.Ledger.ValleyWordGeometry
import Collatz.Ledger.CycleSuffix
import Collatz.Community.Ledger.IntegralShiftSeparation

namespace CollatzConjecture.ShiftLogRatio

/-- Dropping the nonnegative numerator in the affine formula gives the
homogeneous contribution as a lower bound on the log-height change. -/
theorem affine_log_lower {u : List ℕ} {x y : ℕ} (h : AffineWord u x y)
    (hx : 0<x) (hy : 0<y) :
    (u.length:ℝ)*Real.log 3-(u.sum:ℝ)*Real.log 2 ≤ Real.log y-Real.log x := by
  have he := affineWord_formula h
  have hh : (3:ℕ)^u.length*x ≤ 2^u.sum*y := by omega
  have hhR : (3:ℝ)^u.length*x ≤ 2^u.sum*y := by exact_mod_cast hh
  have hx' : (0:ℝ)<x := by exact_mod_cast hx
  have hy' : (0:ℝ)<y := by exact_mod_cast hy
  have hr := Real.log_le_log (by positivity) hhR
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at hr
  linarith

/-- The error on each cyclic arc is nonnegative and bounded by the whole
cycle's logarithmic defect. The complementary arc accounts for the difference. -/
theorem prefix_log_bounds (w : List ℕ) (i d : ℕ) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hdw : d≤w.length) :
    (d:ℝ)*Real.log 3-(((w.rotate i).take d).sum:ℝ)*Real.log 2 ≤
        Real.log (cycleValue (w.rotate (i+d)))-Real.log (cycleValue (w.rotate i)) ∧
      Real.log (cycleValue (w.rotate (i+d)))-Real.log (cycleValue (w.rotate i)) ≤
        (d:ℝ)*Real.log 3-(((w.rotate i).take d).sum:ℝ)*Real.log 2+
          ((w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3) := by
  let u := (w.rotate i).take d
  let v := (w.rotate i).drop d
  have h1 : u++v = w.rotate i := List.take_append_drop _ _
  have h2 : v++u = w.rotate (i+d) := by
    rw [← List.rotate_rotate, List.rotate_eq_drop_append_take (by simpa using hdw)]
  have hden (t : ℕ) : 0<cycleDenominator (w.rotate t) := by rwa [cycleDenominator_list_rotate]
  have hint (t : ℕ) : (cycleRoot (w.rotate t)).den=1 := (cycleRoot_den_list_rotate w t hd).trans hi
  have hpos (t : ℕ) := cycleValue_pos (hden t) (hint t)
  have hU := ThreeGapEndpoint.prefix_path w i d hd hi hdw
  have hV := affineWord_prefix_of_integral_root v u (by rw [h2]; exact hden _)
    (by rw [h2]; exact hint _)
  rw [h2,h1] at hV
  have hlo := affine_log_lower hU (hpos _) (hpos _)
  have hhi := affine_log_lower hV (hpos _) (hpos _)
  have hlen : u.length = d := by simp [u,hdw]
  change (u.length:ℝ)*_ - (u.sum:ℝ)*_ ≤ _ at hlo
  rw [hlen] at hlo
  refine ⟨hlo,?_⟩
  have hl : u.length+v.length=w.length := by rw [← List.length_append,h1,List.length_rotate]
  have hs : u.sum+v.sum=w.sum := by rw [← List.sum_append,h1,(List.rotate_perm w i).sum_eq]
  rw [hlen] at hl
  have hlR : (d:ℝ)+(v.length:ℝ) = w.length := by exact_mod_cast hl
  have hsR : (u.sum:ℝ)+(v.sum:ℝ) = w.sum := by exact_mod_cast hs
  change _ ≤ (d:ℝ)*Real.log 3-(u.sum:ℝ)*Real.log 2+
    ((w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3)
  rw [← hsR, ← hlR]
  linarith

/-- A single primitive cycle spends at most the common, period-independent
budget in all its arcs together. -/
theorem primitive_defect_le (w : List ℕ) (hp : ∀ a ∈ w, 0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hprim : BinaryAlphabet.PrimitiveRotations w) :
    (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 ≤ RealizedCyclePeriods.budget := by
  have h := RealizedCyclePeriods.defect_bound w hp hd hi hprim (M:=1) (by decide)
    (fun i => BinaryAlphabet.phaseHeight_pos w hd i)
  simpa [RealizedCyclePeriods.defect, RealizedCyclePeriods.budget] using h

end CollatzConjecture.ShiftLogRatio

namespace CollatzConjecture.ShiftPairHeight

open Finset

/-- If every d-window has approximately the same exponent sum, every d-step
logarithmic height change is small. This uses the same cycle at its maximum
and minimum, so no restriction on the starting phase is required. -/
theorem log_change_of_window_bounds (w : List ℕ) (d V : ℕ) (C : ℝ)
    (hw : 0<w.length) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hwindow : ∀ i j, ((w.rotate i).take d).sum ≤ ((w.rotate j).take d).sum+V)
    (hpath : ∀ i,
      (d:ℝ)*Real.log 3 - (((w.rotate i).take d).sum:ℝ)*Real.log 2 ≤
        Real.log (cycleValue (w.rotate (i+d))) - Real.log (cycleValue (w.rotate i)) ∧
      Real.log (cycleValue (w.rotate (i+d))) - Real.log (cycleValue (w.rotate i)) ≤
        (d:ℝ)*Real.log 3 - (((w.rotate i).take d).sum:ℝ)*Real.log 2 + C)
    (i : ℕ) :
    |Real.log (cycleValue (w.rotate (i+d)))-Real.log (cycleValue (w.rotate i))|
       ≤ (V:ℝ)*Real.log 2 + C := by
  classical
  let Y (j : ℕ) := cycleValue (w.rotate j)
  have hpos (j : ℕ) : (0:ℝ)<Y j := by
    exact_mod_cast cycleValue_pos (by rwa [cycleDenominator_list_rotate] : 0<cycleDenominator (w.rotate j))
      ((cycleRoot_den_list_rotate w j hd).trans hi)
  have hset : (range w.length).Nonempty := ⟨0,mem_range.mpr hw⟩
  obtain ⟨a,_,hmax⟩ := (range w.length).exists_max_image Y hset
  obtain ⟨b,_,hmin⟩ := (range w.length).exists_min_image Y hset
  have hmod (j : ℕ) : Y (j%w.length) = Y j := by simp only [Y,List.rotate_mod]
  have hdown := hmax ((a+d)%w.length) (mem_range.mpr (Nat.mod_lt _ hw))
  have hup := hmin ((b+d)%w.length) (mem_range.mpr (Nat.mod_lt _ hw))
  rw [hmod] at hdown hup
  have hdlog := Real.log_le_log (hpos (a+d)) (by exact_mod_cast hdown : (Y (a+d):ℝ)≤Y a)
  have hulog := Real.log_le_log (hpos b) (by exact_mod_cast hup : (Y b:ℝ)≤Y (b+d))
  dsimp only [Y] at hdlog hulog
  have hvar (s t : ℕ) :
      (((w.rotate s).take d).sum:ℝ)*Real.log 2 ≤
        (((w.rotate t).take d).sum:ℝ)*Real.log 2 + V*Real.log 2 := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hwindow s t) (Real.log_nonneg (by norm_num))
  exact abs_le.mpr ⟨by linarith only [hulog,(hpath b).2,(hpath i).1,hvar i b],
    by linarith only [hdlog,(hpath a).1,(hpath i).2,hvar a i]⟩

/-- Adding one to positive heights contracts their logarithmic separation. -/
theorem log_add_one_increment_le {x y K : ℝ} (hx : 0<x) (hy : 0<y)
    (h : |Real.log y-Real.log x|≤K) :
    Real.log (y+1)-Real.log (x+1) ≤ K := by
  by_cases hxy : y<x
  · have he := Real.log_le_log (by positivity : 0<y+1) (by linarith : y+1≤x+1)
    linarith [abs_nonneg (Real.log y - Real.log x)]
  · have hr : (y+1)/(x+1) ≤ y/x := (div_le_div_iff₀ (by positivity) hx).mpr (by linarith)
    have hlog := Real.log_le_log (by positivity : 0<(y+1)/(x+1)) hr
    rw [Real.log_div (by positivity) (by positivity),Real.log_div hy.ne' hx.ne'] at hlog
    exact hlog.trans ((le_abs_self _).trans h)

end CollatzConjecture.ShiftPairHeight

namespace CollatzConjecture.HalfTurnTransfer

/-- Two exceptional exponents with the indicated common internal and external runs. -/
def half (a b : ℕ) (G F : List ℕ) := a :: (G ++ (b :: F))

private theorem hlen (a b : ℕ) (G F : List ℕ) : (half a b G F).length=G.length+F.length+2 := by
  simp [half]; omega

private theorem hsum (a b : ℕ) (G F : List ℕ) : (half a b G F).sum=a+b+G.sum+F.sum := by
  simp [half]; omega

theorem residue (a b t : ℕ) (G F : List ℕ) :
    wordNumerator (half (a+t) b G F) = wordNumerator (half a (b+t) G F) +
      (2^a*3^F.length)*((2^t-1)*wordNumerator (G++[1])) := by
  have ht : 2^t-1+1 = 2^t := by have := Nat.one_le_two_pow (n:=t); omega
  simp only [half,wordNumerator,wordNumerator_append,List.length_append,List.length_cons,
    List.length_nil,pow_add,pow_succ,
    pow_zero,mul_zero,add_zero,one_mul,mul_one]
  generalize 2^t=X at *
  obtain ⟨z,hz⟩ : ∃ z, X=z+1 := ⟨X-1,ht.symm⟩
  rw [hz,Nat.add_sub_cancel]
  ring

private theorem divisibility_of_balanced_path {u v : List ℕ} {x y : ℕ}
    (hu : AffineWord u x y) (hv : AffineWord v y x)
    (hs : u.sum=v.sum) (hl : u.length=v.length) :
    (2^u.sum+3^u.length : ℤ) ∣ (wordNumerator u:ℤ)-wordNumerator v := by
  have h₁ : (2:ℤ)^u.sum*y=(3:ℤ)^u.length*x+wordNumerator u := by exact_mod_cast affineWord_formula hu
  have h₂ : (2:ℤ)^u.sum*x=(3:ℤ)^u.length*y+wordNumerator v := by
    rw [hs,hl]; exact_mod_cast affineWord_formula hv
  refine ⟨(y:ℤ)-x,?_⟩
  linear_combination h₂-h₁

/-- The PLUS factor of the denominator at a balanced half-turn must divide a
quantity depending on the internal common run and the size of the exponent
transfer. The entire external common run cancels. -/
theorem transfer_divisibility (a b t : ℕ) (G F : List ℕ) (ha : 0<a)
    (hd : 0<cycleDenominator (half (a+t) b G F ++ half a (b+t) G F))
    (hi : (cycleRoot (half (a+t) b G F ++ half a (b+t) G F)).den=1) :
    (2^(half (a+t) b G F).sum+3^(half (a+t) b G F).length) ∣
      (2^t-1)*wordNumerator (G++[1]) := by
  let u := half (a+t) b G F
  let v := half a (b+t) G F
  obtain ⟨y,hxy,hyx⟩ := ValleyBlocks.split (u:=u) (v:=v) (affineWord_of_integral_root hd hi)
  have hs : u.sum=v.sum := by dsimp [u,v]; rw [hsum,hsum]; omega
  have hl : u.length=v.length := by dsimp [u,v]; rw [hlen,hlen]
  have hh := divisibility_of_balanced_path hxy hyx hs hl
  have H := residue a b t G F
  have ht : (0:ℕ)<2^t := by positivity
  have hr : (wordNumerator u:ℤ)-wordNumerator v =
      ((2^a*3^F.length)*((2^t-1)*wordNumerator (G++[1])):ℕ) := by
    have hr' : (wordNumerator u:ℤ) = ((wordNumerator v + (2^a*3^F.length)*((2^t-1)*wordNumerator (G++[1])):ℕ):ℤ) := by exact_mod_cast H
    push_cast at hr' ⊢
    linarith only [hr']
  rw [hr] at hh
  let D := 2^u.sum+3^u.length
  have hnat : D∣(2^a*3^F.length)*((2^t-1)*wordNumerator (G++[1])) := by
    dsimp [D]; exact_mod_cast hh
  have h23 : Nat.Coprime (2^u.sum) (3^u.length) :=
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3))
  have h2u : Nat.Coprime D (2^u.sum) := Nat.coprime_self_add_left.mpr h23.symm
  have h3u : Nat.Coprime D (3^u.length) := Nat.coprime_add_self_left.mpr h23
  have h2 : Nat.Coprime D 2 := h2u.of_dvd_right (dvd_pow_self _ (by dsimp [u]; rw [hsum]; omega))
  have h3 : Nat.Coprime D 3 := h3u.of_dvd_right (dvd_pow_self _ (by dsimp [u]; rw [hlen]; omega))
  exact (h2.pow_right a |>.mul_right (h3.pow_right F.length)).dvd_of_dvd_mul_left hnat

private theorem le_sum_of_positive (G : List ℕ) (hp : ∀ a ∈ G, 0<a) : G.length≤G.sum := by
  induction G with
  | nil => simp
  | cons a G ih =>
    have := hp a (by simp)
    have hh := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    simp only [List.sum_cons,List.length_cons]; omega

/-- At an actual nonzero balanced transfer the common run between gaining and
returning the exponent mass occupies more than sixty-two percent of a half-period.
In particular balanced transfers a quarter-period apart cannot occur. -/
theorem internal_run_long (a b t : ℕ) (G F : List ℕ) (ha : 0<a) (hb : 0<b) (ht : 0<t)
    (hG : ∀ c ∈ G, 0<c) (hF : ∀ c ∈ F, 0<c)
    (hd : 0<cycleDenominator (half (a+t) b G F ++ half a (b+t) G F))
    (hi : (cycleRoot (half (a+t) b G F ++ half a (b+t) G F)).den=1) :
    31*(half (a+t) b G F).length < 50*G.length := by
  let u := half (a+t) b G F
  let v := half a (b+t) G F
  let w := u++v
  let A := u.sum
  let l := u.length
  have huv : u≠v := by
    intro hh
    have hh' := congrArg (List.headD · 0) hh
    simp [u,v,half] at hh'
    omega
  have hw : ∀ c ∈ w, 0<c := by
    intro c hc
    simp [w,u,v,half] at hc
    grind
  have hne : cycleRoot w≠1 := by
    intro h
    have he := MerleArc.replicate_of_root_one hw hd hi h
    have hr : w.rotate l = w := by
      conv_lhs => rw [he,List.rotate_replicate]
      exact he.symm
    have hl : v.length=u.length := by dsimp [u,v]; rw [hlen,hlen]
    change (u++v).rotate u.length = u++v at hr
    rw [List.rotate_append_length_eq] at hr
    have hh := congrArg (List.take u.length) hr
    rw [List.take_append_of_le_length (by omega : u.length≤v.length), List.take_append_of_le_length (by omega : u.length≤u.length), ←hl, List.take_length] at hh
    exact huv (by simpa [hl] using hh.symm)
  have hlenW : w.length=l+l := by dsimp [w,l,u,v]; simp only [List.length_append,hlen]
  have hsum' : w.sum=A+A := by dsimp [w,A,u,v]; simp only [List.sum_append,hsum]; omega
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w hw hd hi hne
  have hsl := SuccessorPacking.nontrivial_sum_ratio w hw hd hi hne
  rw [hlenW] at hk hsl
  rw [hsum'] at hsl
  have hdiv := transfer_divisibility a b t G F ha hd hi
  have hprod : 0 < (2^t-1)*wordNumerator (G++[1]) := by
    have htwo : (2:ℕ)^0<2^t := Nat.pow_lt_pow_right (by decide : 1<2) ht
    exact Nat.mul_pos (by simp only [pow_zero] at htwo; omega) (wordNumerator_pos (by simp))
  have hlow : 3^l ≤ (2^t-1)*wordNumerator (G++[1]) :=
    (Nat.le_add_left _ _).trans (Nat.le_of_dvd hprod hdiv)
  have hn := wordNumerator_lt_pow_excess (G++[1]) (by simp; grind)
  have hsumG := le_sum_of_positive G hG
  have hsumF := le_sum_of_positive F hF
  have hA : A=a+t+b+G.sum+F.sum := hsum _ _ _ _
  have hl : l=G.length+F.length+2 := hlen _ _ _ _
  have he : t+(G++[1]).sum-(G++[1]).length ≤ A-l := by simp only [List.sum_append,List.length_append,List.length_singleton,List.sum_singleton]; omega
  have hhi : (2^t-1)*wordNumerator (G++[1]) ≤ 2^(A-l)*3^(G.length+1) := by
    calc
      _ ≤ 2^t*(2^((G++[1]).sum-(G++[1]).length)*3^(G++[1]).length) :=
        Nat.mul_le_mul (Nat.sub_le ..) hn.le
      _ = 2^(t+((G++[1]).sum-(G++[1]).length))*3^(G.length+1) := by
        rw [←Nat.mul_assoc,←pow_add]; simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by
        simp only [List.sum_append,List.length_append,List.length_singleton,List.sum_singleton] at he ⊢; omega))
  by_contra! hshort
  change 50*G.length ≤ 31*l at hshort
  have hcost : 7*(A-l) + 11*(G.length+1) < 11*l := by omega
  have h3 : 2^(7*(A-l)) < (3^(l-(G.length+1)))^7 := by
    let n := l-(G.length+1)
    have hbits : 7*(A-l)<11*n := by dsimp [n]; omega
    calc
      _ < 2^(11*n) := Nat.pow_lt_pow_right (by decide) hbits
      _ = (2^11)^n := by rw [pow_mul]
      _ ≤ (3^7)^n := Nat.pow_le_pow_left (by decide) _
      _ = (3^n)^7 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have hstrict : 2^(A-l) < 3^(l-(G.length+1)) := by
    rw [Nat.mul_comm, pow_mul] at h3
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 7)) h3
  have hfinal := Nat.mul_lt_mul_of_pos_right hstrict (show 0<3^(G.length+1) by positivity)
  rw [←pow_add,Nat.sub_add_cancel (by omega)] at hfinal
  omega

end CollatzConjecture.HalfTurnTransfer

namespace CollatzConjecture.HalfTurnGeometry

open HalfTurnTransfer TwoMismatchArc Finset

def full (a b t : ℕ) (G F : List ℕ) := half (a+t) b G F ++ half a (b+t) G F

def len (G F : List ℕ) := G.length+F.length+2

@[simp] theorem half_length (a b : ℕ) (G F : List ℕ) : (half a b G F).length=len G F := by simp [half,len]; omega
@[simp] theorem full_length (a b t : ℕ) (G F : List ℕ) : (full a b t G F).length=len G F+len G F := by simp [full]

theorem rotate_half (a b c d : ℕ) (G F : List ℕ) :
    (half a b G F ++ half c d G F).rotate (len G F) = half c d G F ++ half a b G F := by
  simpa only [half_length] using List.rotate_append_length_eq (half a b G F) (half c d G F)

private theorem matched (a b c d : ℕ) (G F : List ℕ) :
    ((half a b G F ++ half c d G F).rotate 1).take G.length=G := by
  simp [half,List.append_assoc]

theorem matched_G (a b t : ℕ) (G F : List ℕ) :
    ((full a b t G F).rotate 1).take G.length = ((full a b t G F).rotate (len G F+1)).take G.length := by
  rw [full,← List.rotate_rotate _ (len G F) 1,rotate_half,matched,matched]

/-- A cut after both exceptional entries splits off half-windows of the same total. -/
private theorem window_eq (a b c d : ℕ) (G F : List ℕ) (r : ℕ) (hr : r<len G F)
    (hab : a+b=c+d) (hcut : r=0 ∨ G.length+2≤r) :
    let W := half a b G F ++ half c d G F
    ((W.rotate r).take (len G F)).sum=((W.rotate r).drop (len G F)).sum := by
  dsimp only
  rcases hcut with rfl | hr'
  · rw [List.rotate_zero,← half_length a b G F,List.take_left,List.drop_left]
    simp [half]; omega
  · let A := a :: (G++[b])
    let B := c :: (G++[d])
    let z := r-(G.length+2)
    let C := F.take z
    let D := F.drop z
    have hf : C++D=F := List.take_append_drop ..
    have haL : A.length=G.length+2 := by simp [A]
    have hbL : B.length=G.length+2 := by simp [B]
    have hz : z≤F.length := by dsimp [z,len] at *; omega
    have hc : C.length=z := by simp [C,Nat.min_eq_left hz]
    have hsum := congrArg List.length hf
    simp only [List.length_append] at hsum
    have hl : (A++C).length=r := by simp only [List.length_append,haL,hc,z]; omega
    have hmid : (D++B++C).length=len G F := by simp only [List.length_append,hbL,len]; omega
    have hleft : half a b G F=A++(C++D) := by simp [half,A,hf]
    have hright : half c d G F=B++(C++D) := by simp [half,B,hf]
    have he : half a b G F ++ half c d G F = (A++C)++((D++B++C)++D) := by rw [hleft,hright]; simp [List.append_assoc]
    rw [←hl,he,List.rotate_append_length_eq,List.append_assoc,←hmid,List.take_left,List.drop_left]
    simp [A,B]; omega

/-- At every possible minimum clock, either the half windows are balanced or
both matched-G endpoints are reached within one half period plus |G| clocks. -/
theorem min_clock (a b t : ℕ) (G F : List ℕ) (m : ℕ) (hm : m<(full a b t G F).length) :
    let W := full a b t G F
    let l := len G F
    ((W.rotate m).take l).sum=((W.rotate m).drop l).sum ∨
      ∃ T U : ℕ, T≤l+G.length ∧ U≤l+G.length ∧ W.rotate (m+T)=W.rotate (G.length+1) ∧
        W.rotate (m+U)=W.rotate (l+(G.length+1)) := by
  dsimp only
  let W := full a b t G F
  let l := len G F
  let J := G.length+1
  change m<W.length at hm
  have hw : W.length=l+l := full_length ..
  have hbase : W.rotate l=half a (b+t) G F ++ half (a+t) b G F := rotate_half ..
  by_cases h : m<l
  · by_cases hcut : m=0 ∨ G.length+2≤ m
    · exact Or.inl (window_eq _ _ _ _ _ _ _ h (by omega) hcut)
    · right
      refine ⟨J-m,l+J-m,by dsimp [J]; omega,by dsimp [J]; omega,?_,?_⟩
      · exact congrArg W.rotate (show m+(J-m)=J by dsimp [J]; omega)
      · exact congrArg W.rotate (show m+(l+J-m)=l+J by dsimp [J]; omega)
  · let r := m-l
    have hr : r<l := by dsimp [r]; omega
    have he : m=l+r := by dsimp [r]; omega
    by_cases hcut : r=0 ∨ G.length+2≤r
    · left
      change ((W.rotate m).take l).sum=((W.rotate m).drop l).sum
      rw [he,←List.rotate_rotate,hbase]
      exact window_eq _ _ _ _ _ _ _ hr (by omega) hcut
    · right
      refine ⟨l+J-r,J-r,by dsimp [J]; omega,by dsimp [J]; omega,?_,?_⟩
      · change W.rotate (m+(l+J-r))=W.rotate J
        rw [show m+(l+J-r)=W.length+J by dsimp [J] at *; omega,←List.rotate_rotate,List.rotate_length]
      · exact congrArg W.rotate (show m+(J-r)=l+J by dsimp [J]; omega)

private theorem eq_other (a b c d : ℕ) (G F : List ℕ) (j : ℕ) (h0 : j≠0) (h1 : j≠G.length+1) :
    (half a b G F)[j]? = (half c d G F)[j]? := by
  cases j with
  | zero => contradiction
  | succ j =>
    simp only [half,List.getElem?_cons_succ]
    by_cases hj : j<G.length
    · rw [List.getElem?_append_left hj,List.getElem?_append_left hj]
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      obtain ⟨n,hn⟩ : ∃n, j-G.length=n+1 := ⟨j-G.length-1,by omega⟩
      rw [hn,List.getElem?_cons_succ,List.getElem?_cons_succ]

/-- The half-turn has at most four different letters, at every simultaneous cut. -/
theorem hamming_le_four (a b t : ℕ) (G F : List ℕ) (m : ℕ) :
    (mismatches (full a b t G F) m (m+len G F)).card ≤ 4 := by
  let l := len G F
  let W := full a b t G F
  let J := G.length+1
  have hrot := SelfShiftInvariance.mismatch_card_rotate W 0 l m
  have h0 : (mismatches W 0 l) ⊆ ({0,J,l,l+J} : Finset ℕ) := by
    intro j hj
    by_contra hh
    simp only [mem_insert,mem_singleton,not_or] at hh
    obtain ⟨h0,h1,h2,h3⟩ := hh
    obtain ⟨_,he⟩ := mem_filter.mp hj
    rw [List.rotate_zero] at he
    change (full a b t G F)[j]? ≠ (W.rotate l)[j]? at he
    rw [full,show W.rotate l = half a (b+t) G F ++ half (a+t) b G F from rotate_half ..] at he
    by_cases h : j<l
    · apply he
      rw [List.getElem?_append_left (by simpa only [half_length] using h),List.getElem?_append_left (by simpa only [half_length] using h)]
      exact eq_other _ _ _ _ _ _ _ h0 h1
    · apply he
      rw [List.getElem?_append_right (by simp only [half_length]; omega),List.getElem?_append_right (by simp only [half_length]; omega)]
      simp only [half_length]
      exact eq_other _ _ _ _ _ _ _ (by change j-l≠0; omega) (by change j-l≠J; omega)
  have hc := Finset.card_le_card h0
  have h₁ := Finset.card_insert_le 0 ({J,l,l+J} : Finset ℕ)
  have h₂ := Finset.card_insert_le J ({l,l+J} : Finset ℕ)
  have h₃ := Finset.card_insert_le l ({l+J} : Finset ℕ)
  rw [Finset.card_singleton] at h₃
  change (mismatches W m (m+l)).card ≤ 4
  simp only [Nat.zero_add] at hrot
  rw [Nat.add_comm m l,hrot]
  omega

end CollatzConjecture.HalfTurnGeometry

namespace CollatzConjecture.HalfTurnTransfer

open BinaryAlphabet PrimitiveCycleReduction TwoMismatchArc ShiftMismatchScan Finset

/-- The actual minimum cannot see equal exponent sums in its two halves
when these halves differ at only four paired clocks. -/
theorem minimum_not_balanced (w : List ℕ) (l : ℕ) (m : Fin w.length)
    (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w ≠ 1) (hdiff : w.rotate m.val ≠ w.rotate (m.val+l))
    (hf : ∀ j, phaseHeight w m ≤ phaseHeight w j)
    (hk : w.length=2*l) (h4 : (mismatches w m.val (m.val+l)).card≤4)
    (hs : ((w.rotate m.val).take l).sum = ((w.rotate m.val).drop l).sum) : False := by
  let x := cycleValue (w.rotate m.val)
  let y := cycleValue (w.rotate (m.val+l))
  have hx : 0<(x:ℝ) := by
    exact_mod_cast cycleValue_pos (by rwa [cycleDenominator_list_rotate] : 0<cycleDenominator (w.rotate m.val))
      ((cycleRoot_den_list_rotate w m.val hd).trans hi)
  have hy : 0<(y:ℝ) := by
    exact_mod_cast cycleValue_pos (by rwa [cycleDenominator_list_rotate] : 0<cycleDenominator (w.rotate (m.val+l)))
      ((cycleRoot_den_list_rotate w (m.val+l) hd).trans hi)
  have hm := CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne m
  have hsmall := phase_floor_231 w ha hd hi hne hm hf
  rw [phaseHeight_eq_cycleValue_rotate w hd hi] at hsmall
  change Real.log ((x:ℝ)+1) ≤ (w.length:ℝ)/231+1/1000000 at hsmall
  have hk' := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hkR : (3631:ℝ)≤w.length := by exact_mod_cast hk'
  have hsum : ((w.rotate m.val).take l).sum + ((w.rotate m.val).drop l).sum = w.sum := by
    rw [←List.sum_append,List.take_append_drop,(List.rotate_perm w m.val).sum_eq]
  rw [←hs] at hsum
  have hsum' : (((w.rotate m.val).take l).sum:ℝ)+((w.rotate m.val).take l).sum=w.sum := by exact_mod_cast hsum
  have hlR : (w.length:ℝ)=2*l := by exact_mod_cast hk
  have hpre := ShiftLogRatio.prefix_log_bounds w m.val l hd hi (by omega)
  let D := (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3
  have hrel : |Real.log (y:ℝ) - Real.log (x:ℝ)| ≤ D/2 := by
    apply abs_le.mpr
    have hsplit : (l:ℝ)*Real.log 3 - (((w.rotate m.val).take l).sum:ℝ)*Real.log 2 = -(D/2) := by
      dsimp [D]; rw [←hsum',hlR]; ring
    rw [hsplit] at hpre
    exact ⟨by linarith only [hpre.1], by change _ ≤ D/2; change - (D/2) ≤ _ ∧ _ ≤ -(D/2)+D at hpre; linarith only [hpre.2]⟩
  have hshift := ShiftPairHeight.log_add_one_increment_le hx hy hrel
  have hdef : D ≤ (w.length:ℝ)/3000000 := by
    have hrec := CycleShapeSparsity.defect_lt_reciprocal_sum w hd hi
    have hfloor' (j : Fin w.length) : (1000000:ℝ) ≤ phaseHeight w j := by
      exact_mod_cast (hm.le.trans (hf j))
    have hrec' : ∑ j : Fin w.length, (phaseHeight w j:ℝ)⁻¹ ≤ ∑ _j : Fin w.length, (1000000:ℝ)⁻¹ := by
      apply sum_le_sum
      intro j _
      exact inv_anti₀ (by norm_num) (hfloor' j)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hrec'
    change (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 ≤ _
    linarith only [hrec,hrec']
  have hmax : Real.log ((max x y:ℕ)+1:ℝ) ≤ (w.length:ℝ)/231+1/1000000+(w.length:ℝ)/6000000 := by
    rcases le_total x y with h|h
    · rw [max_eq_right h]; linarith only [hshift,hsmall,hdef]
    · rw [max_eq_left h]; linarith only [hsmall,hkR]
  have hh := low_pair_scan w m.val (m.val+l) ha hd hi hdiff
  change (w.length:ℝ) ≤ (Real.log 3 / Real.log 2)^((mismatches w m.val (m.val+l)).card+1) *
    (8*(Real.log ((max x y:ℕ)+1:ℝ)+1)) at hh
  have ha₁ : (0:ℝ)≤Real.log 3 / Real.log 2 := by positivity
  have ha₂ : Real.log 3 / Real.log 2 ≤ (8/5:ℝ) := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    linarith [Real.log_three_lt_d9,Real.log_two_gt_d9]
  have hpow : (Real.log 3/Real.log 2)^((mismatches w m.val (m.val+l)).card+1) ≤ (8/5:ℝ)^5 :=
    (pow_le_pow_left₀ ha₁ ha₂ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hmn : 0 ≤ Real.log ((max x y:ℕ)+1:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ max x y + 1 by omega))
  have hh' := hh.trans (mul_le_mul hpow (by nlinarith only [hmax] :
    8*(Real.log ((max x y:ℕ)+1:ℝ)+1) ≤ 8*((w.length:ℝ)/231+1/1000000+(w.length:ℝ)/6000000+1))
    (by linarith) (by norm_num))
  linarith only [hh',hkR]

end CollatzConjecture.HalfTurnTransfer

namespace CollatzConjecture.HalfTurnExtraction
open Finset TwoMismatchArc HalfTurnTransfer
variable {α : Type*} [DecidableEq α]

-- The elementary list lemmas follow the project's ThreeMismatchExtraction.
private def dist : List α → List α → ℕ
  | a::u,b::v => (if a=b then 0 else 1) + dist u v
  | _,_ => 0

private theorem dist_eq_sum (u v : List α) (h : u.length = v.length) :
    dist u v = ∑ r ∈ range u.length, (if u[r]? = v[r]? then (0:ℕ) else 1) := by
  induction u generalizing v with
  | nil => cases v <;> simp [dist]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [List.length_cons, Finset.sum_range_succ',dist,ih v h]
      simp [Nat.add_comm]

private theorem dist_rotations (w : List α) (i j : ℕ) :
    dist (w.rotate i) (w.rotate j) = (mismatches w i j).card := by
  rw [dist_eq_sum _ _ (by simp), List.length_rotate]
  unfold mismatches
  simpa only [Nat.cast_id, ite_not] using
    (Finset.sum_boole (R:=ℕ) (fun r => (w.rotate i)[r]? ≠ (w.rotate j)[r]?) (range w.length))

private theorem eq_of_no_mismatches (u v : List α) (h : u.length = v.length)
    (h0 : dist u v = 0) : u = v := by
  induction u generalizing v with
  | nil => simpa using (List.length_eq_zero_iff.mp (by simpa using h.symm : v.length = 0)).symm
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [dist, Nat.add_eq_zero_iff] at h0
      have hab : a=b := by by_contra hh; simp [hh] at h0
      subst b
      rw [ih v (by simpa using h) h0.2]

private theorem cut_at_mismatch (u v : List α) (h : u.length = v.length)
    (hpos : 0 < dist u v) :
    ∃ p : List α, ∃ a b : α, ∃ s t : List α,
      u = p ++ a :: s ∧ v = p ++ b :: t ∧ a ≠ b ∧ s.length = t.length ∧
      dist u v = 1 + dist s t := by
  induction u generalizing v with
  | nil => cases v <;> simp [dist] at hpos
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have hh : u.length=v.length := by simpa using h
      by_cases hab : a=b
      · subst b
        obtain ⟨p,a',b',s,t,hu,hv,hab,hst,hd⟩ := ih v hh (by simpa [dist] using hpos)
        exact ⟨a::p,a',b',s,t,by simp [hu],by simp [hv],hab,hst,by simpa [dist] using hd⟩
      · exact ⟨[],a,b,u,v,rfl,rfl,hab,hh,by simp [dist,hab]⟩

private theorem dist_append (u v U V : List α) (hl : u.length=v.length) :
    dist (u++U) (v++V) = dist u v + dist U V := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [dist]
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      simp only [List.cons_append,dist,ih v (by simpa using hl),Nat.add_assoc]

private theorem dist_swap (u v : List α) : dist v u = dist u v := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v => by_cases hab : a=b <;> simp_all [dist,eq_comm]

private theorem splice (P G Q : List ℕ) (a b c d : ℕ) :
    ((P++half a b G Q)++(P++half c d G Q)).rotate P.length =
    half a b G (Q++P) ++ half c d G (Q++P) := by
  rw [List.append_assoc, List.rotate_append_length_eq]
  simp [half,List.append_assoc]

/-- A balanced half-turn with exactly four disagreements changes only two
entries per half. Their changes are equal in magnitude and opposite in sign. -/
theorem _root_.CollatzConjecture.HalfTurnTransfer.balanced_h4_transfer (w : List ℕ) (l : ℕ)
    (hlen : w.length=2*l) (hbal : (w.take l).sum=(w.drop l).sum)
    (h4 : (mismatches w 0 l).card=4) :
    ∃ (i a b t : ℕ) (G F : List ℕ), 0<t ∧
      w.rotate i = half (a+t) b G F ++ half a (b+t) G F := by
  let u := w.take l
  let v := w.drop l
  have hu : u.length=l := by simp [u,hlen,Nat.min_eq_left (show l≤2*l by omega)]
  have hv : v.length=l := by dsimp [v]; rw [List.length_drop,hlen]; omega
  have he : w=u++v := (List.take_append_drop ..).symm
  have hr : w.rotate l=v++u := by rw [he,←hu,List.rotate_append_length_eq]
  have hh := (dist_rotations w 0 l).trans h4
  rw [List.rotate_zero,hr,he,dist_append _ _ _ _ (hu.trans hv.symm),dist_swap u v] at hh
  have d2 : dist u v = 2 := by omega
  obtain ⟨P,a,c,z,z',huz,hvz,hac,hzlen,hdz⟩ := cut_at_mismatch u v (hu.trans hv.symm) (by omega)
  obtain ⟨G,b,d,Q,Q',hz,hz',_,hQlen,hdQ⟩ := cut_at_mismatch z z' hzlen (by omega)
  have hQQ := eq_of_no_mismatches Q Q' hQlen (by omega)
  subst Q'
  have heU : u = P++half a b G Q := by rw [huz,hz]; rfl
  have heV : v = P++half c d G Q := by rw [hvz,hz']; rfl
  have hsum : a+b=c+d := by
    change u.sum=v.sum at hbal
    rw [heU,heV] at hbal
    simp only [half,List.sum_append,List.sum_cons] at hbal
    omega
  by_cases hc : c<a
  · refine ⟨P.length,c,b,a-c,G,Q++P,by omega,?_⟩
    rw [show c+(a-c)=a by omega,show b+(a-c)=d by omega,he,heU,heV]
    exact splice P G Q a b c d
  · refine ⟨l+P.length,a,d,c-a,G,Q++P,by omega,?_⟩
    rw [show a+(c-a)=c by omega,show d+(c-a)=b by omega,←List.rotate_rotate,hr,heV,heU]
    exact splice P G Q c d a b

end CollatzConjecture.HalfTurnExtraction

namespace CollatzConjecture.HalfTurnTransfer

open BinaryAlphabet PrimitiveCycleReduction HalfTurnGeometry ThreeGapEndpoint ThreeGapObstruction Finset

/-- The two complementary equal-sum halves of a positive nontrivial integral
cycle cannot be obtained by transferring t>0 units of exponent between just
two clocks. The common runs, transferred exponent and cycle length are
unrestricted. -/
theorem balanced_transfer_impossible (a b t : ℕ) (G F : List ℕ) (ha : 0<a) (hb : 0<b) (ht : 0<t)
    (hG : ∀ c ∈ G, 0<c) (hF : ∀ c ∈ F, 0<c)
    (hd : 0<cycleDenominator (half (a+t) b G F ++ half a (b+t) G F))
    (hi : (cycleRoot (half (a+t) b G F ++ half a (b+t) G F)).den=1) : False := by
  classical
  let w := full a b t G F
  let l := len G F
  have hl : (half (a+t) b G F).length=l := by simp [half,l,len]; omega
  have hlen : w.length=2*l := by simp [w,full,l,len,half]; omega
  have hlong := internal_run_long a b t G F ha hb ht hG hF hd hi
  rw [hl] at hlong
  have hpos : ∀ c ∈ w, 0<c := by intro c hc; simp [w,full,half] at hc; grind
  have hd0 : w ≠ w.rotate l := by
    dsimp [w,l]
    rw [full,rotate_half]
    intro he
    have hh := congrArg (List.headD · 0) he
    simp [half] at hh
    omega
  have hdiff (i : ℕ) : w.rotate i ≠ w.rotate (i+l) := by
    intro h
    have hh : w.rotate i = (w.rotate l).rotate i := by simpa [List.rotate_rotate,Nat.add_comm l i] using h
    exact hd0 (List.rotate_eq_rotate.mp hh)
  have hn : cycleRoot w≠1 := by
    intro he
    have hrep := MerleArc.replicate_of_root_one hpos hd hi he
    apply hd0
    conv_rhs => rw [hrep,List.rotate_replicate]
    exact hrep
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w hpos hd hi hn
  let zero' : Fin w.length := ⟨0,by omega⟩
  obtain ⟨m,_,hm⟩ := (univ : Finset (Fin w.length)).exists_min_image (phaseHeight w) ⟨zero',mem_univ _⟩
  have hfloor (j : Fin w.length) := hm j (mem_univ _)
  rcases min_clock a b t G F m.val m.isLt with hbal | ⟨T,U,hT,hU,hTr,hUr⟩
  · exact minimum_not_balanced w l m hpos hd hi hn (hdiff m.val) hfloor hlen
      (hamming_le_four a b t G F m.val) hbal
  · have hmatch := matched_G a b t G F
    have hGlen : G.length ≤ w.length := by dsimp [w,full,half]; simp; omega
    have hsep := matching_endpoint_bound w 1 (l+1) G.length hpos hd hi hGlen hmatch
      (by simpa [Nat.add_comm 1 l] using hdiff 1)
    rw [Nat.add_comm 1 G.length, Nat.add_assoc l 1 G.length, Nat.add_comm 1 G.length] at hsep
    let M := phaseHeight w m
    have hM : M=cycleValue (w.rotate m.val) := phaseHeight_eq_cycleValue_rotate w hd hi m
    have hfloorlog := actual_floor w hpos hd hi hn (phaseHeight_pos w hd m) hfloor
    change 200*Real.log ((M:ℝ)+1) ≤ (w.length:ℝ)*Real.log 3 at hfloorlog
    have hb (n : ℕ) (hn' : n ≤ l+G.length) :
        (cycleValue (w.rotate (m.val+n)):ℝ) ≤ (3/2:ℝ)^(l+G.length)*((M:ℝ)+1) := by
      have h := growth_from_phase w hpos hd hi m.val n
      rw [← hM] at h
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn') (by positivity))
    have hL := hb T hT
    have hR := hb U hU
    change w.rotate (m.val+T) = w.rotate (G.length+1) at hTr
    change w.rotate (m.val+U) = w.rotate (l+(G.length+1)) at hUr
    rw [hTr] at hL
    rw [hUr] at hR
    have hsepR : (3:ℝ)^G.length ≤ max (cycleValue (w.rotate (G.length+1)):ℝ)
        (cycleValue (w.rotate (l+(G.length+1))):ℝ) := by exact_mod_cast hsep
    have hlog := Real.log_le_log (by positivity) (hsepR.trans (max_le hL hR))
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlog
    have hsl := mul_le_mul_of_nonneg_left ascent_slope (Nat.cast_nonneg (l+G.length) : (0:ℝ)≤_)
    have hkc : (w.length:ℝ) = 2*l := by exact_mod_cast hlen
    rw [hkc] at hfloorlog
    push_cast at hlog hsl
    have hnum : (200*(G.length:ℝ))*Real.log 3 ≤ (76*(l:ℝ)+74*(G.length:ℝ))*Real.log 3 := by
      linarith only [hlog,hsl,hfloorlog]
    have hnarrow : 200*G.length ≤ 76*l+74*G.length := by
      exact_mod_cast le_of_mul_le_mul_right hnum (Real.log_pos (by norm_num : (1:ℝ)<3))
    omega

end CollatzConjecture.HalfTurnTransfer

namespace CollatzConjecture.HalfTurnTransfer

open TwoMismatchArc

/-- For an actual positive integral Collatz word, a balanced split into two
halves of equal length cannot differ in exactly two corresponding letters
(four mismatches in the circular comparison). -/
theorem balanced_half_turn_ne_four (w : List ℕ) (l : ℕ)
    (ha : ∀ c ∈ w, 0<c) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hlen : w.length=2*l) (hbal : (w.take l).sum=(w.drop l).sum) :
    (mismatches w 0 l).card ≠ 4 := by
  intro hh
  obtain ⟨i,a,b,t,G,F,ht,hshape⟩ := balanced_h4_transfer w l hlen hbal hh
  let v := half (a+t) b G F ++ half a (b+t) G F
  change w.rotate i = v at hshape
  have hv : ∀ c ∈ v, 0<c := by
    intro c hc
    apply ha c
    exact List.mem_rotate.mp (hshape.symm ▸ hc)
  have hdv : 0<cycleDenominator v := by rw [←hshape,cycleDenominator_list_rotate]; exact hd
  have hiv : (cycleRoot v).den=1 := by rw [←hshape,cycleRoot_den_list_rotate w i hd,hi]
  apply balanced_transfer_impossible a b t G F (hv a (by simp [v,half])) (hv b (by simp [v,half])) ht
    (fun c hc => hv c (by simp [v,half,hc])) (fun c hc => hv c (by simp [v,half,hc])) hdv hiv

/-- Any clock may be chosen as the beginning of the tested half. -/
theorem any_balanced_half_turn_ne_four (w : List ℕ) (l m : ℕ)
    (ha : ∀ c ∈ w, 0<c) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hlen : w.length=2*l)
    (hbal : ((w.rotate m).take l).sum=((w.rotate m).drop l).sum) :
    (mismatches w m (m+l)).card ≠ 4 := by
  have h := balanced_half_turn_ne_four (w.rotate m) l
    (fun c hc => ha c (List.mem_rotate.mp hc))
    (by rwa [cycleDenominator_list_rotate]) ((cycleRoot_den_list_rotate w m hd).trans hi)
    (by simpa using hlen) hbal
  simpa [mismatches,List.rotate_rotate] using h

end CollatzConjecture.HalfTurnTransfer

namespace CollatzConjecture.HalfTurnTransfer

open TwoMismatchArc

/-- Four mismatches at the half-period exclude a balanced exponent sum at
every time origin. Equivalently, existence of one balanced cut excludes four
mismatches throughout the orbit. -/
theorem four_half_turn_no_balanced_cut (w : List ℕ) (l : ℕ)
    (ha : ∀ c ∈ w, 0<c) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hlen : w.length=2*l) (h4 : (mismatches w 0 l).card=4) :
    ¬ ∃ m : ℕ, ((w.rotate m).take l).sum=((w.rotate m).drop l).sum := by
  rintro ⟨m,hbal⟩
  have hh := SelfShiftInvariance.mismatch_card_rotate w 0 l m
  rw [Nat.zero_add,Nat.add_comm l m,h4] at hh
  exact any_balanced_half_turn_ne_four w l m ha hd hi hlen hbal hh

end CollatzConjecture.HalfTurnTransfer
