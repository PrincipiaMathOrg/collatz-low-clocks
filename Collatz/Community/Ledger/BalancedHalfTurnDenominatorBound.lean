import Collatz.Community.Ledger.BalancedHalfTurnExclusion
import Collatz.Community.Ledger.IntegralCycleObstructions

/-!
# Exponential rational denominators for balanced four-mismatch half-turns

A positive valuation word of even length k, whose half-turn differs at exactly
four positions, has reduced root denominator q with 2^k < q^5000 whenever
some cyclic cut has equal exponent sums in its two halves.

This extends the project-native short-internal-run denominator bound to every
internal-run length. The new step is a drift-free bound on every homogeneous
suffix ending at the common-run endpoints, followed by the affine forcing sum.

The integral equal-amplitude exclusion has antecedents in Santiago Armstrong's
public Collatz research repository, equal-amplitude-half-defect-exclusion,
revision d99505da4bc51849169cce0a7a46f0fce302afd0. No literature priority is claimed.
https://github.com/stgoa/collatz/tree/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/equal-amplitude-half-defect-exclusion

The all-period minimum estimate is reused from IntegralCycleObstructions.
Its analytic input replays Eric Merle's CC BY 4.0 two-logarithm formalization.
The hypotheses and existing source credits are preserved by importing those
accepted modules.
-/

namespace CollatzConjecture.HalfTurnTransfer

open HalfTurnGeometry

private theorem denominator_dvd (w : List ℕ) (hd : 0<cycleDenominator w) :
    cycleDenominatorNat w ∣ (cycleRoot w).den*wordNumerator w := by
  let D := cycleDenominatorNat w
  let N := wordNumerator w
  let g := Nat.gcd D N
  obtain ⟨n,hn⟩ : g∣N := Nat.gcd_dvd_right D N
  have hg : g*(cycleRoot w).den=D := by
    rw [cycleRoot_den w hd]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  refine ⟨n,?_⟩
  change (cycleRoot w).den*N=D*n
  rw [hn,←hg]; ring

/-- In lowest terms, the plus factor divides a single internal common-run
numerator times the reduced cycle denominator. -/
theorem rational_transfer_divisibility (a b t : ℕ) (G F : List ℕ) (ha : 0<a)
    (hd : 0<cycleDenominator (full a b t G F)) :
    (2^(half (a+t) b G F).sum+3^(len G F)) ∣
      (cycleRoot (full a b t G F)).den*((2^t-1)*wordNumerator (G++[1])) := by
  let u := half (a+t) b G F
  let v := half a (b+t) G F
  let W := full a b t G F
  let A := u.sum
  let l := len G F
  let D := 2^A+3^l
  let q := (cycleRoot W).den
  have hu : u.length=l := half_length _ _ _ _
  have hv : v.length=l := half_length _ _ _ _
  have hs : v.sum=A := by simp [A,v,u,half]; omega
  have H := cycleDenominatorNat_add W hd
  change cycleDenominatorNat W+3^(u++v).length=2^(u++v).sum at H
  rw [List.length_append,List.sum_append,hu,hv,hs] at H
  change cycleDenominatorNat W+3^(l+l)=2^(A+A) at H
  rw [pow_add,pow_add] at H
  have hle : 3^l≤2^A := by
    by_contra! h
    have hsq := Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0)
    rw [pow_two,pow_two] at hsq
    omega
  have hdiv : D∣cycleDenominatorNat W := by
    refine ⟨2^A-3^l,?_⟩
    dsimp [D]
    have he := Nat.sub_add_cancel hle
    nlinarith only [H,congrArg (·*(2^A+3^l)) he]
  have hbig := hdiv.trans (denominator_dvd W hd)
  have hnum : wordNumerator W=3^l*wordNumerator u+2^A*wordNumerator v := by
    change wordNumerator (u++v)=_
    rw [wordNumerator_append,hv]
  have hdiff := residue a b t G F
  change wordNumerator u=wordNumerator v+_ at hdiff
  let R := (2^t-1)*wordNumerator (G++[1])
  have he : q*wordNumerator W=D*(q*wordNumerator v)+(3^l*(2^a*3^F.length))*(q*R) := by
    rw [hnum,hdiff]; dsimp [D,R]; ring
  change D ∣ q*wordNumerator W at hbig
  rw [he,Nat.dvd_add_right (dvd_mul_right ..)] at hbig
  have h23 : Nat.Coprime (2^A) (3^l) := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  have h2A : Nat.Coprime D (2^A) := Nat.coprime_self_add_left.mpr h23.symm
  have h3l : Nat.Coprime D (3^l) := Nat.coprime_add_self_left.mpr h23
  have h2 : Nat.Coprime D 2 := h2A.of_dvd_right (dvd_pow_self _ (by dsimp [A,u,half]; simp; omega))
  have h3 : Nat.Coprime D 3 := h3l.of_dvd_right (dvd_pow_self _ (by dsimp [l,len]; omega))
  exact (h3l.mul_right ((h2.pow_right a).mul_right (h3.pow_right F.length))).dvd_of_dvd_mul_left hbig

/-- Drift-free denominator tradeoff. The external common run and the actual
exponent sum are absent from the right-hand multiplicative loss. -/
theorem dyadic_denominator_tradeoff (a b t : ℕ) (G F : List ℕ) (ha : 0<a) (hb : 0<b)
    (ht : 0<t) (hG : ∀ c ∈ G, 0<c) (hF : ∀ c ∈ F, 0<c)
    (hd : 0<cycleDenominator (full a b t G F)) :
    2^(len G F) ≤ (cycleRoot (full a b t G F)).den * 3^(G.length+1) := by
  let A := (half (a+t) b G F).sum
  let l := len G F
  let q := (cycleRoot (full a b t G F)).den
  have hdiv := rational_transfer_divisibility a b t G F ha hd
  have h2t : 1 < 2^t := by simpa using Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) ht
  have hp : 0 < q*((2^t-1)*wordNumerator (G++[1])) :=
    Nat.mul_pos (Rat.den_pos _) (Nat.mul_pos (by omega) (wordNumerator_pos (by simp)))
  have hn := wordNumerator_lt_pow_excess (G++[1]) (by simp; grind)
  have hle (L : List ℕ) (h : ∀ c ∈ L, 0<c) : L.length≤L.sum := by
    induction L with
    | nil => simp
    | cons c L ih =>
      have := h c (by simp)
      have hh := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [List.length_cons,List.sum_cons]; omega
  have hsG := hle G hG
  have hsF := hle F hF
  have hex : t+((G++[1]).sum-(G++[1]).length) ≤ A-l := by simp [A,l,half,len]; omega
  have hAl : l≤A := by simp [A,l,half,len]; omega
  have hlow := (Nat.le_add_right (2^A) (3^l)).trans (Nat.le_of_dvd hp hdiv)
  have hupper : (2^t-1)*wordNumerator (G++[1]) ≤ 2^(A-l)*3^(G.length+1) := by
    calc
      _ ≤ 2^t*(2^((G++[1]).sum-(G++[1]).length)*3^(G++[1]).length) := Nat.mul_le_mul (Nat.sub_le ..) hn.le
      _ = 2^(t+((G++[1]).sum-(G++[1]).length))*3^(G.length+1) := by rw [←Nat.mul_assoc,←pow_add]; simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hex)
  have hh := hlow.trans (Nat.mul_le_mul_left q hupper)
  change 2^l ≤ q*3^(G.length+1)
  apply Nat.le_of_mul_le_mul_left (c:=2^(A-l))
  · calc
      2^(A-l)*2^l = 2^A := by rw [←pow_add,Nat.sub_add_cancel hAl]
      _ ≤ q*(2^(A-l)*3^(G.length+1)) := hh
      _ = _ := by ring
  · positivity

/-- Uniform exponential obstruction through 62 percent of a half-period.
The exponential base is independent of the mean exponent and transfer size. -/
theorem short_internal_exponential (a b t : ℕ) (G F : List ℕ) (ha : 0<a) (hb : 0<b)
    (ht : 0<t) (hG : ∀ c ∈ G, 0<c) (hF : ∀ c ∈ F, 0<c)
    (hd : 0<cycleDenominator (full a b t G F)) (hshort : 50*(G.length+1) ≤ 31*len G F) :
    2^((full a b t G F).length) ≤ (cycleRoot (full a b t G F)).den^250 := by
  let l := len G F
  let q := (cycleRoot (full a b t G F)).den
  let j := G.length+1
  have h := Nat.pow_le_pow_left (dyadic_denominator_tradeoff a b t G F ha hb ht hG hF hd) 250
  change (2^l)^250 ≤ (q*3^j)^250 at h
  rw [mul_pow,←pow_mul,←pow_mul] at h
  have hc : 3^(j*250) ≤ 2^(248*l) := calc
    (3:ℕ)^(j*250) = (3^5)^(50*j) := by rw [←pow_mul]; ring_nf
    _ ≤ (2^8)^(50*j) := Nat.pow_le_pow_left (by decide) _
    _ ≤ 2^(248*l) := by
      rw [←pow_mul]; apply Nat.pow_le_pow_right (by decide); dsimp [j,l] at *; omega
  have hh := h.trans (Nat.mul_le_mul_left (q^250) hc)
  have hx : 2^(248*l)*2^(l+l) ≤ 2^(248*l)*(q^250) := by
    rw [←pow_add,show 248*l+(l+l)=l*250 by omega,Nat.mul_comm (2^(248*l))]; exact hh
  simpa [full_length,l,q] using Nat.le_of_mul_le_mul_left hx (by positivity)


end CollatzConjecture.HalfTurnTransfer

namespace CollatzConjecture.BalancedRationalSolSuffix

open HalfTurnTransfer HalfTurnGeometry

private theorem window_eq (a b c d : ℕ) (G F : List ℕ) (r : ℕ) (hr : r<len G F)
    (hab : a+b=c+d) (hcut : r=0 ∨ G.length+2 ≤ r) :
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
    have he : half a b G F ++ half c d G F = (A++C)++((D++B++C)++D) := by
      rw [hleft,hright]; simp [List.append_assoc]
    rw [←hl,he,List.rotate_append_length_eq,List.append_assoc,←hmid,List.take_left,List.drop_left]
    simp [A,B]; omega

/-- A long proper suffix ending at an internal-run endpoint must begin at a
balanced half-period window. All clocks here are actual integer clocks. -/
theorem long_suffix_balanced (a b t : ℕ) (G F : List ℕ) (s n e : ℕ)
    (hs : s<(full a b t G F).length) (hn : n<(full a b t G F).length)
    (he : e=G.length+1 ∨ e=len G F+G.length+1)
    (hend : (s+n)%(full a b t G F).length=e)
    (hlong : len G F+G.length<n) :
    (((full a b t G F).rotate s).take (len G F)).sum =
      (((full a b t G F).rotate s).drop (len G F)).sum := by
  let W := full a b t G F
  let l := len G F
  have hw : W.length=l+l := full_length ..
  change s<W.length at hs
  change n<W.length at hn
  change (s+n)%W.length=e at hend
  change l+G.length<n at hlong
  change e=G.length+1 ∨ e=l+G.length+1 at he
  have hg : G.length+2≤l := by simp [l,len]
  have hbnd : s+n<2*W.length := by omega
  have hh : s+n=e ∨ s+n=e+W.length := by
    by_cases h : s+n<W.length
    · left
      rw [Nat.mod_eq_of_lt h] at hend
      exact hend
    · right
      have h' : s+n-W.length<W.length := by omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt h'] at hend
      omega
  by_cases hsl : s<l
  · have hcut : s=0 ∨ G.length+2 ≤ s := by rcases he with rfl | rfl <;> omega
    exact window_eq _ _ _ _ G F s hsl (by omega) hcut
  · let r:=s-l
    have hr : r<l := by dsimp [r]; omega
    have hcut : r=0 ∨ G.length+2 ≤ r := by
      dsimp [r]
      rcases he with rfl | rfl <;> omega
    have hrot : W.rotate l=half a (b+t) G F ++ half (a+t) b G F := rotate_half ..
    change ((W.rotate s).take l).sum=((W.rotate s).drop l).sum
    rw [show s=l+r by dsimp [r]; omega,←List.rotate_rotate,hrot]
    exact window_eq _ _ _ _ G F r hr (by omega) hcut

private theorem length_le_sum (u : List ℕ) (hu : ∀ a∈u, 0<a) : u.length≤u.sum := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have h := hu a (by simp)
    have ht := ih (fun b hb => hu b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons,List.sum_cons]; omega

private theorem prefix_sum_extension (u : List ℕ) (hu : ∀ a∈u,0<a)
    (l n : ℕ) (hl : l≤n) (hn : n≤u.length) :
    (u.take l).sum+(n-l)≤(u.take n).sum := by
  have h := length_le_sum ((u.take n).drop l) (fun a ha => hu a
    (List.mem_of_mem_take (List.mem_of_mem_drop ha)))
  have he := congrArg List.sum (List.take_append_drop l (u.take n))
  simp only [List.sum_append,List.take_take,Nat.min_eq_left hl] at he
  simp only [List.length_drop,List.length_take,Nat.min_eq_left hn] at h
  omega

noncomputable def gain (w : List ℕ) (s n : ℕ) : ℝ :=
  (n:ℝ)*Real.log 3-(((w.rotate s).take n).sum:ℝ)*Real.log 2

private theorem gain_coarse (w : List ℕ) (ha : ∀ a∈w,0<a) (s n : ℕ) (hn : n≤w.length) :
    gain w s n ≤ (n:ℝ)*Real.log (3/2) := by
  have hs := length_le_sum ((w.rotate s).take n) (fun a ha' => ha a
    (List.mem_rotate.mp (List.mem_of_mem_take ha')))
  simp only [List.length_take,List.length_rotate,Nat.min_eq_left hn] at hs
  have hl₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hs' : (n:ℝ)≤((w.rotate s).take n).sum := by exact_mod_cast hs
  rw [gain,Real.log_div (by norm_num) (by norm_num)]
  nlinarith

/-- Every homogeneous multiplier ending at either internal-run endpoint is
uniformly bounded, independently of all exponent sizes and the mean drift. -/
theorem suffix_gain_bound (a b t : ℕ) (G F : List ℕ) (s n e : ℕ)
    (ha : ∀ c∈full a b t G F,0<c) (hd : 0<cycleDenominator (full a b t G F))
    (hs : s<(full a b t G F).length) (hn : n≤(full a b t G F).length)
    (he : e=G.length+1 ∨ e=len G F+G.length+1)
    (hend : (s+n)%(full a b t G F).length=e) :
    gain (full a b t G F) s n ≤ ((len G F+G.length:ℕ):ℝ)*Real.log (3/2) := by
  let W:=full a b t G F
  let l:=len G F
  have hk : W.length=l+l := full_length ..
  change n≤W.length at hn
  have hl₀ : 0<l := by simp [l,len]
  have hl₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hlg := Real.log_pos (by norm_num : (1:ℝ)<3/2)
  have hpow : (3:ℝ)^W.length<(2:ℝ)^W.sum := by exact_mod_cast sub_pos.mp hd
  have hlog := Real.log_lt_log (by positivity : (0:ℝ)<3^W.length) hpow
  rw [Real.log_pow,Real.log_pow] at hlog
  by_cases hshort : n≤l+G.length
  · have h := gain_coarse W ha s n hn
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hshort) hlg.le)
  by_cases hnfull : n=W.length
  · subst n
    have hsum : ((W.rotate s).take W.length).sum=W.sum := by
      rw [List.take_of_length_le (by simp),(List.rotate_perm W s).sum_eq]
    rw [gain,hsum]
    nlinarith only [hlog,mul_nonneg (Nat.cast_nonneg (l+G.length)) hlg.le]
  have hbal := long_suffix_balanced a b t G F s n e hs (by change n < W.length; omega) he hend (by change l+G.length < n; omega)
  have hsum : ((W.rotate s).take l).sum+((W.rotate s).drop l).sum=W.sum := by
    rw [←List.sum_append,List.take_append_drop,(List.rotate_perm W s).sum_eq]
  have hpre : (l:ℝ)*Real.log 3-(((W.rotate s).take l).sum:ℝ)*Real.log 2<0 := by
    change ((W.rotate s).take l).sum=((W.rotate s).drop l).sum at hbal
    rw [←hbal] at hsum
    have hh : (((W.rotate s).take l).sum:ℝ)+((W.rotate s).take l).sum=W.sum := by exact_mod_cast hsum
    have hk' : (W.length:ℝ)=(l:ℝ)+l := by exact_mod_cast hk
    rw [hk'] at hlog
    nlinarith
  have hext := prefix_sum_extension (W.rotate s)
    (fun c hc => ha c (List.mem_rotate.mp hc)) l n (by omega) (by simpa only [List.length_rotate] using hn)
  have hext' : (((W.rotate s).take l).sum:ℝ)+((n-l:ℕ):ℝ)≤((W.rotate s).take n).sum := by exact_mod_cast hext
  have hnsub : ((n-l:ℕ):ℝ)=(n:ℝ)-l := by rw [Nat.cast_sub (by omega)]
  rw [hnsub] at hext'
  have hcoarse : gain W s n ≤ ((n-l:ℕ):ℝ)*Real.log (3/2) := by
    rw [gain,Real.log_div (by norm_num) (by norm_num),hnsub]
    nlinarith
  exact hcoarse.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show n-l≤l+G.length by omega)) hlg.le)


/-- Multiplicative form of the drift-free endpoint suffix estimate. -/
theorem suffix_hom_bound (a b t : ℕ) (G F : List ℕ) (s n e : ℕ)
    (ha : ∀ c∈full a b t G F,0<c) (hd : 0<cycleDenominator (full a b t G F))
    (hs : s<(full a b t G F).length) (hn : n≤(full a b t G F).length)
    (he : e=G.length+1 ∨ e=len G F+G.length+1)
    (hend : (s+n)%(full a b t G F).length=e) :
    (3:ℝ)^n / (2:ℝ)^(((full a b t G F).rotate s).take n).sum ≤
      (3/2:ℝ)^(len G F+G.length) := by
  have h:=suffix_gain_bound a b t G F s n e ha hd hs hn he hend
  have hp : 0<(3:ℝ)^n / (2:ℝ)^(((full a b t G F).rotate s).take n).sum := by positivity
  have hq : 0<(3/2:ℝ)^(len G F+G.length) := by positivity
  apply (Real.log_le_log_iff hp hq).mp
  simpa only [Real.log_div (by positivity : (3:ℝ)^n≠0)
    (by positivity : (2:ℝ)^(((full a b t G F).rotate s).take n).sum≠0),
    Real.log_pow,gain] using h


/-- The same estimate with an arbitrary starting clock, normalized cyclically. -/
theorem suffix_hom_bound_any_start (a b t : ℕ) (G F : List ℕ) (s n e : ℕ)
    (ha : ∀ c∈full a b t G F,0<c) (hd : 0<cycleDenominator (full a b t G F))
    (hn : n≤(full a b t G F).length)
    (he : e=G.length+1 ∨ e=len G F+G.length+1)
    (hend : (s+n)%(full a b t G F).length=e) :
    (3:ℝ)^n / (2:ℝ)^(((full a b t G F).rotate s).take n).sum ≤
      (3/2:ℝ)^(len G F+G.length) := by
  let W := full a b t G F
  have hk : 0<W.length := by simp [W,full_length,len]
  have h := suffix_hom_bound a b t G F (s%W.length) n e ha hd
    (Nat.mod_lt _ hk) hn he (by simpa [W,Nat.add_mod] using hend)
  simpa only [W,List.rotate_mod] using h


end CollatzConjecture.BalancedRationalSolSuffix

namespace CollatzConjecture.BalancedRationalSol

open BinaryAlphabet ThreeGapRational

noncomputable def hom (u : List ℕ) : ℝ := (3:ℝ)^u.length/(2:ℝ)^u.sum
noncomputable def forcing (u : List ℕ) : ℝ := (wordNumerator u : ℝ)/(2:ℝ)^u.sum

private theorem forcing_cons (a : ℕ) (u : List ℕ) :
    forcing (a::u) = hom u/(2:ℝ)^a + forcing u := by
  unfold forcing hom
  simp only [wordNumerator,List.sum_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp

/-- A bound on every homogeneous suffix controls all affine translation terms. -/
theorem forcing_le (u : List ℕ) {B : ℝ} (_hB : 0≤B)
    (hs : ∀ t≤u.length, hom (u.drop t)≤B) : forcing u ≤ u.length*B := by
  induction u with
  | nil => simp [forcing,wordNumerator]
  | cons a u ih =>
    have hu : forcing u ≤ u.length*B := ih (fun t ht => by simpa using hs (t+1) (by simpa using ht))
    have hm : hom u ≤ B := by simpa using hs 1 (by simp)
    have ha : (1:ℝ)≤2^a := one_le_pow₀ (by norm_num)
    have hh : hom u/(2:ℝ)^a ≤ B :=
      (div_le_self (by unfold hom; positivity) ha).trans hm
    rw [forcing_cons]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith

/-- Cleared affine paths inherit the bound on all their homogeneous suffixes. -/
theorem scaled_word_le {q : ℕ} {u : List ℕ} {x y : ℕ} (h : ScaledWord q u x y)
    {B : ℝ} (hB : 0≤B) (hs : ∀ t≤u.length, hom (u.drop t)≤B) :
    (y:ℝ) ≤ B*((x:ℝ)+(u.length:ℝ)*q) := by
  have he : (2:ℝ)^u.sum*(y:ℝ) = (3:ℝ)^u.length*x+(q:ℝ)*wordNumerator u := by
    exact_mod_cast scaledWord_formula h
  have hp : (y:ℝ) = hom u*x+(q:ℝ)*forcing u := by
    unfold hom forcing
    field_simp
    nlinarith only [he]
  have hh := hs 0 (by omega)
  simp only [List.drop_zero] at hh
  rw [hp]
  have h1 := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) x)
  have h2 := mul_le_mul_of_nonneg_left (forcing_le u hB hs) (Nat.cast_nonneg (α:=ℝ) q)
  nlinarith only [h1,h2]

/-- A suffix bound for an actual rational cycle arc controls its cleared endpoint. -/
theorem prefix_numerator_le (w : List ℕ) (i n : ℕ) (hw : 0<w.length)
    (hd : 0<cycleDenominator w) (hn : n≤w.length) {B : ℝ} (hB : 0≤B)
    (hs : ∀ t≤n, hom (((w.rotate i).take n).drop t)≤B) :
    (numerator (w.rotate (i+n)):ℝ) ≤ B*((numerator (w.rotate i):ℝ)+(n:ℝ)*(cycleRoot w).den) := by
  have hh : ∀ t≤((w.rotate i).take n).length, hom (((w.rotate i).take n).drop t)≤B := by
    simpa only [List.length_take,List.length_rotate,Nat.min_eq_left hn] using hs
  simpa only [List.length_take,List.length_rotate,Nat.min_eq_left hn] using
    scaled_word_le (scaled_prefix w i n hw hd hn) hB hh

/-- Suffixes of a cyclic prefix are shorter cyclic prefixes with the expected clock. -/
theorem drop_prefix (w : List ℕ) (i n t : ℕ) (hn : n≤w.length) (ht : t≤n) :
    ((w.rotate i).take n).drop t = (w.rotate (i+t)).take (n-t) := by
  rw [←List.rotate_rotate w i t]
  rw [List.rotate_eq_drop_append_take (l:=w.rotate i) (by simp; omega),
    List.take_append_of_le_length (by simp only [List.length_drop,List.length_rotate]; omega)]
  rw [List.take_drop]
  rw [Nat.add_sub_of_le ht]

/-- A uniform bound on every arc ending at a chosen endpoint controls an actual
cleared numerator by the initial numerator and one denominator per elapsed step. -/
theorem endpoint_numerator_le (w : List ℕ) (i n e : ℕ) (hw : 0<w.length)
    (hd : 0<cycleDenominator w) (hn : n≤w.length) (he : (i+n)%w.length=e)
    {B : ℝ} (hB : 0≤B)
    (hs : ∀ s r : ℕ, s<w.length → r≤w.length → (s+r)%w.length=e →
      hom ((w.rotate s).take r)≤B) :
    (numerator (w.rotate e):ℝ) ≤ B*((numerator (w.rotate i):ℝ)+(w.length:ℝ)*(cycleRoot w).den) := by
  have hh := prefix_numerator_le w i n hw hd hn hB (fun t ht => by
    rw [drop_prefix w i n t hn ht]
    have hmod : ((i+t)%w.length+(n-t))%w.length=e := by
      rw [Nat.mod_add_mod]
      simpa only [Nat.add_assoc,Nat.add_sub_of_le ht] using he
    have hb := hs ((i+t)%w.length) (n-t) (Nat.mod_lt _ hw) (by omega) hmod
    simpa only [List.rotate_mod] using hb)
  have her : w.rotate (i+n)=w.rotate e := by rw [←List.rotate_mod w (i+n),he]
  rw [her] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hB
  gcongr

/-- An actual endpoint bound, uniform over the choice of starting phase. -/
theorem full_endpoint_bound (a b t : ℕ) (G F : List ℕ) (i e : ℕ)
    (ha : ∀ c∈HalfTurnGeometry.full a b t G F, 0<c)
    (hd : 0<cycleDenominator (HalfTurnGeometry.full a b t G F))
    (hi : i<(HalfTurnGeometry.full a b t G F).length)
    (he : e=G.length+1 ∨ e=HalfTurnGeometry.len G F+G.length+1) :
    (numerator ((HalfTurnGeometry.full a b t G F).rotate e):ℝ) ≤
      (3/2:ℝ)^(HalfTurnGeometry.len G F+G.length)*
        ((numerator ((HalfTurnGeometry.full a b t G F).rotate i):ℝ)+
          ((HalfTurnGeometry.full a b t G F).length:ℝ)*(cycleRoot (HalfTurnGeometry.full a b t G F)).den) := by
  let w:=HalfTurnGeometry.full a b t G F
  let k:=w.length
  have hk : 0<k := by simp [k,w,HalfTurnGeometry.len]
  have he0 : e<k := by
    rcases he with rfl|rfl
    · simp only [k,w,HalfTurnGeometry.full_length,HalfTurnGeometry.len]; omega
    · simp only [k,w,HalfTurnGeometry.full_length,HalfTurnGeometry.len]; omega
  have hii : i<k := hi
  let n:=(e+k-i)%k
  have hn : n≤k := (Nat.mod_lt _ hk).le
  have hend : (i+n)%k=e := by
    dsimp [n]
    rw [Nat.add_mod_mod,show i+(e+k-i)=e+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt he0]
  apply endpoint_numerator_le w i n e hk hd hn hend (by positivity)
  intro s r hs hr heq
  have hh:=BalancedRationalSolSuffix.suffix_hom_bound a b t G F s r e ha hd hs hr he heq
  simpa only [hom,List.length_take,List.length_rotate,Nat.min_eq_left hr] using hh

/-- The common internal run supplies a uniform height obstruction with the actual
rational numerator and denominator, independent of exponent drift and minimum location. -/
theorem gap_height_bound (a b t : ℕ) (G F : List ℕ) (ha : 0<a) (hb : 0<b) (ht : 0<t)
    (hG : ∀ c∈G,0<c) (hF : ∀ c∈F,0<c)
    (hd : 0<cycleDenominator (HalfTurnGeometry.full a b t G F))
    (i : ℕ) (hi : i<(HalfTurnGeometry.full a b t G F).length) :
    (3:ℝ)^G.length ≤ (3/2:ℝ)^(HalfTurnGeometry.len G F+G.length)*
      ((numerator ((HalfTurnGeometry.full a b t G F).rotate i):ℝ)+
        ((HalfTurnGeometry.full a b t G F).length:ℝ)*(cycleRoot (HalfTurnGeometry.full a b t G F)).den) := by
  let w:=HalfTurnGeometry.full a b t G F
  let l:=HalfTurnGeometry.len G F
  have hw : 0<w.length := by simp [w,HalfTurnGeometry.len]
  have hp : ∀ c∈w,0<c := by intro c hc; simp [w,HalfTurnGeometry.full,HalfTurnTransfer.half] at hc; grind
  have hdiff : w≠w.rotate l := by
    dsimp [w,l]
    rw [HalfTurnGeometry.full,HalfTurnGeometry.rotate_half]
    intro he
    have hh:=congrArg (List.headD · 0) he
    simp [HalfTurnTransfer.half] at hh
    omega
  have hdiff1 : w.rotate 1≠w.rotate (l+1) := by
    rw [←List.rotate_rotate w l 1]
    exact fun h => hdiff (List.rotate_eq_rotate.mp h)
  have hmatch:=HalfTurnGeometry.matched_G a b t G F
  have hGlen : G.length≤w.length := by simp only [w,HalfTurnGeometry.full_length,HalfTurnGeometry.len]; omega
  have hsep:=ThreeGapRational.matching_endpoint_bound w 1 (l+1) G.length hw hp hd hGlen hmatch hdiff1
  have hL:=full_endpoint_bound a b t G F i (G.length+1) hp hd hi (Or.inl rfl)
  have hR:=full_endpoint_bound a b t G F i (l+G.length+1) hp hd hi (Or.inr rfl)
  have hsepR : (3:ℝ)^G.length ≤ max
      (numerator (w.rotate (G.length+1)):ℝ) (numerator (w.rotate (l+G.length+1)):ℝ) := by
    have h: 3^G.length ≤ max (numerator (w.rotate (G.length+1))) (numerator (w.rotate (l+G.length+1))) := by
      simpa only [Nat.add_comm 1 G.length,Nat.add_assoc] using hsep
    exact_mod_cast h
  exact hsepR.trans (max_le hL hR)

end CollatzConjecture.BalancedRationalSol

namespace CollatzConjecture.BalancedRationalSol

theorem log_period_le (k : ℕ) (hk : 5000≤k) : Real.log (k:ℝ) ≤ (k:ℝ)/500 := by
  have hkr : (5000:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0:ℝ)<k := by linarith
  have hq := Real.log_le_sub_one_of_pos (show (0:ℝ)<(k:ℝ)/5000 by positivity)
  rw [Real.log_div hpos.ne' (by norm_num)] at hq
  have hsmall : Real.log (5000:ℝ) < 9 := by
    have hle := Real.log_le_log (by norm_num : (0:ℝ)<5000) (by norm_num : (5000:ℝ)≤3^8)
    rw [Real.log_pow] at hle
    norm_num only [Nat.cast_ofNat] at hle
    linarith [Real.log_three_lt_d9]
  linarith

/-- These inequalities use the common-run endpoint and the actual minimum.
The exponent jumps and exponent drift do not enter the estimate. -/
theorem long_run_impossible (k l g : ℕ) (hk : 5000≤k) (hkl : k=l+l)
    (hlong : 31*l < 50*(g+1)) (M b : ℕ) (hb : 0<b)
    (hfloor : 200*Real.log ((M:ℝ)+b) ≤ (k:ℝ)*Real.log 3)
    (hheight : (3:ℝ)^g ≤ (3/2:ℝ)^(l+g)*((M:ℝ)+k*b)) : False := by
  have hkb : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  have hbr : (0:ℝ)<b := by exact_mod_cast hb
  have hMr : 0≤(M:ℝ) := Nat.cast_nonneg _
  have hsum : 0<(M:ℝ)+k*b := by positivity
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<3^g) hheight
  rw [Real.log_pow,Real.log_mul (by positivity) hsum.ne',Real.log_pow,
    Real.log_div (by norm_num) (by norm_num)] at hlog
  have hscale : (M:ℝ)+k*b ≤ (k:ℝ)*((M:ℝ)+b) := by nlinarith
  have hlogscale := Real.log_le_log hsum hscale
  rw [Real.log_mul (by positivity) (by positivity)] at hlogscale
  have hklog := log_period_le k hk
  have hr : (k:ℝ) = l+l := by exact_mod_cast hkl
  have hlongR : (31:ℝ)*l < 50*((g:ℝ)+1) := by exact_mod_cast hlong
  have hl2 := Real.log_two_gt_d9
  have hl3 := Real.log_three_lt_d9
  have hgm : (31/50:ℝ)*l-1 < g := by linarith
  have hterm : ((31/50:ℝ)*l-1)*Real.log 2 < (g:ℝ)*Real.log 2 :=
    mul_lt_mul_of_pos_right hgm (by linarith [hl2])
  have hline : (l:ℝ)*Real.log 3-(l:ℝ)*Real.log 2-
      (g:ℝ)*Real.log 2 + (k:ℝ)*Real.log 3/200 + (k:ℝ)/500 < 0 := by
    have hkr : (5000:ℝ)≤k := by exact_mod_cast hk
    have hl : (0:ℝ)≤l := Nat.cast_nonneg _
    have h2 : Real.log 2 < 7/10 := by linarith [Real.log_two_lt_d9]
    have h3mul := mul_le_mul_of_nonneg_left (show Real.log 3 ≤ 11/10 by linarith [hl3]) (Nat.cast_nonneg (α:=ℝ) k)
    have hdiff : Real.log 3 - (81/50:ℝ)*Real.log 2 ≤ -(23/1000:ℝ) := by linarith
    have hdiffmul := mul_le_mul_of_nonneg_left hdiff hl
    nlinarith only [hterm,hkr,hr,h3mul,hdiffmul,h2]
  push_cast at hlog
  nlinarith only [hlog,hlogscale,hfloor,hklog,hline]

end CollatzConjecture.BalancedRationalSol

set_option exponentiation.threshold 5500

namespace CollatzConjecture.BalancedRationalSol
open HalfTurnGeometry HalfTurnTransfer BinaryAlphabet

/-- The complete denominator bound follows from the checked long-arc endpoint estimate. -/
theorem denominator_of_endpoint_bound (a b t : ℕ) (G F : List ℕ)
    (ha : 0<a) (hb : 0<b) (ht : 0<t)
    (hG : ∀ c∈G,0<c) (hF : ∀ c∈F,0<c)
    (hd : 0<cycleDenominator (full a b t G F))
    (hendpoint : ∃ M : ℕ, (∀ i, M≤phaseHeight (full a b t G F) i) ∧
      (3:ℝ)^G.length ≤ (3/2:ℝ)^(len G F+G.length)*
        ((M:ℝ)+(full a b t G F).length*(cycleRoot (full a b t G F)).den)) :
    2^(full a b t G F).length < (cycleRoot (full a b t G F)).den^5000 := by
  let w := full a b t G F
  let q := (cycleRoot w).den
  have hq : 0<q := Rat.den_pos _
  have hqne : q≠1 := by
    intro hi
    exact balanced_transfer_impossible a b t G F ha hb ht hG hF hd hi
  have hq2 : 1<q := by omega
  by_contra! hbad
  change q^5000≤2^w.length at hbad
  by_cases hsmall : w.length<5000
  · have hlt : 2^w.length < (2:ℕ)^5000 := Nat.pow_lt_pow_right (by decide) hsmall
    have hle : (2:ℕ)^5000 ≤ q^5000 := Nat.pow_le_pow_left (by omega) _
    exact (not_lt_of_ge hbad) (hlt.trans_le hle)
  by_cases hshort : 50*(G.length+1) ≤ 31*len G F
  · have h := short_internal_exponential a b t G F ha hb ht hG hF hd hshort
    have hp : q^250 < q^5000 := Nat.pow_lt_pow_right hq2 (by decide)
    exact (not_lt_of_ge (hbad.trans h)) hp
  obtain ⟨M,hfloor,he⟩ := hendpoint
  have hbudget : q^1400 ≤ 3^w.length := calc
    _ ≤ q^5000 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ 2^w.length := hbad
    _ ≤ 3^w.length := Nat.pow_le_pow_left (by decide) _
  have hf := ThreeGapRational.floor_bound w (by omega) hd M hfloor hbudget
  exact long_run_impossible w.length (len G F) G.length (by omega) (full_length ..)
    (by omega) M q hq hf he

/-- Every balanced two-site transfer has an exponentially large rational
denominator, without any restriction on its exponents or the period. -/
theorem full_denominator_bound (a b t : ℕ) (G F : List ℕ)
    (ha : 0<a) (hb : 0<b) (ht : 0<t)
    (hG : ∀ c∈G,0<c) (hF : ∀ c∈F,0<c)
    (hd : 0<cycleDenominator (full a b t G F)) :
    2^(full a b t G F).length < (cycleRoot (full a b t G F)).den^5000 := by
  classical
  let w:=full a b t G F
  have hw : 0<w.length := by simp [w,full,half]
  obtain ⟨m,_,hm⟩ := (Finset.univ : Finset (Fin w.length)).exists_min_image
    (phaseHeight w) ⟨⟨0,hw⟩,Finset.mem_univ _⟩
  apply denominator_of_endpoint_bound a b t G F ha hb ht hG hF hd
  refine ⟨phaseHeight w m,fun j => hm j (Finset.mem_univ _),?_⟩
  exact gap_height_bound a b t G F ha hb ht hG hF hd m.val m.isLt

/-- The complete actual-word interface at a balanced cut. -/
theorem balanced_word_denominator_bound (w : List ℕ) (l : ℕ)
    (ha : ∀ c∈w,0<c) (hd : 0<cycleDenominator w)
    (hlen : w.length=2*l) (hbal : (w.take l).sum=(w.drop l).sum)
    (h4 : (TwoMismatchArc.mismatches w 0 l).card=4) :
    2^w.length < (cycleRoot w).den^5000 := by
  obtain ⟨i,a,b,t,G,F,ht,hshape⟩ := balanced_h4_transfer w l hlen hbal h4
  let v := full a b t G F
  change w.rotate i=v at hshape
  have hv : ∀ c∈v,0<c := fun c hc => ha c (List.mem_rotate.mp (hshape.symm ▸ hc))
  have hdv : 0<cycleDenominator v := by rw [←hshape,cycleDenominator_list_rotate]; exact hd
  have hh := full_denominator_bound a b t G F
    (hv a (by simp [v,full,half])) (hv b (by simp [v,full,half])) ht
    (fun c hc => hv c (by simp [v,full,half,hc]))
    (fun c hc => hv c (by simp [v,full,half,hc])) hdv
  change 2^v.length < (cycleRoot v).den^5000 at hh
  rw [←hshape,List.length_rotate,cycleRoot_den_list_rotate w i hd] at hh
  exact hh

/-- Any cyclic cut can witness the balanced half-turn denominator obstruction. -/
theorem any_cut_denominator_bound (w : List ℕ) (l m : ℕ)
    (ha : ∀ c∈w,0<c) (hd : 0<cycleDenominator w) (hlen : w.length=2*l)
    (hbal : ((w.rotate m).take l).sum=((w.rotate m).drop l).sum)
    (h4 : (TwoMismatchArc.mismatches w m (m+l)).card=4) :
    2^w.length < (cycleRoot w).den^5000 := by
  have hh := balanced_word_denominator_bound (w.rotate m) l
    (fun c hc => ha c (List.mem_rotate.mp hc)) (by rwa [cycleDenominator_list_rotate])
    (by simpa using hlen) hbal (by simpa [TwoMismatchArc.mismatches,List.rotate_rotate] using h4)
  simpa only [List.length_rotate,cycleRoot_den_list_rotate w m hd] using hh


end CollatzConjecture.BalancedRationalSol
