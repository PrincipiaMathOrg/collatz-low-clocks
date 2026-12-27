import Collatz.Community.Ledger.PreparedGaussianHitNow
import Collatz.Community.Ledger.PreparedMersenneClockSync
import Collatz.Community.Ledger.UniversalIntegerRelay

namespace CollatzConjecture.PreparedAdaptiveTiltMenuNow
open Function Classical
open scoped BigOperators
open PureIntegerRelayTail (a)
open PreparedActualTailNow (physicalFailures)
open PreparedSeparatedGapNow (tilt lower_gap_tail)
open PurePreparedDensityFiniteNow (grade)
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

/-- The actual even-relay menu with both prepared clocks bounded. -/
def eligible (d K t : ℕ) : Prop :=
  ∃ h I J : ℕ, 64≤h+h%2 ∧
    2^d*UniversalIntegerRelay.C (h+h%2)<2^(a t)-12 ∧
    I≤K ∧ J≤K ∧
    shortcutStep^[I] (3^(a t-4)-1)=shortcutStep^[J] (3^h-1)

def eligibleSet (d K m r N X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i => eligible d K (grade m r N i))

def successSet (n m r N K X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i =>
    shortcutStep^[K] (3^(a (grade m r N i)-4)-1)=
    shortcutStep^[K] (3^(a (grade m r N i)-n)-1))

private theorem relay_size (e : ℕ) (he : 64≤e) (hpar : e%2=0) :
    2^(e+12)≤UniversalIntegerRelay.C e := by
  have hp : (2:ℕ)^64≤2^e := Nat.pow_le_pow_right (by decide) he
  have hr : e%6=0 ∨ e%6=2 ∨ e%6=4 := by omega
  rw [pow_add]
  rcases hr with h|h|h <;>
    simp [UniversalIntegerRelay.C,UniversalIntegerRelay.K,UniversalIntegerRelay.D,h] <;>
    omega

/-- Synchronize independent prepared clocks and bound the only possible exponents. -/
theorem menu_reduce (d K t : ℕ) (ht : K≤t) (he : eligible d K t) :
    ∃ n : ℕ, d+13≤n ∧ n≤K+4 ∧ n≤a t ∧
      shortcutStep^[K] (3^(a t-4)-1)=shortcutStep^[K] (3^(a t-n)-1) := by
  obtain ⟨h,I,J,hh,hs,hI,hJ,hhit⟩ := he
  let e := h+h%2
  have hsz := relay_size e hh (by dsimp [e]; omega)
  have hm := Nat.mul_le_mul_left (2^d) hsz
  rw [←pow_add] at hm
  have hsmall : (2:ℕ)^(d+(e+12))<2^(a t) := by
    dsimp [e] at hm ⊢
    omega
  have hlt : d+(e+12)<a t := by
    by_contra! hn
    have hp := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hn
    omega
  have hw : 49*max I J≤24180+1980*t := by
    have hmax := max_le hI hJ
    omega
  have ha : a t-4=808+66*t := by unfold a; omega
  rw [ha] at hhit
  obtain ⟨hIJ,_,_,_,hlo⟩ := PreparedMersenneClockSync.pure_lower t h I J hw hhit
  have hht : h≤a t := by dsimp [e] at hlt; omega
  let n := a t-h
  have hn : a t-n=h := by dsimp [n]; omega
  refine ⟨n,?_,?_,by dsimp [n]; omega,?_⟩
  · dsimp [e] at hlt
    dsimp [n]; omega
  · dsimp [n]
    omega
  · rw [hn,ha,show K=(K-I)+I by omega]
    rw [←hIJ] at hhit
    simpa only [iterate_add_apply] using congrArg (shortcutStep^[K-I]) hhit

private theorem success_bound (m r N n H X : ℕ) (hn : m+7≤n)
    (hroom : n≤a r) (hN : N%2=1) (hX : 0<X)
    (z : ℝ) (hz : 0<z) (hz1 : z≤1) :
    ((successSet n m r N (m+3+H) X).card:ℝ)/(X:ℝ) ≤
      z^(n-(m+7))*tilt z^H+2*(2:ℝ)^H/(X:ℝ) := by
  let F := physicalFailures (fun i => 3^(a (grade m r N i)-4)-1)
    (fun i => 3^(a (grade m r N i)-n)-1) (m+3+H) X
  let S := successSet n m r N (m+3+H) X
  have hU : S∪F=Finset.range X := by
    ext i
    by_cases he : shortcutStep^[m+3+H] (3^(a (grade m r N i)-4)-1)=
       shortcutStep^[m+3+H] (3^(a (grade m r N i)-n)-1) <;>
      simp [S,F,successSet,physicalFailures,he]
  have hd : Disjoint S F := by
    apply Finset.disjoint_left.mpr
    intro i hi hf
    simp only [S,successSet,Finset.mem_filter] at hi
    simp only [F,physicalFailures,Finset.mem_filter] at hf
    exact hf.2 hi.2
  have hc : S.card+F.card=X := by
    rw [←Finset.card_union_of_disjoint hd,hU,Finset.card_range]
  have hcR : (S.card:ℝ)+(F.card:ℝ)=(X:ℝ) := by exact_mod_cast hc
  have hx : (0:ℝ)<X := by exact_mod_cast hX
  have hsum : (S.card:ℝ)/(X:ℝ)+(F.card:ℝ)/(X:ℝ)=1 := by
    rw [←add_div,hcR,div_self hx.ne']
  have hb := (lower_gap_tail m r N n H X hn hroom hN hX).2 z hz hz1
  change 1≤(F.card:ℝ)/(X:ℝ)+2*(2:ℝ)^H/(X:ℝ)+z^(n-(m+7))*tilt z^H at hb
  change (S.card:ℝ)/(X:ℝ)≤_
  linarith

private def menuSet (d m r N H K X j : ℕ) : Finset ℕ :=
  if d+13+j≤K+4 then successSet (d+13+j) m r N (m+3+H) X else ∅

private theorem geom_le (z : ℝ) (hz : 0≤z) (hz1 : z<1) (M : ℕ) :
    (∑ j∈Finset.range M,z^j)≤1/(1-z) := by
  have h : (∑ j∈Finset.range M,z^j)*(1-z)=1-z^M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ,add_mul,ih,pow_succ]
      ring
  apply (le_div_iff₀ (sub_pos.mpr hz1)).2
  linarith [pow_nonneg hz M]

private theorem union_bound (f : ℕ → Finset ℕ) (M : ℕ) :
    ((Finset.range M).biUnion f).card≤∑ j∈Finset.range M,(f j).card := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hr : Finset.range (M+1)=insert M (Finset.range M) := by
      ext j
      simp only [Finset.mem_range,Finset.mem_insert]
      omega
    rw [Finset.sum_range_succ,hr,Finset.biUnion_insert]
    exact (Finset.card_union_le _ _).trans (by omega)

/-- Finite tilted union over all even relay choices; no independence assumption. -/
theorem adaptive_tilt_bound (d m r N H X : ℕ)
    (hN : N%2=1) (hgap : m+7≤d+13) (hX : m+3+H<X)
    (z : ℝ) (hz : 0<z) (hz1 : z<1) :
    let K := m+3+H
    let D := d+13-(m+7)
    ((eligibleSet d K m r N X).card:ℝ)/(X:ℝ) ≤
      (K:ℝ)/(X:ℝ)+z^D*tilt z^H/(1-z)+
        ((K+5:ℕ):ℝ)*2*(2:ℝ)^H/(X:ℝ) := by
  let K := m+3+H
  let D := d+13-(m+7)
  let Y := X-K
  let R := grade m r N K
  let M := K+5
  have hKX : K<X := hX
  have hY : 0<Y := by dsimp [Y]; omega
  have hy : (0:ℝ)<Y := by exact_mod_cast hY
  have hx : (0:ℝ)<X := by
    have hxp : 0<X := by omega
    exact_mod_cast hxp
  have hstride : 1≤2^m*N := by
    have hp : 0<(2:ℕ)^m := by positivity
    have hN0 : 0<N := by omega
    exact Nat.succ_le_of_lt (Nat.mul_pos hp hN0)
  have hgrade (i : ℕ) : i≤grade m r N i := by
    have hh := Nat.mul_le_mul_right i hstride
    simp only [one_mul] at hh
    unfold PurePreparedDensityFiniteNow.grade
    omega
  have hR : K≤R := hgrade K
  let f := menuSet d m R N H K Y
  let U := (Finset.range M).biUnion f
  let G := eligibleSet d K m r N X
  have hsub : G ⊆ Finset.range K ∪ U.image (fun i => K+i) := by
    intro i hi
    have hi' : i<X ∧ eligible d K (grade m r N i) := by
      simpa [G,eligibleSet] using hi
    by_cases hil : i<K
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hil)
    · obtain ⟨n,hnlo,hnhi,_,hhit⟩ := menu_reduce d K (grade m r N i)
        (by have := hgrade i; omega) hi'.2
      let j := n-(d+13)
      have hj : d+13+j=n := by dsimp [j]; omega
      have hJM : j<M := by dsimp [j,M]; omega
      have hhgrade : grade m R N (i-K)=grade m r N i := by
        dsimp [R,PurePreparedDensityFiniteNow.grade]
        rw [Nat.add_assoc,←Nat.mul_add,show K+(i-K)=i by omega]
      have hm : i-K∈f j := by
        dsimp [f,menuSet]
        rw [hj,if_pos hnhi]
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr ?_,?_⟩
        · dsimp [Y]; omega
        · change shortcutStep^[m+3+H] (3^(a (grade m R N (i-K))-4)-1)=_
          rw [hhgrade]
          exact hhit
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨i-K,Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hJM,hm⟩,by omega⟩
  have hGC : G.card≤K+U.card := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    have h2 : (U.image (fun i => K+i)).card≤U.card := Finset.card_image_le
    omega
  have ht0 : 0≤tilt z := by unfold tilt; positivity
  have hsingle (j : ℕ) :
      ((f j).card:ℝ)≤(Y:ℝ)*(z^D*tilt z^H*z^j)+2*(2:ℝ)^H := by
    by_cases hj : d+13+j≤K+4
    · have hn : m+7≤d+13+j := by omega
      have hroom : d+13+j≤a R := by unfold a; omega
      have hb := success_bound m R N (d+13+j) H Y hn hroom hN hY z hz hz1.le
      have he : d+13+j-(m+7)=D+j := by dsimp [D]; omega
      rw [he,pow_add] at hb
      have hh := (div_le_iff₀ hy).1 hb
      rw [add_mul,div_mul_cancel₀ _ hy.ne'] at hh
      dsimp [f,menuSet]
      rw [if_pos hj]
      nlinarith only [hh]
    · dsimp [f,menuSet]
      rw [if_neg hj,Finset.card_empty,Nat.cast_zero]
      positivity
  have hU : (U.card:ℝ)≤∑ j∈Finset.range M,((f j).card:ℝ) := by
    have hh := union_bound f M
    exact_mod_cast hh
  have hsum := Finset.sum_le_sum (fun j (_ : j∈Finset.range M) => hsingle j)
  have hfactor :
      (∑ j∈Finset.range M, ((Y:ℝ)*(z^D*tilt z^H*z^j)+2*(2:ℝ)^H))=
        ((Y:ℝ)*(z^D*tilt z^H))*(∑ j∈Finset.range M,z^j)+(M:ℝ)*(2*(2:ℝ)^H) := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hfactor] at hsum
  have hgeo := mul_le_mul_of_nonneg_left (geom_le z hz.le hz1 M)
    (show 0≤(Y:ℝ)*(z^D*tilt z^H) by positivity)
  have hUy : (U.card:ℝ)≤(Y:ℝ)*(z^D*tilt z^H/(1-z))+(M:ℝ)*(2*(2:ℝ)^H) := by
    have hh := hU.trans hsum
    rw [div_eq_mul_inv,one_mul] at hgeo
    rw [div_eq_mul_inv]
    nlinarith only [hh,hgeo]
  have hYX : (Y:ℝ)≤X := by dsimp [Y]; exact_mod_cast Nat.sub_le X K
  have hA : 0≤z^D*tilt z^H/(1-z) := by positivity
  have hUy' := hUy.trans (add_le_add (mul_le_mul_of_nonneg_right hYX hA) (le_refl _))
  have hG : (G.card:ℝ)≤(K:ℝ)+(U.card:ℝ) := by exact_mod_cast hGC
  change (G.card:ℝ)/(X:ℝ)≤(K:ℝ)/(X:ℝ)+_+_
  apply (div_le_iff₀ hx).2
  rw [add_mul,add_mul,div_mul_cancel₀ _ hx.ne',div_mul_cancel₀ _ hx.ne']
  change (G.card:ℝ)≤(K:ℝ)+z^D*tilt z^H/(1-z)*(X:ℝ)+(M:ℝ)*2*(2:ℝ)^H
  linarith only [hG,hUy']

#print axioms menu_reduce
#print axioms adaptive_tilt_bound
end
end CollatzConjecture.PreparedAdaptiveTiltMenuNow
