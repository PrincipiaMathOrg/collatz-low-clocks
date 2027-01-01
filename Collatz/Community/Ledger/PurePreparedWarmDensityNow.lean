import Collatz.Community.Ledger.PreparedActualWarmTailNow
import Collatz.Community.Ledger.PurePreparedDensityFiniteNow

namespace CollatzConjecture.PurePreparedWarmDensityNow
open Function Classical
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b)
open PurePreparedAllDepthLinear (ClockReady)
open PreparedActualTailNow PreparedActualWarmTailNow PurePreparedDensityFiniteNow
open private buy from Collatz.Community.Ledger.PurePreparedAllDepthLinear
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def jointWarmBudget (m d : ℕ) : ℝ := 19*(d:ℝ)+2*warmBudget m 0+285

private theorem lower_count (m H r N X n : ℕ) (hn : 4 ≤ n)
    (hr : n ≤ a r) (hN : N%2=1) (hH : 0 < H) (hX : 0 < X) :
    ((physicalFailures (fun i => 3^(a (PurePreparedDensityFiniteNow.grade m r N i)-4)-1)
      (fun i => 3^(a (PurePreparedDensityFiniteNow.grade m r N i)-n)-1) (m+3+(8*(m+3)+H)) X).card:ℝ)/(X:ℝ) ≤
      warmBudget m (n-4)/Real.sqrt (H:ℝ)+(2:ℝ)^(8*(m+3)+H)/(X:ℝ) := by
  have h := prepared_warm_tail (3^66) ((3^66-1)/8) (a r-4) (a r-n) 1 1 m (n-4) 0 N H X
    (by decide +kernel) (by decide +kernel)
    (by
      have hh : 0 < (3:ℕ)^(a r-4) := by positivity
      omega)
    (by
      have hh : 0 < (3:ℕ)^(a r-n) := by positivity
      omega)
    (by decide) (by decide) (by omega) (by omega) hN hH hX
  have he1 (i : ℕ) : a (PurePreparedDensityFiniteNow.grade m r N i)-4=a r-4+66*(2^m*(0+N*i)) := by
    have hg : PurePreparedDensityFiniteNow.grade m r N i=r+2^m*(N*i) := by unfold PurePreparedDensityFiniteNow.grade;ring
    rw [hg,zero_add]
    unfold a at *
    omega
  have he2 (i : ℕ) : a (PurePreparedDensityFiniteNow.grade m r N i)-n=a r-n+66*(2^m*(0+N*i)) := by
    have hg : PurePreparedDensityFiniteNow.grade m r N i=r+2^m*(N*i) := by unfold PurePreparedDensityFiniteNow.grade;ring
    rw [hg,zero_add]
    unfold a at *
    omega
  have e1 : (fun i => (3:ℕ)^(a (PurePreparedDensityFiniteNow.grade m r N i)-4)-1) =
      (fun i => 3^(a r-4)*(3^66)^(2^m*(0+N*i))-1) := by
    funext i
    rw [he1,pow_add,pow_mul]
  have e2 : (fun i => (3:ℕ)^(a (PurePreparedDensityFiniteNow.grade m r N i)-n)-1) =
      (fun i => 3^(a r-n)*(3^66)^(2^m*(0+N*i))-1) := by
    funext i
    rw [he2,pow_add,pow_mul]
  rw [e1,e2]
  exact h

private theorem upper_count (m H r N X : ℕ)
    (hN : N%2=1) (hH : 0 < H) (hX : 0 < X) :
    ((physicalFailures (fun i => 3^(b (PurePreparedDensityFiniteNow.grade m r N i))-17)
      (fun i => 3^(b (PurePreparedDensityFiniteNow.grade m r N i))-1) (m+3+(8*(m+3)+H)) X).card:ℝ)/(X:ℝ) ≤
      warmBudget m 0/Real.sqrt (H:ℝ)+(2:ℝ)^(8*(m+3)+H)/(X:ℝ) := by
  have h17 : 17 ≤ (3:ℕ)^(b r) := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) (show 3≤b r by unfold b;omega)
    omega
  have h := prepared_warm_tail (3^42) ((3^42-1)/8) (b r) (b r) 17 1 m 0 0 N H X
    (by decide +kernel) (by decide +kernel) h17
    (by
      have hh : 0 < (3:ℕ)^(b r) := by positivity
      omega)
    (by decide) (by decide) (by omega) (by omega) hN hH hX
  have he (i : ℕ) : b (PurePreparedDensityFiniteNow.grade m r N i)=b r+42*(2^m*(0+N*i)) := by
    unfold PurePreparedDensityFiniteNow.grade b
    ring
  have e1 : (fun i => (3:ℕ)^(b (PurePreparedDensityFiniteNow.grade m r N i))-17) =
      (fun i => 3^(b r)*(3^42)^(2^m*(0+N*i))-17) := by
    funext i
    rw [he,pow_add,pow_mul]
  have e2 : (fun i => (3:ℕ)^(b (PurePreparedDensityFiniteNow.grade m r N i))-1) =
      (fun i => 3^(b r)*(3^42)^(2^m*(0+N*i))-1) := by
    funext i
    rw [he,pow_add,pow_mul]
  rw [e1,e2]
  exact h

/-- Two actual distinct smaller W1 donors, by the checked buy and the
union of actual finite-clock failure sets. No independence assumption. -/
theorem warm_ready_on_tail (d m H r N X : ℕ) (hd : 2 ≤ d) (hr : cutoff d ≤ r)
    (hN : N%2=1) (hH : 0 < H) (hX : 0 < X) :
    ((missing d m (8*(m+3)+H) r N X).card:ℝ)/(X:ℝ) ≤
      jointWarmBudget m d/Real.sqrt (H:ℝ)+2*(2:ℝ)^(8*(m+3)+H)/(X:ℝ) := by
  let n := nDepth d
  have h4 : 4 ≤ n := by dsimp [n,nDepth];omega
  have hn : n%2=0 := by dsimp [n,nDepth];omega
  have hn' : d+18≤n := by dsimp [n,nDepth];omega
  have hr' : n+d+64≤r := hr
  have hroom : n≤a r := by unfold a;omega
  let L := physicalFailures (fun i => 3^(a (PurePreparedDensityFiniteNow.grade m r N i)-4)-1)
      (fun i => 3^(a (PurePreparedDensityFiniteNow.grade m r N i)-n)-1) (m+3+(8*(m+3)+H)) X
  let U := physicalFailures (fun i => 3^(b (PurePreparedDensityFiniteNow.grade m r N i))-17)
      (fun i => 3^(b (PurePreparedDensityFiniteNow.grade m r N i))-1) (m+3+(8*(m+3)+H)) X
  have hl : (L.card:ℝ)/(X:ℝ) ≤ warmBudget m (n-4)/Real.sqrt (H:ℝ)+(2:ℝ)^(8*(m+3)+H)/(X:ℝ) :=
    lower_count m H r N X n h4 hroom hN hH hX
  have hu : (U.card:ℝ)/(X:ℝ) ≤ warmBudget m 0/Real.sqrt (H:ℝ)+(2:ℝ)^(8*(m+3)+H)/(X:ℝ) :=
    upper_count m H r N X hN hH hX
  have hsub : missing d m (8*(m+3)+H) r N X ⊆ L∪U := by
    intro i hi
    obtain ⟨hir,hbad⟩ := Finset.mem_filter.mp hi
    by_contra hno
    have hL : i∉L := fun h => hno (Finset.mem_union_left _ h)
    have hU : i∉U := fun h => hno (Finset.mem_union_right _ h)
    have lo : shortcutStep^[m+3+(8*(m+3)+H)] (3^(a (PurePreparedDensityFiniteNow.grade m r N i)-4)-1)=
      shortcutStep^[m+3+(8*(m+3)+H)] (3^(a (PurePreparedDensityFiniteNow.grade m r N i)-n)-1) := by
        by_contra hne
        exact hL (Finset.mem_filter.mpr ⟨hir,hne⟩)
    have up : shortcutStep^[m+3+(8*(m+3)+H)] (3^(b (PurePreparedDensityFiniteNow.grade m r N i))-17)=
      shortcutStep^[m+3+(8*(m+3)+H)] (3^(b (PurePreparedDensityFiniteNow.grade m r N i))-1) := by
        by_contra hne
        exact hU (Finset.mem_filter.mpr ⟨hir,hne⟩)
    have ht : n+d+64≤PurePreparedDensityFiniteNow.grade m r N i := by unfold PurePreparedDensityFiniteNow.grade;omega
    exact hbad (buy d n (PurePreparedDensityFiniteNow.grade m r N i) (m+(8*(m+3)+H)) (m+3+(8*(m+3)+H)) (m+3+(8*(m+3)+H))
      hd hn hn' ht (by omega) (by omega) lo up)
  have hcard : (missing d m (8*(m+3)+H) r N X).card ≤ L.card+U.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : ((missing d m (8*(m+3)+H) r N X).card:ℝ) ≤ (L.card:ℝ)+(U.card:ℝ) := by exact_mod_cast hcard
  have hxR : (0:ℝ) < X := by exact_mod_cast hX
  have hm := div_le_div_of_nonneg_right hcardR hxR.le
  rw [add_div] at hm
  have hj : n-4 ≤ d+15 := by dsimp [n,nDepth];omega
  have hjR : ((n-4:ℕ):ℝ) ≤ (d:ℝ)+15 := by exact_mod_cast hj
  have hb : warmBudget m (n-4)+warmBudget m 0 ≤ jointWarmBudget m d := by
    rw [warmBudget_linear]
    unfold jointWarmBudget
    linarith
  have hs := div_le_div_of_nonneg_right hb (Real.sqrt_nonneg (H:ℝ))
  rw [add_div] at hs
  calc
    _ ≤ (L.card:ℝ)/(X:ℝ)+(U.card:ℝ)/(X:ℝ) := hm
    _ ≤ (warmBudget m (n-4)/Real.sqrt (H:ℝ)+(2:ℝ)^(8*(m+3)+H)/(X:ℝ))+
        (warmBudget m 0/Real.sqrt (H:ℝ)+(2:ℝ)^(8*(m+3)+H)/(X:ℝ)) := add_le_add hl hu
    _ = (warmBudget m (n-4)/Real.sqrt (H:ℝ)+warmBudget m 0/Real.sqrt (H:ℝ))+
        2*(2:ℝ)^(8*(m+3)+H)/(X:ℝ) := by ring
    _ ≤ _ := add_le_add hs (le_refl _)

/-- Arbitrary initial segments. Discard only cutoff(d) indices,
then apply the uniform actual tail bound on the shifted progression. -/
theorem warm_finite_density_bound (d m H r N X : ℕ) (hd : 2 ≤ d) (hN : N%2=1)
    (hH : 0 < H) (hX : cutoff d < X) :
    ((missing d m (8*(m+3)+H) r N X).card:ℝ)/(X:ℝ) ≤
      (cutoff d:ℝ)/(X:ℝ)+jointWarmBudget m d/Real.sqrt (H:ℝ)+2*(2:ℝ)^(8*(m+3)+H)/((X-cutoff d:ℕ):ℝ) := by
  let C := cutoff d
  let Y := X-C
  let r' := PurePreparedDensityFiniteNow.grade m r N C
  have hY : 0 < Y := by dsimp [Y,C];omega
  have hNpos : 0 < N := by omega
  have hP : 1 ≤ (2:ℕ)^m*N := by
    have hp : 0 < (2:ℕ)^m*N := by positivity
    omega
  have hroom : cutoff d ≤ r' := by
    have hp : C ≤ (2:ℕ)^m*N*C := by
      simpa only [one_mul] using Nat.mul_le_mul_right C hP
    change C ≤ r+2^m*N*C
    omega
  let bad := missing d m (8*(m+3)+H) r N X
  let late := missing d m (8*(m+3)+H) r' N Y
  have hsub : bad ⊆ Finset.range C ∪ late.image (fun i => C+i) := by
    intro i hi
    obtain ⟨hix,hbad⟩ := Finset.mem_filter.mp hi
    by_cases h : i<C
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
    · have hCi : C ≤ i := by omega
      have hiy : i-C<Y := by dsimp [Y];have hh := Finset.mem_range.mp hix;omega
      have he : PurePreparedDensityFiniteNow.grade m r' N (i-C)=PurePreparedDensityFiniteNow.grade m r N i := by
        dsimp [r',PurePreparedDensityFiniteNow.grade]
        rw [Nat.add_assoc,←Nat.mul_add,show C+(i-C) = i by omega]
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨i-C,?_,by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiy,by
        change ¬ ClockReady d (m+(8*(m+3)+H)) (PurePreparedDensityFiniteNow.grade m r' N (i-C))
        rw [he]
        exact hbad⟩
  have hc : bad.card ≤ C+late.card := by
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h
    exact h.trans (Nat.add_le_add_left Finset.card_image_le _)
  have hcR : (bad.card:ℝ) ≤ (C:ℝ)+(late.card:ℝ) := by exact_mod_cast hc
  have hXR : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hYR : (0:ℝ) < Y := by exact_mod_cast hY
  have hYX : (Y:ℝ) ≤ X := by exact_mod_cast (Nat.sub_le X C)
  have hm := div_le_div_of_nonneg_right hcR hXR.le
  rw [add_div] at hm
  have hlate := warm_ready_on_tail d m H r' N Y hd hroom hN hH hY
  have hh := div_le_div_of_nonneg_left (show (0:ℝ) ≤ late.card by positivity) hYR hYX
  change (bad.card:ℝ)/(X:ℝ) ≤ (C:ℝ)/(X:ℝ)+jointWarmBudget m d/Real.sqrt (H:ℝ)+2*(2:ℝ)^(8*(m+3)+H)/(Y:ℝ)
  linarith

/-- Quantitative dyadic block form, uniform even for growing shrink d. -/
theorem warm_dyadic_block_bound_aux (d m H r N X : ℕ) (hd : 2 ≤ d) (hN : N%2=1)
    (hH : 0 < H) (hX : (2:ℕ)^(2*(8*(m+3)+H)) ≤ X) (hC : cutoff d ≤ 2^(8*(m+3)+H)) :
    ((missing d m (8*(m+3)+H) r N X).card:ℝ)/(X:ℝ) ≤ jointWarmBudget m d/Real.sqrt (H:ℝ)+5/(2:ℝ)^(8*(m+3)+H) := by
  let P := (2:ℝ)^(8*(m+3)+H)
  have hp : 0 < P := by dsimp [P];positivity
  have hp2 : 2 ≤ P := by
    dsimp [P]
    calc
      (2:ℝ)=2^1 := by norm_num
      _≤2^(8*(m+3)+H) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcR : (cutoff d:ℝ) ≤ P := by dsimp [P];exact_mod_cast hC
  have hprod : (2:ℕ)^(8*(m+3)+H)*2^(8*(m+3)+H) ≤ X := by
    rw [←pow_add,show (8*(m+3)+H)+(8*(m+3)+H)=2*(8*(m+3)+H) by omega]
    exact hX
  have hxR : P*P ≤ (X:ℝ) := by dsimp [P];exact_mod_cast hprod
  have hpp : 2*P ≤ P*P := mul_le_mul_of_nonneg_right hp2 hp.le
  have hXR : (0:ℝ) < X := by linarith
  have hXCR : (cutoff d:ℝ) < X := by linarith
  have hXC : cutoff d < X := by exact_mod_cast hXCR
  have hY : ((X-cutoff d:ℕ):ℝ)=(X:ℝ)-(cutoff d:ℝ) := Nat.cast_sub hXC.le
  have hYR : (0:ℝ) < ((X-cutoff d:ℕ):ℝ) := by rw [hY];linarith
  have hc : (cutoff d:ℝ)/(X:ℝ) ≤ 1/P := by
    apply (div_le_div_iff₀ hXR hp).2
    linarith [mul_le_mul_of_nonneg_right hcR hp.le]
  have hw : 2*P/((X-cutoff d:ℕ):ℝ) ≤ 4/P := by
    apply (div_le_div_iff₀ hYR hp).2
    rw [hY]
    nlinarith
  have hb := warm_finite_density_bound d m H r N X hd hN hH hXC
  change _ ≤ _+_+2*P/((X-cutoff d:ℕ):ℝ) at hb
  change _ ≤ _+5/P
  have he : 1/P+4/P=5/P := by ring
  linarith

/-- The total residual horizon Q is unchanged. The warm phase consumes
at most half of Q; this yields a linear conditioning budget. -/
theorem warm_dyadic_block_bound (d m Q r N X : ℕ)
    (hd : 2 ≤ d) (hN : N%2=1) (hQ : 16*(m+3) ≤ Q)
    (hX : (2:ℕ)^(2*Q) ≤ X) (hC : cutoff d ≤ 2^Q) :
    ((missing d m Q r N X).card:ℝ)/(X:ℝ) ≤
      2*jointWarmBudget m d/Real.sqrt (Q:ℝ)+5/(2:ℝ)^Q := by
  let H := Q-8*(m+3)
  have hH : 0 < H := by dsimp [H]; omega
  have hrel : 8*(m+3)+H=Q := by dsimp [H]; omega
  have h := warm_dyadic_block_bound_aux d m H r N X hd hN hH
    (by rw [hrel]; exact hX) (by rw [hrel]; exact hC)
  rw [hrel] at h
  have hQR : (0:ℝ)<Q := by exact_mod_cast (show 0<Q by omega)
  have hHR : (0:ℝ)<H := by exact_mod_cast hH
  have h1 : (Q:ℝ) ≤ 4*(H:ℝ) := by exact_mod_cast (show Q≤4*H by omega)
  have hs : Real.sqrt (Q:ℝ) ≤ 2*Real.sqrt (H:ℝ) := by
    have ht := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at ht
    rw [show Real.sqrt (4:ℝ)=2 by norm_num] at ht
    exact ht
  have hB : 0 ≤ jointWarmBudget m d := by
    unfold jointWarmBudget warmBudget
    have hp : 0 < SymbolicCompactTrialNow.p := by unfold SymbolicCompactTrialNow.p; positivity
    have hk : 0 ≤ SymbolicCompactTrialNow.K := by unfold SymbolicCompactTrialNow.K; positivity
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (add_nonneg
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num))
        (div_nonneg (add_nonneg (by norm_num) hk) hp.le)))) (by norm_num)
  have hdiv : jointWarmBudget m d/Real.sqrt (H:ℝ) ≤
      2*jointWarmBudget m d/Real.sqrt (Q:ℝ) := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.2 hHR) (Real.sqrt_pos.2 hQR)).2
    have ht := mul_le_mul_of_nonneg_left hs hB
    nlinarith only [ht]
  linarith only [h,hdiv]

#print axioms warm_finite_density_bound
#print axioms warm_dyadic_block_bound
end
end CollatzConjecture.PurePreparedWarmDensityNow
