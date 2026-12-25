import Collatz.Community.Ledger.PreparedActualWarmCylinderNow
import Collatz.Community.Ledger.PurePreparedWarmDensityNow

namespace CollatzConjecture.PurePreparedWarmCylinderNow
open Function Classical
open PureIntegerRelayTail (a)
open PureUpperMersenneEntry (b)
open PurePreparedAllDepthLinear (ClockReady)
open PreparedActualWarmTailNow PreparedActualWarmCylinderNow
open PurePreparedDensityFiniteNow (nDepth cutoff)
open PurePreparedWarmDensityNow (jointWarmBudget)
open private buy from Collatz.Community.Ledger.PurePreparedAllDepthLinear
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

private abbrev grade := PurePreparedDensityFiniteNow.grade

private theorem lower_cylinders (m H r N n : ℕ) (hn : 4 ≤ n)
    (hr : n ≤ a r) (hN : N%2=1) (hH : 0 < H) :
    ∃ R : Finset ℕ, (∀ j ∈ R, j < 2^(8*(m+3)+H)) ∧
      (R.card:ℝ)/(2:ℝ)^(8*(m+3)+H) ≤ warmBudget m (n-4)/Real.sqrt (H:ℝ) ∧
      ∀ i : ℕ, i%2^(8*(m+3)+H) ∉ R →
        shortcutStep^[m+3+(8*(m+3)+H)] (3^(a (grade m r N i)-4)-1) =
        shortcutStep^[m+3+(8*(m+3)+H)] (3^(a (grade m r N i)-n)-1) := by
  obtain ⟨R,hR,hB,hgood⟩ := prepared_warm_cylinders
    (3^66) ((3^66-1)/8) (a r-4) (a r-n) 1 1 m (n-4) 0 N H
    (by decide +kernel) (by decide +kernel)
    (by
      have hh : 0 < (3:ℕ)^(a r-4) := by positivity
      omega)
    (by
      have hh : 0 < (3:ℕ)^(a r-n) := by positivity
      omega)
    (by decide) (by decide) (by omega) (by omega) hN hH
  refine ⟨R,hR,hB,?_⟩
  intro i hi
  have he1 : a (grade m r N i)-4=a r-4+66*(2^m*(0+N*i)) := by
    have hg : grade m r N i=r+2^m*(N*i) := by unfold grade PurePreparedDensityFiniteNow.grade;ring
    rw [hg,zero_add]
    unfold a at *
    omega
  have he2 : a (grade m r N i)-n=a r-n+66*(2^m*(0+N*i)) := by
    have hg : grade m r N i=r+2^m*(N*i) := by unfold grade PurePreparedDensityFiniteNow.grade;ring
    rw [hg,zero_add]
    unfold a at *
    omega
  have e1 : (3:ℕ)^(a (grade m r N i)-4)-1 =
      3^(a r-4)*(3^66)^(2^m*(0+N*i))-1 := by rw [he1,pow_add,pow_mul]
  have e2 : (3:ℕ)^(a (grade m r N i)-n)-1 =
      3^(a r-n)*(3^66)^(2^m*(0+N*i))-1 := by rw [he2,pow_add,pow_mul]
  rw [e1,e2]
  exact hgood i hi

private theorem upper_cylinders (m H r N : ℕ) (hN : N%2=1) (hH : 0 < H) :
    ∃ R : Finset ℕ, (∀ j ∈ R, j < 2^(8*(m+3)+H)) ∧
      (R.card:ℝ)/(2:ℝ)^(8*(m+3)+H) ≤ warmBudget m 0/Real.sqrt (H:ℝ) ∧
      ∀ i : ℕ, i%2^(8*(m+3)+H) ∉ R →
        shortcutStep^[m+3+(8*(m+3)+H)] (3^(b (grade m r N i))-17) =
        shortcutStep^[m+3+(8*(m+3)+H)] (3^(b (grade m r N i))-1) := by
  have h17 : 17 ≤ (3:ℕ)^(b r) := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) (show 3≤b r by unfold b;omega)
    omega
  obtain ⟨R,hR,hB,hgood⟩ := prepared_warm_cylinders
    (3^42) ((3^42-1)/8) (b r) (b r) 17 1 m 0 0 N H
    (by decide +kernel) (by decide +kernel) h17
    (by
      have hh : 0 < (3:ℕ)^(b r) := by positivity
      omega)
    (by decide) (by decide) (by omega) (by omega) hN hH
  refine ⟨R,hR,hB,?_⟩
  intro i hi
  have he : b (grade m r N i)=b r+42*(2^m*(0+N*i)) := by
    unfold grade PurePreparedDensityFiniteNow.grade b
    ring
  have e : (3:ℕ)^(b (grade m r N i)) =
      3^(b r)*(3^42)^(2^m*(0+N*i)) := by rw [he,pow_add,pow_mul]
  rw [e]
  exact hgood i hi

/-- The residue set is fixed at the given parameters and works for all indices. -/
theorem warm_cylinder_cover (d m H r N : ℕ) (hd : 2 ≤ d)
    (hr : cutoff d ≤ r) (hN : N%2=1) (hH : 0 < H) :
    ∃ R : Finset ℕ, (∀ j∈R, j<2^(8*(m+3)+H)) ∧
      (R.card:ℝ)/(2:ℝ)^(8*(m+3)+H) ≤ jointWarmBudget m d/Real.sqrt (H:ℝ) ∧
      ∀ i : ℕ, i%2^(8*(m+3)+H)∉R →
        ClockReady d (m+(8*(m+3)+H)) (grade m r N i) := by
  let n := nDepth d
  have h4 : 4 ≤ n := by dsimp [n,nDepth];omega
  have hn : n%2=0 := by dsimp [n,nDepth];omega
  have hn' : d+18≤n := by dsimp [n,nDepth];omega
  have hr' : n+d+64≤r := hr
  have hroom : n≤a r := by unfold a;omega
  obtain ⟨L,hL,hl,hlo⟩ := lower_cylinders m H r N n h4 hroom hN hH
  obtain ⟨U,hU,hu,hup⟩ := upper_cylinders m H r N hN hH
  refine ⟨L∪U,?_,?_,?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hj|hj
    · exact hL j hj
    · exact hU j hj
  · have hc : ((L∪U).card:ℝ) ≤ (L.card:ℝ)+(U.card:ℝ) := by exact_mod_cast Finset.card_union_le L U
    have hm := div_le_div_of_nonneg_right hc (show (0:ℝ)≤(2:ℝ)^(8*(m+3)+H) by positivity)
    rw [add_div] at hm
    have hj : n-4≤d+15 := by dsimp [n,nDepth];omega
    have hjR : ((n-4:ℕ):ℝ)≤(d:ℝ)+15 := by exact_mod_cast hj
    have hb : warmBudget m (n-4)+warmBudget m 0 ≤ jointWarmBudget m d := by
      rw [warmBudget_linear]
      unfold jointWarmBudget
      linarith
    have hs := div_le_div_of_nonneg_right hb (Real.sqrt_nonneg (H:ℝ))
    rw [add_div] at hs
    linarith only [hm,hl,hu,hs]
  · intro i hi
    have lgood := hlo i (fun h => hi (Finset.mem_union_left _ h))
    have ugood := hup i (fun h => hi (Finset.mem_union_right _ h))
    have ht : n+d+64≤grade m r N i := by unfold grade PurePreparedDensityFiniteNow.grade;omega
    exact buy d n (grade m r N i) (m+(8*(m+3)+H)) (m+3+(8*(m+3)+H)) (m+3+(8*(m+3)+H))
      hd hn hn' ht (by omega) (by omega) lgood ugood

/-- Full tail cylinders at the unchanged total residual clock Q. -/
theorem whole_tail_cylinders (d m Q r N : ℕ) (hd : 2 ≤ d)
    (hr : cutoff d ≤ r) (hN : N%2=1) (hQ : 16*(m+3) ≤ Q) :
    ∃ R : Finset ℕ, (∀ j∈R, j<2^Q) ∧
      (R.card:ℝ)/(2:ℝ)^Q ≤ 2*jointWarmBudget m d/Real.sqrt (Q:ℝ) ∧
      ∀ i : ℕ, i%2^Q∉R → ClockReady d (m+Q) (grade m r N i) := by
  let H := Q-8*(m+3)
  have hH : 0<H := by dsimp [H];omega
  have hrel : 8*(m+3)+H=Q := by dsimp [H];omega
  obtain ⟨R,hR,hB,hgood⟩ := warm_cylinder_cover d m H r N hd hr hN hH
  rw [hrel] at hR hB hgood
  have hQR : (0:ℝ)<Q := by exact_mod_cast (show 0<Q by omega)
  have hHR : (0:ℝ)<H := by exact_mod_cast hH
  have h1 : (Q:ℝ) ≤ 4*(H:ℝ) := by exact_mod_cast (show Q≤4*H by omega)
  have hs : Real.sqrt (Q:ℝ) ≤ 2*Real.sqrt (H:ℝ) := by
    have ht := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at ht
    rw [show Real.sqrt (4:ℝ)=2 by norm_num] at ht
    exact ht
  have hB0 : 0 ≤ jointWarmBudget m d := by
    have h0 : (0:ℝ) ≤ jointWarmBudget m d/Real.sqrt (H:ℝ) :=
      (div_nonneg (Nat.cast_nonneg R.card) (by positivity : (0:ℝ)≤(2:ℝ)^Q)).trans hB
    have h := (le_div_iff₀ (Real.sqrt_pos.2 hHR)).1 h0
    simpa only [zero_mul] using h
  have hdiv : jointWarmBudget m d/Real.sqrt (H:ℝ) ≤
      2*jointWarmBudget m d/Real.sqrt (Q:ℝ) := by
    apply (div_le_div_iff₀ (Real.sqrt_pos.2 hHR) (Real.sqrt_pos.2 hQR)).2
    have ht := mul_le_mul_of_nonneg_left hs hB0
    nlinarith only [ht]
  exact ⟨R,hR,hB.trans hdiv,hgood⟩

#print axioms warm_cylinder_cover
#print axioms whole_tail_cylinders
end
end CollatzConjecture.PurePreparedWarmCylinderNow
