import Collatz.Community.Ledger.PurePreparedWarmDensityNow
import Collatz.Community.Ledger.PurePreparedDensityGrowingNow
namespace CollatzConjecture.PurePreparedWarmGrowingNow
open PurePreparedDensityFiniteNow PurePreparedDensityGrowingNow
open PreparedActualWarmTailNow PurePreparedWarmDensityNow
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

private theorem pow_ge (Q : ℕ) : Q ≤ (2:ℕ)^Q := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [pow_succ]
    have hp : 0<(2:ℕ)^Q := by positivity
    omega

/-- A single epsilon threshold works for changing conditioning depth, shrink,
offset and odd stride. -/
theorem warm_growing_epsilon (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Q0 : ℕ, ∀ m d Q r N X : ℕ,
      2 ≤ d → N%2=1 → Q0 ≤ Q → (2:ℕ)^(2*Q) ≤ X →
      ((m+d+1:ℕ):ℝ) ≤ δ*Real.sqrt (Q:ℝ) →
      ((missing d m Q r N X).card:ℝ)/(X:ℝ) < ε := by
  let c : ℝ := 4*warmBudget 0 0+570
  let δ : ℝ := min 1 (ε/2736)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε/2736 := min_le_right _ _
  obtain ⟨s,hs⟩ := exists_nat_gt (max (1:ℝ) (4*c/ε))
  obtain ⟨T,hT⟩ := exists_nat_gt (max (1:ℝ) (20/ε))
  have hs2 : 4*c/ε < (s:ℝ) := (le_max_right _ _).trans_lt hs
  have hT2 : 20/ε < (T:ℝ) := (le_max_right _ _).trans_lt hT
  refine ⟨δ,hδ,s^2+T+1024,?_⟩
  intro m d Q r N X hd hN hQ hX hgrow
  have hQbig : 1024 ≤ Q := by omega
  have hQR : (1024:ℝ) ≤ Q := by exact_mod_cast hQbig
  let R := Real.sqrt (Q:ℝ)
  have hR : 0 < R := Real.sqrt_pos.2 (by linarith)
  have hR32 : 32 ≤ R := by
    calc
      (32:ℝ)=Real.sqrt 1024 := by
        rw [show (1024:ℝ)=32^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤32)]
      _ ≤ R := Real.sqrt_le_sqrt hQR
  have hR2 : R^2=(Q:ℝ) := Real.sq_sqrt (by positivity)
  have hRQ : 32*R ≤ (Q:ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR32) hR.le,hR2]
  change ((m+d+1:ℕ):ℝ) ≤ δ*R at hgrow
  push_cast at hgrow
  have hsum : (m:ℝ)+(d:ℝ)+1 ≤ R := by
    have hh := mul_le_mul_of_nonneg_right hδ1 hR.le
    linarith
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hcond : 16*(m+3) ≤ Q := by
    have hm : 16*((m:ℝ)+3) ≤ (Q:ℝ) := by linarith
    exact_mod_cast hm
  have hdQ : d ≤ Q := by
    have hh : (d:ℝ) ≤ Q := by linarith [show (0:ℝ) ≤ m by positivity]
    exact_mod_cast hh
  have hC := cutoff_room d Q hdQ (by omega)
  have hsQ : (s:ℝ)^2 ≤ (Q:ℝ) := by exact_mod_cast (show s^2≤Q by omega)
  have hS : (s:ℝ) ≤ R := by
    calc
      (s:ℝ)=Real.sqrt ((s:ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ R := Real.sqrt_le_sqrt hsQ
  have hTQ : T≤Q := by omega
  have hTR : (T:ℝ) ≤ (2:ℝ)^Q := by exact_mod_cast hTQ.trans (pow_ge Q)
  have hpart1 : (38*(d:ℝ)+684*(m:ℝ))/R ≤ ε/4 := by
    apply (div_le_iff₀ hR).2
    have hh := mul_le_mul_of_nonneg_right hδ2 hR.le
    linarith [show (0:ℝ) ≤ d by positivity]
  have hpart2 : c/R < ε/4 := by
    apply (div_lt_iff₀ hR).2
    have hh := (div_lt_iff₀ hε).1 hs2
    have hS' := mul_le_mul_of_nonneg_right hS hε.le
    linarith
  have hpart3 : 5/(2:ℝ)^Q < ε/4 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<2^Q)).2
    have hh := (div_lt_iff₀ hε).1 hT2
    have hT' := mul_le_mul_of_nonneg_right hTR hε.le
    linarith
  have hb := warm_dyadic_block_bound d m Q r N X hd hN hcond hX hC
  have heq : 2*jointWarmBudget m d=38*(d:ℝ)+684*(m:ℝ)+c := by
    unfold jointWarmBudget c warmBudget
    push_cast
    ring
  rw [heq,add_div] at hb
  change _ ≤ (38*(d:ℝ)+684*(m:ℝ))/R+c/R+5/(2:ℝ)^Q at hb
  linarith

theorem warm_growing_density_one (m d : ℕ→ℕ)
    (hd : ∀ X, 2 ≤ d X)
    (ho : ∀ δ : ℝ, 0 < δ → ∃ Y : ℕ, ∀ X : ℕ, Y ≤ X →
      ((m X+d X+1:ℕ):ℝ) ≤ δ*Real.sqrt (blockClock X:ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℕ, ∀ r N X : ℕ, N%2=1 → Y ≤ X →
      ((missing (d X) (m X) (blockClock X) r N X).card:ℝ)/(X:ℝ) < ε := by
  obtain ⟨δ,hδ,Q0,hbound⟩ := warm_growing_epsilon ε hε
  obtain ⟨Y0,hy⟩ := ho δ hδ
  refine ⟨max Y0 (2^(2*Q0)),?_⟩
  intro r N X hN hX
  have h0 : Y0 ≤ X := (le_max_left _ _).trans hX
  have h1 : (2:ℕ)^(2*Q0) ≤ X := (le_max_right _ _).trans hX
  have hx0 : 0 < X := (show 0<(2:ℕ)^(2*Q0) by positivity).trans_le h1
  exact hbound (m X) (d X) (blockClock X) r N X (hd X) hN
    (blockClock_ge Q0 X h1) (blockClock_spec X hx0).1 (hy X h0)
#print axioms warm_growing_epsilon
#print axioms warm_growing_density_one
end
end CollatzConjecture.PurePreparedWarmGrowingNow
