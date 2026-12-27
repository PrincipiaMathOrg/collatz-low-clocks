import Collatz.Community.Ledger.PurePreparedDensityFiniteNow
namespace CollatzConjecture.PurePreparedDensityGrowingNow
open PurePreparedDensityFiniteNow PreparedActualTailNow
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
private theorem four_step (H : ℕ) : (2:ℕ)^(2*(H+1))=4*2^(2*H) := by
  rw [show 2*(H+1)=2*H+2 by omega,pow_add]
  norm_num  <;> ring
theorem block_exists (X : ℕ) (hX : 0 < X) :
    ∃ H : ℕ, (2:ℕ)^(2*H)  ≤  X ∧ X < 2^(2*(H+1)) := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hs : X < 4
    · exact ⟨0,by norm_num;omega,by norm_num;omega⟩
    · let Y := X/4
      have hY0 : 0 < Y := by dsimp [Y];omega
      have hYX : Y < X := by dsimp [Y];omega
      obtain ⟨H,hlo,hhi⟩ := ih Y hYX hY0
      refine ⟨H+1,?_,?_⟩
      · rw [four_step]
        dsimp [Y] at hlo
        omega
      · rw [four_step]
        dsimp [Y] at hhi
        omega
def blockClock (X : ℕ) : ℕ :=
  if h : 0 < X then Classical.choose (block_exists X h) else 0
theorem blockClock_spec (X : ℕ) (hX : 0 < X) :
    (2:ℕ)^(2*blockClock X)  ≤  X ∧ X < 2^(2*(blockClock X+1)) := by
  unfold blockClock
  rw [dif_pos hX]
  exact Classical.choose_spec (block_exists X hX)
theorem blockClock_ge (H X : ℕ) (h : (2:ℕ)^(2*H)  ≤  X) : H ≤ blockClock X := by
  have hp : 0 < (2:ℕ)^(2*H) := by positivity
  obtain ⟨_,hu⟩ := blockClock_spec X (hp.trans_le h)
  by_contra hn
  have he : 2*(blockClock X+1) ≤ 2*H := by omega
  have hh := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) he
  omega
private theorem pow_room (j : ℕ) : 2*(8+j)+83  ≤  (2:ℕ)^(8+j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 8+(j+1)=8+j+1 by omega, pow_succ]
    omega
theorem cutoff_room (d H : ℕ) (hd : d ≤ H) (hH : 8 ≤ H) : cutoff d ≤ 2^H := by
  have hp := pow_room (H-8)
  rw [show 8+(H-8)=H by omega] at hp
  unfold cutoff nDepth
  omega
theorem growing_dyadic_epsilon (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ H0 : ℕ, ∀ d H r N X : ℕ,
      2 ≤ d → N%2=1 → H0 ≤ H → (2:ℕ)^(2*H) ≤ X →
      (d:ℝ) ≤ δ*Real.sqrt (H:ℝ) →
      ((missing d m H r N X).card:ℝ)/(X:ℝ) < ε := by
  let c : ℝ := 2*budget m 0+285
  let δ : ℝ := min 1 (ε/76)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε/76 := min_le_right _ _
  obtain ⟨s,hs⟩ := exists_nat_gt (max (1:ℝ) (4*c/ε))
  obtain ⟨T,hT⟩ := exists_nat_gt (max (1:ℝ) (20/ε))
  have hs1 : (1:ℝ) < s := (le_max_left _ _).trans_lt hs
  have hs2 : 4*c/ε < (s:ℝ) := (le_max_right _ _).trans_lt hs
  have hT1 : (1:ℝ) < T := (le_max_left _ _).trans_lt hT
  have hT2 : 20/ε < (T:ℝ) := (le_max_right _ _).trans_lt hT
  refine ⟨δ,hδ,s^2+T+8,?_⟩
  intro d H r N X hd hN hH hX hgrow
  have hH8 : 8 ≤ H := by omega
  have hHpos : 0 < H := by omega
  have hHR : (0:ℝ) < H := by exact_mod_cast hHpos
  have hHR1 : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hsH : s^2 ≤ H := by omega
  have hsHr : (s:ℝ)^2 ≤ (H:ℝ) := by exact_mod_cast hsH
  have hS : (s:ℝ) ≤ Real.sqrt (H:ℝ) := by
    calc
      (s:ℝ)=Real.sqrt ((s:ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (H:ℝ) := Real.sqrt_le_sqrt hsHr
  have hroot : 0 < Real.sqrt (H:ℝ) := Real.sqrt_pos.2 hHR
  have hrootH : Real.sqrt (H:ℝ) ≤ (H:ℝ) := by
    calc
      Real.sqrt (H:ℝ) ≤ Real.sqrt ((H:ℝ)^2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hHR1) hHR.le])
      _=(H:ℝ) := Real.sqrt_sq hHR.le
  have hdH : d ≤ H := by
    have h := mul_le_mul_of_nonneg_right hδ1 hroot.le
    have hdR : (d:ℝ) ≤ (H:ℝ) := by linarith
    exact_mod_cast hdR
  have hC := cutoff_room d H hdH hH8
  have hpow : H ≤ (2:ℕ)^H := by
    have hh := pow_room (H-8)
    rw [show 8+(H-8)=H by omega] at hh
    omega
  have hTR : (T:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast (show T ≤ (2:ℕ)^H by omega)
  have hpowR : (0:ℝ) < (2:ℝ)^H := by positivity
  have hpart1 : 19*(d:ℝ)/Real.sqrt (H:ℝ) ≤ ε/4 := by
    apply (div_le_iff₀ hroot).2
    have h := mul_le_mul_of_nonneg_right hδ2 hroot.le
    linarith
  have hpart2 : c/Real.sqrt (H:ℝ) < ε/4 := by
    apply (div_lt_iff₀ hroot).2
    have h := (div_lt_iff₀ hε).1 hs2
    have hh := mul_le_mul_of_nonneg_right hS hε.le
    linarith
  have hpart3 : 5/(2:ℝ)^H < ε/4 := by
    apply (div_lt_iff₀ hpowR).2
    have h := (div_lt_iff₀ hε).1 hT2
    have hh := mul_le_mul_of_nonneg_right hTR hε.le
    linarith
  have hb := finite_dyadic_block_bound d m H r N X hd hN hHpos hX hC
  have heq : jointBudget m d=19*(d:ℝ)+c := by unfold jointBudget c;ring
  rw [heq,add_div] at hb
  linarith
theorem growing_density_one (m : ℕ) (d : ℕ→ℕ)
    (hd : ∀ X, 2 ≤ d X)
    (ho : ∀ δ : ℝ, 0 < δ → ∃ Y : ℕ, ∀ X : ℕ, Y ≤ X →
      (d X:ℝ) ≤ δ*Real.sqrt (blockClock X:ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℕ, ∀ r N X : ℕ, N%2=1 → Y ≤ X →
      ((missing (d X) m (blockClock X) r N X).card:ℝ)/(X:ℝ) < ε := by
  obtain ⟨δ,hδ,H0,hbound⟩ := growing_dyadic_epsilon m ε hε
  obtain ⟨Y0,hy⟩ := ho δ hδ
  refine ⟨max Y0 (2^(2*H0)),?_⟩
  intro r N X hN hX
  have h0 : Y0 ≤ X := (le_max_left _ _).trans hX
  have h1 : (2:ℕ)^(2*H0) ≤ X := (le_max_right _ _).trans hX
  have hx0 : 0 < X := (show 0 < (2:ℕ)^(2*H0) by positivity).trans_le h1
  exact hbound (d X) (blockClock X) r N X (hd X) hN (blockClock_ge H0 X h1)
    (blockClock_spec X hx0).1 (hy X h0)
#print axioms blockClock_spec
#print axioms growing_dyadic_epsilon
#print axioms growing_density_one
end
end CollatzConjecture.PurePreparedDensityGrowingNow
