import Collatz.Community.Ledger.Minima181MatrixData
import Collatz.Community.Ledger.Minima181ElementaryMatrix
import Collatz.Community.Ledger.Minima181PhysicalDomain

/-! Actual-run soundness for two regimes of the COMPLETE frozen181 matrix.
The original low-rho elementary estimate and cofactor/peak identities are
imported unchanged. Literal sparse identity connects the earlier13924
entry proofs to the complete matrix. All remaining cells are isolated as
the high-rho, zero-sparse branch, not assumed to satisfy a matrix bound.
No F71, height/count, prime/Padé, supplied Growth or matrix premise is
used on the discharged branches. Full1.40117/profile validity remains
open. All original authors retain their mathematics/credits. GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181MatrixActual
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open CompleteRunNormalization Minima181ActualStates
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section

/-- The existing elementary envelope supplies an exact per-cell rho cutoff.
This is a refinement of the original exterior test, not a new analytic method. -/
def rhoCut (i k : Fin 171) : ℝ :=
  ((Minima181MatrixData.entry i k:ℝ)/(2:ℝ)^40)/(Minima181ElementaryData.gamma i:ℝ)

theorem gamma_pos (i : Fin 171) : 0<(Minima181ElementaryData.gamma i:ℝ) := by
  rw [Minima181ElementaryData.gamma_real]
  have hn : 0≤1-lower i := by
    have hh := bin_bounds i
    linarith only [hh.2.1,hh.2.2]
  have ht : 0≤(deltaHi:ℝ)-1 := by
    have h := delta_bounds.2
    have h' := theta_bounds.1
    change theta≤(deltaHi:ℝ) at h
    linarith
  have hm := mul_nonneg ht hn
  linarith

theorem rhoCut_ge (i k : Fin 171) : (7/10:ℝ)≤rhoCut i k := by
  apply (le_div_iff₀ (gamma_pos i)).mpr
  exact (Minima181MatrixData.low_real_bound i).trans
    (Minima181MatrixData.minimum_le_entry i k)

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

/-- Every retained sparse proof is now a statement about the full frozen matrix. -/
theorem elementary (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j)
    (hc : 0<Minima181ElementaryData.entry (phaseState w ha hd hi s b)
      (phaseState w ha hd hi s j)) :
    height w s j≤
      ((Minima181MatrixData.entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j):ℝ)/
        (2:ℝ)^40)*height w s b := by
  have h := Minima181ElementaryMatrix.actual_entry_bound w ha hd hi s he hc
  have heq := Minima181MatrixData.sparse_identity
    (phaseState w ha hd hi s b) (phaseState w ha hd hi s j) hc
  rw [heq] at h
  exact h

/-- The uniform elementary exterior proves ALL frozen matrix entries when
rho<=.7, even for cells absent from the earlier sparse resource. -/
theorem low_rho (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j)
    (hrho : actualNuParameters w s b j 2≤(7/10:ℝ)) :
    height w s j≤
      ((Minima181MatrixData.entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j):ℝ)/
        (2:ℝ)^40)*height w s b := by
  let i := phaseState w ha hd hi s b
  let k := phaseState w ha hd hi s j
  have h := Minima181PhysicalDomain.low_rho_bound w ha hd hi s he hrho
  have htheta := delta_bounds.2
  change theta≤(deltaHi:ℝ) at htheta
  have hn : 0≤1-lower i := by
    have hh := bin_bounds i
    linarith only [hh.2.1,hh.2.2]
  have hcoef : 1+(theta-1)*(1-lower i)≤(Minima181ElementaryData.gamma i:ℝ) := by
    rw [Minima181ElementaryData.gamma_real]
    have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right htheta 1) hn
    linarith only [hm]
  have hfull : (7/10:ℝ)*(1+(theta-1)*(1-lower i))≤
      (Minima181MatrixData.entry i k:ℝ)/(2:ℝ)^40 :=
    (mul_le_mul_of_nonneg_left hcoef (by norm_num)).trans
      ((Minima181MatrixData.low_real_bound i).trans (Minima181MatrixData.minimum_le_entry i k))
  exact h.trans (mul_le_mul_of_nonneg_right hfull (actualClock_pos w hd _).le)

/-- The only unresolved actual full-matrix branch has rho>.7 and a zero
sparse cell. This reduction holds for every positive integral cycle edge,
without a valley-count or height restriction. -/
theorem covered_or_residual (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j) :
    (height w s j≤
      ((Minima181MatrixData.entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j):ℝ)/
        (2:ℝ)^40)*height w s b) ∨
    ((7/10:ℝ)<actualNuParameters w s b j 2 ∧
      Minima181ElementaryData.entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)=0) := by
  by_cases hrho : actualNuParameters w s b j 2≤(7/10:ℝ)
  · exact Or.inl (low_rho w ha hd hi s he hrho)
  · by_cases hc : 0<Minima181ElementaryData.entry
        (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)
    · exact Or.inl (elementary w ha hd hi s he hc)
    · exact Or.inr ⟨lt_of_not_ge hrho,Nat.eq_zero_of_not_pos hc⟩

/-- General form of the existing elementary exterior estimate: retain rho
symbolically instead of replacing it by a fixed numerical upper bound. -/
theorem elementary_rho_envelope (s : Fin (heavy w).card) {b j : ℕ}
    (he : edge w s b j) :
    height w s j≤
      (actualNuParameters w s b j 2*
        (Minima181ElementaryData.gamma (phaseState w ha hd hi s b):ℝ))*height w s b := by
  let i := phaseState w ha hd hi s b
  have hH := actualClock_pos w hd (phase w s b)
  have hK := SingleContraction.peak_height_ge_one w ha hd hi (phase w s b)
  have hrho : 0≤actualNuParameters w s b j 2 := by
    change 0≤height w s j/SingleContraction.peakHeight w (phase w s b)
    exact div_nonneg (actualClock_pos w hd _).le (by linarith only [hK])
  have ht : 0≤actualNuParameters w s b j 4 := by
    change 0≤1/height w s b
    exact div_nonneg zero_le_one hH.le
  have hlo := (Minima181PhysicalDomain.actual_bin_coordinates w ha hd hi s b j).1.1
  have harg : 1-actualNuParameters w s b j 0-actualNuParameters w s b j 4≤1-lower i := by
    linarith only [hlo,ht]
  have htheta : 0≤theta-1 := by linarith [theta_bounds.1]
  have hn : 0≤1-lower i := by
    have hh := bin_bounds i
    linarith only [hh.2.1,hh.2.2]
  have hdelta := delta_bounds.2
  change theta≤(deltaHi:ℝ) at hdelta
  have hcoef : 1+(theta-1)*(1-actualNuParameters w s b j 0-actualNuParameters w s b j 4)≤
      (Minima181ElementaryData.gamma i:ℝ) := by
    rw [Minima181ElementaryData.gamma_real]
    have h1 := mul_le_mul_of_nonneg_left harg htheta
    have h2 := mul_le_mul_of_nonneg_right (sub_le_sub_right hdelta 1) hn
    linarith only [h1,h2]
  have heq := (actual_nu_forward_equations w ha hd hi s he).2.2.1
  apply (div_le_iff₀ hH).mp
  calc
    height w s j/height w s b = actualNuParameters w s b j 2*
        (1+(theta-1)*(1-actualNuParameters w s b j 0-actualNuParameters w s b j 4)) := heq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoef hrho

/-- Each full-matrix entry is sound on its entire elementary rho region. -/
theorem adaptive_rho (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j)
    (hrho : actualNuParameters w s b j 2≤
      rhoCut (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)) :
    height w s j≤
      ((Minima181MatrixData.entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j):ℝ)/
        (2:ℝ)^40)*height w s b := by
  have h := (le_div_iff₀ (gamma_pos (phaseState w ha hd hi s b))).mp hrho
  exact (elementary_rho_envelope w ha hd hi s he).trans
    (mul_le_mul_of_nonneg_right h (actualClock_pos w hd _).le)

/-- A failed actual matrix bound must lie above the exact per-cell cutoff
and outside every retained sparse proof. The cutoff is always at least .7. -/
theorem covered_or_adaptive_residual (s : Fin (heavy w).card) {b j : ℕ}
    (he : edge w s b j) :
    (height w s j≤
      ((Minima181MatrixData.entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j):ℝ)/
        (2:ℝ)^40)*height w s b) ∨
    (rhoCut (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)<actualNuParameters w s b j 2 ∧
      Minima181ElementaryData.entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)=0) := by
  by_cases hrho : actualNuParameters w s b j 2≤
      rhoCut (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)
  · exact Or.inl (adaptive_rho w ha hd hi s he hrho)
  · by_cases hc : 0<Minima181ElementaryData.entry
        (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)
    · exact Or.inl (elementary w ha hd hi s he hc)
    · exact Or.inr ⟨lt_of_not_ge hrho,Nat.eq_zero_of_not_pos hc⟩

#print axioms elementary
#print axioms low_rho
#print axioms covered_or_residual
#print axioms gamma_pos
#print axioms rhoCut_ge
#print axioms elementary_rho_envelope
#print axioms adaptive_rho
#print axioms covered_or_adaptive_residual
end
end CollatzConjecture.Minima181MatrixActual
