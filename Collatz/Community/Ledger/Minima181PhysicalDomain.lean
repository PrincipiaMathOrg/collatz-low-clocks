import Collatz.Community.Ledger.Minima181ActualStates
import Collatz.Community.Ledger.CompleteRunNormalization

/-! Actual-cycle interface for the frozen181 six-coordinate root boxes.
The existing complete-run normalization proves the master, forward equations,
error and finite-descent guards; it is imported unchanged with full credit.
Here the exact frozen171 states replace free alpha/beta bin premises. The
cap199 and height5e8 are the ORIGINAL resource domain, not new assumptions.
This proves coverage of actual m<=180 runs by that domain and the elementary
low-rho exterior. The Padé/prime-cell covers and full matrix bounds remain
OPEN; membership alone is not their soundness theorem. No F71 or Growth.
GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181PhysicalDomain
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open CompleteRunNormalization Minima181ActualStates
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section

def rootLo (i j : Fin 171) : Fin 6 → ℝ :=
  ![lower i,lower j,7/10,0,0,0]
def rootHi (i j : Fin 171) : Fin 6 → ℝ :=
  ![upper i,upper j,1,199/500000000,1/500000000,1/(2:ℝ)^40]
def RootMem (i j : Fin 171) (z : Fin 6 → ℝ) : Prop :=
  ∀ q,rootLo i j q≤z q ∧ z q≤rootHi i j q

def Guards (z : Fin 6 → ℝ) : Prop :=
  0≤(1-z 2+z 5)*(1+(theta-1)*(1-z 0-z 4))-(2-theta)*z 3 ∧
  0≤199*z 4-z 3

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

/-- Both fine-bin coordinates are derived from the actual cyclic state. -/
theorem actual_bin_coordinates (s : Fin (heavy w).card) (b j : ℕ) :
    (lower (phaseState w ha hd hi s b)≤actualNuParameters w s b j 0 ∧
      actualNuParameters w s b j 0≤upper (phaseState w ha hd hi s b)) ∧
    (lower (phaseState w ha hd hi s j)≤actualNuParameters w s b j 1 ∧
      actualNuParameters w s b j 1≤upper (phaseState w ha hd hi s j)) := by
  constructor
  · change lower (state w ha hd hi (phase w s b))≤actualAlpha w (phase w s b) ∧
      actualAlpha w (phase w s b)≤upper (state w ha hd hi (phase w s b))
    exact state_spec w ha hd hi _
  · change lower (state w ha hd hi (phase w s j))≤actualAlpha w (phase w s j) ∧
      actualAlpha w (phase w s j)≤upper (state w ha hd hi (phase w s j))
    exact state_spec w ha hd hi _

/-- Exactly the high-rho root domain recorded in outer-growth.json. -/
theorem actual_root_mem (hc : (heavy w).card≤180)
    (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j)
    (hb : (500000000:ℝ)≤height w s b) (hj : (500000000:ℝ)≤height w s j)
    (hrho : (7/10:ℝ)≤actualNuParameters w s b j 2) :
    RootMem (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)
      (actualNuParameters w s b j) := by
  have hc' : (heavy w).card≤199 := by omega
  have hh := actual_nu_high_domain w ha hd hi s he 500000000 (by norm_num)
    hb hj 199 hc' hrho
  have bins := actual_bin_coordinates w ha hd hi s b j
  intro q
  fin_cases q
  · exact bins.1
  · exact bins.2
  · exact hh 2
  · exact hh 3
  · exact hh 4
  · exact hh 5

theorem actual_guards (hc : (heavy w).card≤180)
    (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j) :
    Guards (actualNuParameters w s b j) := by
  exact actual_nu_guards w ha hd hi s he 199 (by omega)

/-- Elementary exterior estimate at the actual source fine bin. -/
theorem low_rho_bound (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j)
    (hrho : actualNuParameters w s b j 2≤(7/10:ℝ)) :
    height w s j≤(7/10:ℝ)*(1+(theta-1)*(1-lower (phaseState w ha hd hi s b)))*
      height w s b := by
  have bins := (actual_bin_coordinates w ha hd hi s b j).1.1
  have h := actual_low_rho_bound w ha hd hi s he
    (lower (phaseState w ha hd hi s b)) bins hrho
  exact (div_le_iff₀ (actualClock_pos w hd (phase w s b))).mp h

/-- Every actual high complete edge is covered, including the rho=.7 boundary.
The first branch is a proved elementary bound; the second is root membership,
not a claimed matrix or Padé bound. -/
theorem actual_cover (hc : (heavy w).card≤180)
    (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j)
    (hb : (500000000:ℝ)≤height w s b) (hj : (500000000:ℝ)≤height w s j) :
    (height w s j≤(7/10:ℝ)*(1+(theta-1)*(1-lower (phaseState w ha hd hi s b)))*
      height w s b) ∨
    RootMem (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)
      (actualNuParameters w s b j) := by
  rcases le_total (actualNuParameters w s b j 2) (7/10:ℝ) with hlo|hhi
  · exact Or.inl (low_rho_bound w ha hd hi s he hlo)
  · exact Or.inr (actual_root_mem w ha hd hi hc s he hb hj hhi)

/-- All actual arithmetic/master inputs accompany the same fine-box point.
No independent nonvanishing, master or coordinate premise is supplied. -/
theorem actual_high_input (hc : (heavy w).card≤180)
    (s : Fin (heavy w).card) {b j : ℕ} (he : edge w s b j)
    (hb : (500000000:ℝ)≤height w s b) (hj : (500000000:ℝ)≤height w s j)
    (hrho : (7/10:ℝ)≤actualNuParameters w s b j 2) :
    (∃ c : ℤ,0<c ∧ c<(2:ℤ)^descentSum w s b (j-b) ∧
      (cofactor w (phase w s b):ℤ)*3^((rise w s b-1)+(j-b))+c=
        (cofactor w (phase w s j):ℤ)*2^((rise w s j-1)+descentSum w s b (j-b))) ∧
    NuForwardEquations (height w s b) (SingleContraction.peakHeight w (phase w s b))
      (height w s j) ((rise w s b-1:ℕ):ℝ) ((rise w s j-1:ℕ):ℝ)
      ((j-b:ℕ):ℝ) (descentSum w s b (j-b):ℝ) (actualNuParameters w s b j) ∧
    RootMem (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)
      (actualNuParameters w s b j) ∧ Guards (actualNuParameters w s b j) := by
  exact ⟨actual_edge_master_int w ha hd hi s he,
    actual_nu_forward_equations w ha hd hi s he,
    actual_root_mem w ha hd hi hc s he hb hj hrho,actual_guards w ha hd hi hc s he⟩

#print axioms actual_bin_coordinates
#print axioms actual_root_mem
#print axioms actual_guards
#print axioms low_rho_bound
#print axioms actual_cover
#print axioms actual_high_input
end
end CollatzConjecture.Minima181PhysicalDomain
