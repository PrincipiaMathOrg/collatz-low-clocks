import Collatz.Community.Ledger.HeightScaled181Bootstrap
import Collatz.Community.Ledger.Minima181NumericalConsumer

/-! Exact startup logarithm bounds from two explicit unimodular bands.
Uses the original ALL-shape lattice lemma and certified logarithm enclosures;
all original lattice/logarithm/cycle/bootstrap authors retain credit.
No F71, table, incoming, prime or supplied Growth premise is used.
The110-bit lemma exposes its period bound; C9's accepted actual110-bit
bootstrap can supply it. The137 corollary uses the older canonical129-bit
bootstrap, already in this dependency closure. GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181BootstrapSharpening
open Finset HeavyCyclic HercherFloor HercherThreeRise Cap169Lattice
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section

inductive Cap | c110 | c129
def qu : Cap → ℕ
  | .c110 => 579599851728429398674948200821366
  | .c129 => 406763293866074973731742911621789983333

def pu : Cap → ℕ
  | .c110 => 918644030413102796640970006656455
  | .c129 => 644704567447548719313301275472938550301

def ql : Cap → ℕ
  | .c110 => 905761068078993244226912575794241
  | .c129 => 317997478420799230244154625757419427134

def pl : Cap → ℕ
  | .c110 => 1435597327518346523018304768242969
  | .c129 => 504014078620851847215712249914380148001

def bits : Cap → ℕ
  | .c110 => 110
  | .c129 => 129

def clock : Cap → ℕ
  | .c110 => 118
  | .c129 => 137

def gap (p : Cap) : ℚ := pu p*log2lo-qu p*log3hi
def lowerGap (p : Cap) : ℚ := ql p*log3lo-pl p*log2hi

theorem determinant (p : Cap) : (pu p:ℤ)*ql p-(pl p:ℤ)*qu p=1 := by
  cases p <;> decide +kernel

theorem numeric (p : Cap) : 0 < qu p ∧ 0 < ql p ∧
    2^(bits p) < qu p+ql p ∧ 0 < gap p ∧ 0 < lowerGap p ∧
    (180:ℚ) < gap p*((2:ℚ)^(clock p)-1) := by
  cases p <;> decide +kernel

/-- The explicit bands apply to ALL positive shapes in the indicated
period range; no primitive, gcd or convergent hypothesis is imposed. -/
theorem gap_bound (p : Cap) (k l : ℕ) (hk : 0 < k) (hK : k < 2^(bits p))
    (hL : 0 ≤ (l:ℝ)*Real.log 2-(k:ℝ)*Real.log 3) :
    (gap p:ℝ) ≤ (l:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := by
  have hg : (gap p:ℝ) ≤ (pu p:ℝ)*Real.log 2-(qu p:ℝ)*Real.log 3 := by
    have h1 := mul_le_mul_of_nonneg_left log2_bounds.1 (show (0:ℝ) ≤ pu p by positivity)
    have h2 := mul_le_mul_of_nonneg_left log3_bounds.2 (show (0:ℝ) ≤ qu p by positivity)
    push_cast [gap]
    linarith only [h1,h2]
  have hv : (lowerGap p:ℝ) ≤ (ql p:ℝ)*Real.log 3-(pl p:ℝ)*Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left log3_bounds.1 (show (0:ℝ) ≤ ql p by positivity)
    have h2 := mul_le_mul_of_nonneg_left log2_bounds.2 (show (0:ℝ) ≤ pl p by positivity)
    push_cast [lowerGap]
    linarith only [h1,h2]
  have hn := numeric p
  exact hg.trans (Cap169Lattice.unimodular_gap (qu p) (pu p) (ql p) (pl p) k l
    hn.1 hn.2.1 (determinant p) hk (hK.trans hn.2.2.1)
    ((Rat.cast_pos.mpr hn.2.2.2.1).trans_le hg)
    ((Rat.cast_pos.mpr hn.2.2.2.2.1).trans_le hv) hL)

variable (w : List ℕ) [NeZero (heavy w).card]

/-- Actual least-clock bound from a period cap, with no F71 or profile
hypothesis. The mass estimate is the established actual cycle identity. -/
theorem least_clock_of_period (p : Cap)
    (ha : ∀ a ∈ w,0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hm : (heavy w).card ≤ 180) (hK : w.length < 2^(bits p))
    (s : Fin (heavy w).card) (hs : ∀ i,endpoint w s ≤ endpoint w i) :
    actualClock w s ≤ (clock p:ℝ) := by
  have hk : 0 < w.length := by
    have hc := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
    have hh := List.countP_le_length (p:=fun a:ℕ => decide (2 ≤ a)) (l:=w)
    rw [card_heavy] at hc
    omega
  have hL : 0 ≤ (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 := by
    rw [defect_eq_sum_cost w ha hd hi]
    exact sum_nonneg fun i _ => actualCost_nonneg w hd i
  have hg := gap_bound p w.length w.sum hk hK hL
  have hp : (0:ℝ) < (gap p:ℝ) := Rat.cast_pos.mpr (numeric p).2.2.2.1
  have hn : (0:ℝ) < endpoint w s := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hs
  have hcount : ((heavy w).card:ℝ) ≤ 180 := by exact_mod_cast hm
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hcount
  have hgap := mul_le_mul_of_nonneg_right hg hn.le
  have hnum : (180:ℝ) < (gap p:ℝ)*((2:ℝ)^(clock p)-1) := by
    exact_mod_cast (numeric p).2.2.2.2.2
  have hN : endpoint w s < 2^(clock p) := by
    have hNR : (endpoint w s:ℝ) < (2:ℝ)^(clock p) := by
      nlinarith only [hmul,hgap,hnum,hp]
    exact_mod_cast hNR
  exact clock_le_nat w s (by omega)

/-- C9's accepted110-bit period result can be substituted directly. -/
theorem least_clock_118_of_period
    (ha : ∀ a ∈ w,0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hm : (heavy w).card ≤ 180) (hK : w.length < 2^110)
    (s : Fin (heavy w).card) (hs : ∀ i,endpoint w s ≤ endpoint w i) :
    actualClock w s ≤ 118 :=
  least_clock_of_period w .c110 ha hd hi hm hK s hs

omit [NeZero (heavy w).card] in
/-- Unconditional startup improvement from345 to137 for every structural
nontrivial integral-cycle candidate with at most180 minima. -/
theorem initial_resources_137
    (ha : ∀ a ∈ w,0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w ≠ 1) (hm : (heavy w).card ≤ 180) :
    w.length < 2^129 ∧ ∃ s : Fin (heavy w).card,
      (∀ i,endpoint w s ≤ endpoint w i) ∧ actualClock w s ≤ 137 := by
  obtain ⟨hK,s,hs,_⟩ := Minima181.initial_resources_181 w ha hd hi hne hm
  have hpos : 0 < (heavy w).card := by
    have h12 := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
    rw [card_heavy];omega
  let inst : NeZero (heavy w).card := ⟨Nat.ne_of_gt hpos⟩
  exact ⟨hK,s,hs,least_clock_of_period w .c129 ha hd hi hm hK s hs⟩

#print axioms determinant
#print axioms numeric
#print axioms gap_bound
#print axioms least_clock_of_period
#print axioms least_clock_118_of_period
#print axioms initial_resources_137
end
end CollatzConjecture.Minima181BootstrapSharpening


/- Integration proposal for C9 to replay against its canonical cached
parents. This file has NOT been kernel replayed in this source packet.
Both underlying component theorems are separately kernel checked.
Original lattice/logarithm/cycle/bootstrap and C9 credits retained. -/
namespace CollatzConjecture.Minima181BootstrapSharpening
open HeavyCyclic HercherFloor HercherThreeRise
set_option autoImplicit false

theorem initial_resources_118 (w : List ℕ)
    (ha : ∀ a ∈ w,0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w ≠ 1) (hm : (heavy w).card ≤ 180) :
    w.length < 2^110 ∧ ∃ s : Fin (heavy w).card,
      (∀ i,endpoint w s ≤ endpoint w i) ∧ actualClock w s ≤ 118 := by
  have hpos : 0 < (heavy w).card := by
    have h12 := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
    rw [card_heavy];omega
  let inst : NeZero (heavy w).card := ⟨Nat.ne_of_gt hpos⟩
  obtain ⟨hK,s,hs,_⟩ := HeightScaled181Bootstrap.initial_resources_181 w ha hd hi hne hm
  exact ⟨hK,s,hs,Minima181BootstrapSharpening.least_clock_118_of_period w ha hd hi hm hK s hs⟩

#print axioms initial_resources_118
end CollatzConjecture.Minima181BootstrapSharpening
