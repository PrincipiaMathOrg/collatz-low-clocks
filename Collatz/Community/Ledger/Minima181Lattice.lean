import Collatz.Community.Ledger.Native113Scalar

/-! The nine brackets of the frozen 181 certificate, checked with the
already certified 90-decimal logarithm enclosures. Imports the established
ALL-shape unimodular theorem: no gcd, primitive or convergent premise.
Original lattice, logarithm and 181-certificate authors retain credit.
Frozen certificate SHA256: 70794d41d14083d1ef0126eea5c78e593cb6bf1b2c2883cc672c997bc11349f1.
This checks the lattice block, not the large profile certificate.
GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181Lattice
open Cap169Lattice
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section

inductive Bracket | b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8
  deriving DecidableEq, Repr

def band : Bracket → Band
  | .b0 => ⟨31150961018190238869556, 49373105075258054570781, 1721039188200292347893905, 2727782575569043909543559⟩
  | .b1 => ⟨205632218873398596256, 325919355854421968365, 7736332199829210068325, 12261796429850908150604⟩
  | .b2 => ⟨77692117359936589403, 123139092617126647266, 127940101513462006853, 202780263237295321099⟩
  | .b3 => ⟨4640282259296926456, 7354673373747273033, 22803850947114245497, 36143248623210700400⟩
  | .b4 => ⟨137528045312, 217976794617, 753110839881, 1193652440098⟩
  | .b5 => ⟨397560349370386783, 630118245525664765, 4242721909926539673, 6724555128221608268⟩
  | .b6 => ⟨5750934602875680, 9115015689657667, 6234549927241963, 9881527843552324⟩
  | .b7 => ⟨190537, 301994, 10590737, 16785921⟩
  | .b8 => ⟨10781274, 17087915, 53715833, 85137581⟩

def gap (p : Bracket) : ℚ := (band p).pu*log2lo-(band p).qu*log3hi
def lowerGap (p : Bracket) : ℚ := (band p).ql*log3lo-(band p).pl*log2hi
def threshold (p : Bracket) : ℕ := (band p).qu+(band p).ql

theorem det (p : Bracket) :
    ((band p).pu:ℤ)*(band p).ql-((band p).pl:ℤ)*(band p).qu=1 := by
  cases p <;> norm_num [band]

theorem signs (p : Bracket) :
    0 < (band p).qu ∧ 0 < (band p).ql ∧ 0 < gap p ∧ 0 < lowerGap p := by
  cases p <;> norm_num [band,gap,lowerGap,log2lo,log2hi,log3lo,log3hi]

/-- The frozen brackets cover all positive shapes below their threshold. -/
theorem gap_le (p : Bracket) (k l : ℕ) (hk : 0 < k)
    (hK : k < threshold p)
    (hL : 0 ≤ (l:ℝ)*Real.log 2-(k:ℝ)*Real.log 3) :
    (gap p:ℝ) ≤ (l:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := by
  have hg : (gap p:ℝ) ≤ ((band p).pu:ℝ)*Real.log 2-((band p).qu:ℝ)*Real.log 3 := by
    have h1 := mul_le_mul_of_nonneg_left log2_bounds.1
      (show (0:ℝ) ≤ (band p).pu by positivity)
    have h2 := mul_le_mul_of_nonneg_left log3_bounds.2
      (show (0:ℝ) ≤ (band p).qu by positivity)
    push_cast [gap]
    linarith only [h1,h2]
  have hv : (lowerGap p:ℝ) ≤ ((band p).ql:ℝ)*Real.log 3-((band p).pl:ℝ)*Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left log3_bounds.1
      (show (0:ℝ) ≤ (band p).ql by positivity)
    have h2 := mul_le_mul_of_nonneg_left log2_bounds.2
      (show (0:ℝ) ≤ (band p).pl by positivity)
    push_cast [lowerGap]
    linarith only [h1,h2]
  have hp := signs p
  exact hg.trans (Cap169Lattice.unimodular_gap (band p).qu (band p).pu
    (band p).ql (band p).pl k l hp.1 hp.2.1 (det p) hk hK
    ((Rat.cast_pos.mpr hp.2.2.1).trans_le hg)
    ((Rat.cast_pos.mpr hp.2.2.2).trans_le hv) hL)

#print axioms det
#print axioms signs
#print axioms gap_le
end
end CollatzConjecture.Minima181Lattice
