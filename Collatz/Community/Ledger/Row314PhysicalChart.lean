import Collatz.Community.Ledger.Row314ShieldPowerWindow
import Collatz.Community.Ledger.Row314Depth15PositivePairs

namespace CollatzConjecture.Row314PhysicalChart
open Function
open Row314Depth15PositivePairs (rayIndex)
open Row314ShieldPowerWindow (lower upper upperSection lowerSection sections_affine_identity sections_physical)

/-! Port of `hundred-seventy-ninth-physical-chart.lean` from note n-b96bf4333d
(SHA-256 7f40b73ff2c796f02965cc22104fc9699b3d1ea158d7697704b2a6253d079a40).
Changes from the original: imports repointed to the Community modules;
`lower`/`upper` opened from `Row314ShieldPowerWindow` (the Community port
carries its own copies with the same values, and `sections_physical` is
stated for them); `#print axioms` lines removed. -/

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 5000

theorem sections_at_36 {v C : ℕ} (h : upperSection v=16*C) (pos : 0<C) :
    shortcutStep^[36] (lower v) = 9*C-1 ∧ shortcutStep^[36] (upper v)=C := by
  have rel := sections_affine_identity v
  rw [h] at rel
  have lower_eq : lowerSection v=16*(9*C-1) := by omega
  have halve (x : ℕ) : shortcutStep^[4] (16*x)=x := by
    rw [show 16*x=0+2^4*x by ring,shortcutIterate_add_pow]
    rw [show shortcutStep^[4] 0=0 by decide,show shortcutSlope 4 0=1 by decide]
    simp
  simp only [show 36=4+32 by decide, iterate_add_apply,
    (sections_physical v).1, (sections_physical v).2, lower_eq, h, halve] <;> trivial

theorem buyer_address (v : ℕ) : 82+288*rayIndex v=lower v := by
  unfold rayIndex lower
  ring

theorem buyer_amount_in_C {v C : ℕ} (h : upperSection v=16*C) :
    3^18*lower v+10131568286=2^36*C := by
  have linear : 3^18*lower v+10131568286=2^32*upperSection v := by
    unfold lower upperSection
    ring
  rw [linear,h]
  ring


def param (w : ℕ) : ℕ := 185610+45349632*w
def Cval (w : ℕ) : ℕ := 193466445637499647376+47269003304813339178288*w
def helper (w : ℕ) : ℕ := 18786901595442489018514+4590140221349295147712512*w

theorem chart_phase (w : ℕ) : rayIndex (param w)=119154493270090612736+29112614942648014209024*w := by
  unfold rayIndex param
  ring

theorem chart_Section (w : ℕ) : upperSection (param w)=16*Cval w := by
  unfold upperSection param Cval
  ring

theorem helper_direct_ray (w : ℕ) :
    helper w=386091154+254803968*(73730804676645+18014398509481984*w) := by
  unfold helper
  ring

theorem helper_cheap_size (w : ℕ) : 0<helper w ∧ helper w%9=1 ∧ helper w<lower (param w) := by
  unfold helper lower param
  constructor
  · omega
  constructor
  · omega
  · omega

theorem chart_literal_contacts (w : ℕ) :
    shortcutStep^[36] (lower (param w)) = shortcutStep^[70] (9*helper w-1) ∧
    shortcutStep^[40] (upper (param w)) = shortcutStep^[74] (helper w) := by
  have hp : 0<Cval w := by unfold Cval; omega
  have paired := sections_at_36 (chart_Section w) hp
  have lower_contact : shortcutStep^[70] (9*helper w-1)=9*Cval w-1 := by
    unfold helper Cval
    have input : 9*(18786901595442489018514+4590140221349295147712512*w)-1 =
        169082114358982401166625 + 2^70*(34992*w) := by
      have shape : 9*(18786901595442489018514+4590140221349295147712512*w)=169082114358982401166625+2^70*(34992*w)+1 := by ring
      rw [shape,Nat.add_sub_cancel]
    rw [input,shortcutIterate_add_pow,
      show shortcutStep^[70] 169082114358982401166625=1741198010737496826383 by decide +kernel,
      show shortcutSlope 70 169082114358982401166625=3^40 by decide +kernel]
    have shape : 9*(193466445637499647376+47269003304813339178288*w)=1741198010737496826383+3^40*(34992*w)+1 := by ring
    rw [shape,Nat.add_sub_cancel]
  have upper_contact : shortcutStep^[74] (helper w)=12091652852343727961+2954312706550833698643*w := by
    unfold helper
    rw [show 18786901595442489018514+4590140221349295147712512*w=18786901595442489018514+2^74*(243*w) by ring,
      shortcutIterate_add_pow,show shortcutStep^[74] 18786901595442489018514=12091652852343727961 by decide +kernel,
      show shortcutSlope 74 18786901595442489018514=3^40 by decide +kernel]
    ring
  refine ⟨paired.1.trans lower_contact.symm, ?_⟩
  rw [show 40=4+36 by decide,iterate_add_apply,paired.2]
  unfold Cval
  rw [show 193466445637499647376+47269003304813339178288*w=0+2^4*(12091652852343727961+2954312706550833698643*w) by ring,
      shortcutIterate_add_pow, show shortcutStep^[4] 0=0 by decide,show shortcutSlope 4 0=1 by decide,
      zero_add,one_mul,upper_contact]

end CollatzConjecture.Row314PhysicalChart
