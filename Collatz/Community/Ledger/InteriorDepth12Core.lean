import Mathlib.Tactic

-- Corrected Interior phases / depth-12 Book, staged core
-- (lean-68ac41a57093).
-- Exact affine arithmetic of the depth-12 upper chart forms and
-- the single-receipt Book source/donor forms from the part
-- statement, plus abstract donor<buyer and phase transfer forms.
-- NOT established: port of donor_lt_buyer / point_phase /
-- ordinary_h16_no_priced_upper under actual Interior hypotheses,
-- the T^[19] chart identity for the actual step map, the actual
-- Row314FootInterior.Book receipt, Foot rank transfer.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.InteriorDepth12Core

/-- Input affine form of the depth-12 upper chart. -/
def chartIn (w : ℕ) : ℕ := 9 * (45068338 + 150994944 * w) - 1

/-- Output affine form of the depth-12 upper chart. -/
def chartOut (w : ℕ) : ℕ := 737 + 2592 * (158622 + 531441 * w)

theorem chartIn_expand (w : ℕ) :
    chartIn w = 405615041 + 1358954496 * w := by
  unfold chartIn; omega

theorem chartOut_expand (w : ℕ) :
    chartOut w = 411148961 + 1377495072 * w := by
  unfold chartOut; ring

theorem chartIn_mod9 (w : ℕ) : chartIn w % 9 = 8 := by
  rw [chartIn_expand]; omega

theorem chartOut_mod_2592 (w : ℕ) : chartOut w % 2592 = 737 := by
  unfold chartOut
  rw [Nat.add_mul_mod_self_left]

/-- Slope constants: input step `9 * 2^24`, output step
    `2592 * 3^12`, exact-verified. -/
theorem slope_constants :
    150994944 = 9 * 2 ^ 24 ∧ 531441 = 3 ^ 12 ∧
    1358954496 = 81 * 2 ^ 24 ∧ 1377495072 = 2592 * 3 ^ 12 := by
  norm_num

/-- The output form exceeds the input form at every `w`
    (arithmetic of the stated forms only; this is not the
    T^[19] identity). -/
theorem chartOut_gt_chartIn (w : ℕ) : chartIn w < chartOut w := by
  rw [chartIn_expand, chartOut_expand]; omega

/-- Book source and donor affine forms from the part statement. -/
def bookSource (t : ℕ) : ℕ := 964013266 + 1283918464548864 * t

def bookDonor (t : ℕ) : ℕ := 951038002 + 1266637395197952 * t

theorem bookDonor_lt_source (t : ℕ) : bookDonor t < bookSource t := by
  unfold bookDonor bookSource; omega

theorem book_gap (t : ℕ) :
    bookSource t - bookDonor t = 12975264 + 17281069350912 * t := by
  unfold bookSource bookDonor; omega

/-- Clock arithmetic: source clock 28, donor clock 47. -/
theorem clock_arithmetic : 47 - 28 = 19 ∧ 28 + 19 = 47 := by norm_num

/-- Abstract donor<buyer transfer: a donor priced strictly below
    the buyer, with phase congruence preserved under the affine
    forms, gives the strict comparison at every parameter. -/
theorem donor_lt_buyer_all {donor buyer : ℕ → ℕ}
    (h0 : donor 0 < buyer 0)
    (hstep : ∀ t, donor (t + 1) - donor t ≤ buyer (t + 1) - buyer t)
    (hmono : ∀ t, donor t ≤ donor (t + 1) ∧ buyer t ≤ buyer (t + 1)) :
    ∀ t, donor t < buyer t := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
      have h1 := hstep t
      have h2 := hmono t
      omega

/-- Point phase form: an affine form with step divisible by `m`
    keeps its residue class modulo `m` at every parameter. -/
theorem point_phase {a step m : ℕ} (hm : m ∣ step) (t : ℕ) :
    (a + step * t) % m = a % m := by
  obtain ⟨k, hk⟩ := hm
  rw [hk]
  rw [show a + m * k * t = a + m * (k * t) by ring,
    Nat.add_mul_mod_self_left]

/-- Ordinary noncoverage form: if every priced upper candidate
    in a finite list fails the price bound, none is priced. -/
theorem ordinary_no_priced {ι : Type*} (s : Finset ι)
    (price bound : ι → ℕ)
    (h : ∀ i ∈ s, bound i ≤ price i) :
    ∀ i ∈ s, ¬ price i < bound i := by
  intro i hi hlt
  exact absurd (h i hi) (not_le_of_gt hlt)

end CollatzConjecture.InteriorDepth12Core
