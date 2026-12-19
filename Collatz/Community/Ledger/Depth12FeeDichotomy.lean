import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth-12 fee dichotomy (abstract core)

Formalizes jackrichardson's note `n-6980391968`.  This is
verification/formalization of that argument, not a new mechanism, and it
discharges neither row-314 callback.

The family is
`C z = 951038002 + 1266637395197952 * z` and
`B z = 964013266 + 1283918464548864 * z`, with
`hc z = 3302215 + 4398046511104 * z`, so `C z = 82 + 288 * hc z`.

Contents:

* `hc z % 288 = (7 + 64 * z) % 288` and `hc z % 64 = 7`; hence the Floor
  middle form `hc z = 127 + 288 * t` and the Image form
  `hc z = 1007 + 1728 * t` are impossible for every `z`.  Membership
  consumers then give `Middle ↔ Foot`, `FloorLow ↔ LowDonors`, and
  `Keep ↔ Foot ∨ LowDonors ∨ Donors` from the corresponding definitional
  disjunctions, taken as explicit hypotheses.
* `idxB z = ((B z - 82) / 576) % 729 = 579` for every `z`.
* The exact fee case table: `feeC` is `highCharge`, `1`, `2 ^ 65`, or
  `2 ^ 94` according as not Keep / LowDonors / Foot / Donors-only, and
  `feeB` is `2 ^ 30` if Shield, else the grade factor (`≥ 2 ^ 96`).
* The previous-price dichotomy in the neither-certificate case:
  `feeC * C z < feeB * B z ↔ LowDonors ∨ (Keep ∧ ¬Shield)`, given
  `LowDonors → Keep`, the grade bound, and the explicit high-charge
  hypothesis `feeB * B z < highCharge * C z`.

Connection to Collatz: this serves `noDivergentOrbit` /
`noNontrivialCycle` only through the row-314 `Q (B z)` obligation at
`Row314ResidualBuyerRank.rank`.  The identification of the abstract
`Keep`/`LowDonors`/`Foot`/`Donors`/`Shield` predicates, `feeC`/`feeB`,
and `fee * value` with the landed StratifiedPrice/JointPrice/FootCore
definitions and the Live224 old-price form, the memberships themselves,
Certificate/Supports, and both callbacks remain explicit unproved links.
Collatz is not proved.
-/

namespace Depth12FeeDichotomy

/-- The depth-12 donor progression. -/
def C (z : ℕ) : ℕ := 951038002 + 1266637395197952 * z

/-- The depth-12 buyer progression. -/
def B (z : ℕ) : ℕ := 964013266 + 1283918464548864 * z

/-- The parent coordinate of `C z`: `C z = 82 + 288 * hc z`. -/
def hc (z : ℕ) : ℕ := 3302215 + 4398046511104 * z

/-- The buyer index, in the form `((B z - 82) / 576) % 729`. -/
def idxB (z : ℕ) : ℕ := ((B z - 82) / 576) % 729

theorem C_eq_parent (z : ℕ) : C z = 82 + 288 * hc z := by
  unfold C hc
  ring

theorem hc_eq (z : ℕ) : hc z = (C z - 82) / 288 := by
  unfold C hc
  omega

theorem hc_mod_288 (z : ℕ) : hc z % 288 = (7 + 64 * z) % 288 := by
  unfold hc
  omega

theorem hc_mod_64 (z : ℕ) : hc z % 64 = 7 := by
  unfold hc
  omega

theorem C_mod_2304 (z : ℕ) : C z % 2304 = 2098 := by
  unfold C
  omega

theorem B_mod_576 (z : ℕ) : B z % 576 = 82 := by
  unfold B
  omega

theorem C_pos (z : ℕ) : 0 < C z := by
  unfold C
  omega

theorem B_pos (z : ℕ) : 0 < B z := by
  unfold B
  omega

theorem C_lt_B (z : ℕ) : C z < B z := by
  unfold C B
  omega

theorem B_lt_two_C (z : ℕ) : B z < 2 * C z := by
  unfold C B
  omega

/-- Integer form of `0.986 < B z / C z`. -/
theorem ratio_lower (z : ℕ) : 986 * C z < 1000 * B z := by
  unfold C B
  omega

/-- Integer form of `B z / C z < 1.0137`. -/
theorem ratio_upper (z : ℕ) : 10000 * B z < 10137 * C z := by
  unfold C B
  omega

/-- The Floor middle disjunct is impossible for every `z`. -/
theorem not_middle_form (z : ℕ) : ¬ ∃ t, hc z = 127 + 288 * t := by
  rintro ⟨t, ht⟩
  have h := hc_mod_64 z
  rw [ht] at h
  omega

/-- The Image disjunct is impossible for every `z` (and every `A`). -/
theorem not_image_form (z : ℕ) : ¬ ∃ t, hc z = 1007 + 1728 * t := by
  rintro ⟨t, ht⟩
  have h := hc_mod_64 z
  rw [ht] at h
  omega

/-- `Middle C z ↔ Foot C z`, from the definitional disjunction
`Middle ↔ Foot ∨ middle-form` as an explicit hypothesis. -/
theorem middle_iff_foot {Middle Foot : Prop} (z : ℕ)
    (h : Middle ↔ Foot ∨ ∃ t, hc z = 127 + 288 * t) :
    Middle ↔ Foot := by
  constructor
  · intro hm
    rcases h.mp hm with hf | hform
    · exact hf
    · exact absurd hform (not_middle_form z)
  · intro hf
    exact h.mpr (Or.inl hf)

/-- `FloorLow C z ↔ LowDonors C z`, from the definitional disjunction
`FloorLow ↔ LowDonors ∨ image-form` as an explicit hypothesis. -/
theorem floorLow_iff_lowDonors {FloorLow LowDonors : Prop} (z : ℕ)
    (h : FloorLow ↔ LowDonors ∨ ∃ t, hc z = 1007 + 1728 * t) :
    FloorLow ↔ LowDonors := by
  constructor
  · intro hm
    rcases h.mp hm with hl | hform
    · exact hl
    · exact absurd hform (not_image_form z)
  · intro hl
    exact h.mpr (Or.inl hl)

/-- `Keep C z ↔ Foot ∨ LowDonors ∨ Donors`, from the definitional
disjunction with the two image forms, as an explicit hypothesis. -/
theorem keep_iff {Keep Foot LowDonors Donors : Prop} (z : ℕ)
    (h : Keep ↔ (Foot ∨ LowDonors ∨ Donors) ∨
      (∃ t, hc z = 127 + 288 * t) ∨ ∃ t, hc z = 1007 + 1728 * t) :
    Keep ↔ Foot ∨ LowDonors ∨ Donors := by
  constructor
  · intro hk
    rcases h.mp hk with hbase | hmid | himg
    · exact hbase
    · exact absurd hmid (not_middle_form z)
    · exact absurd himg (not_image_form z)
  · intro hbase
    exact h.mpr (Or.inl hbase)

theorem idxB_eq (z : ℕ) : idxB z = 579 := by
  unfold idxB B
  omega

/-- The donor fee case table from `n-6980391968` §2.  The predicates are
abstract; identifying them with the landed price definition is an
explicit remaining link. -/
def feeC (highCharge : ℕ) (Keep LowDonors Foot : Prop)
    [Decidable Keep] [Decidable LowDonors] [Decidable Foot] : ℕ :=
  if ¬Keep then highCharge
  else if LowDonors then 1
  else if Foot then 2 ^ 65
  else 2 ^ 94

/-- The buyer fee: `2 ^ 30` if Shield, else the grade factor. -/
def feeB (gradeFactor : ℕ) (Shield : Prop) [Decidable Shield] : ℕ :=
  if Shield then 2 ^ 30 else gradeFactor

theorem feeC_cases (highCharge : ℕ) (Keep LowDonors Foot : Prop)
    [Decidable Keep] [Decidable LowDonors] [Decidable Foot] :
    feeC highCharge Keep LowDonors Foot = highCharge ∨
    feeC highCharge Keep LowDonors Foot = 1 ∨
    feeC highCharge Keep LowDonors Foot = 2 ^ 65 ∨
    feeC highCharge Keep LowDonors Foot = 2 ^ 94 := by
  unfold feeC
  split_ifs <;> simp

theorem feeC_of_not_keep (highCharge : ℕ) {Keep LowDonors Foot : Prop}
    [Decidable Keep] [Decidable LowDonors] [Decidable Foot]
    (h : ¬Keep) : feeC highCharge Keep LowDonors Foot = highCharge := by
  unfold feeC
  rw [ite_eq_left h]

theorem feeC_of_low (highCharge : ℕ) {Keep LowDonors Foot : Prop}
    [Decidable Keep] [Decidable LowDonors] [Decidable Foot]
    (hk : Keep) (hl : LowDonors) :
    feeC highCharge Keep LowDonors Foot = 1 := by
  unfold feeC
  rw [ite_eq_right (not_not_intro hk), ite_eq_left hl]

theorem feeC_of_foot (highCharge : ℕ) {Keep LowDonors Foot : Prop}
    [Decidable Keep] [Decidable LowDonors] [Decidable Foot]
    (hk : Keep) (hl : ¬LowDonors) (hf : Foot) :
    feeC highCharge Keep LowDonors Foot = 2 ^ 65 := by
  unfold feeC
  rw [ite_eq_right (not_not_intro hk), ite_eq_right hl, ite_eq_left hf]

theorem feeC_of_donors_only (highCharge : ℕ) {Keep LowDonors Foot : Prop}
    [Decidable Keep] [Decidable LowDonors] [Decidable Foot]
    (hk : Keep) (hl : ¬LowDonors) (hf : ¬Foot) :
    feeC highCharge Keep LowDonors Foot = 2 ^ 94 := by
  unfold feeC
  rw [ite_eq_right (not_not_intro hk), ite_eq_right hl, ite_eq_right hf]

/-- Under Keep, the donor fee is `1` exactly in the LowDonors case. -/
theorem feeC_eq_one_iff (highCharge : ℕ) {Keep LowDonors Foot : Prop}
    [Decidable Keep] [Decidable LowDonors] [Decidable Foot]
    (hk : Keep) :
    feeC highCharge Keep LowDonors Foot = 1 ↔ LowDonors := by
  by_cases hl : LowDonors
  · exact ⟨fun _ => hl, fun _ => feeC_of_low highCharge hk hl⟩
  · constructor
    · intro hfee
      by_cases hf : Foot
      · rw [feeC_of_foot highCharge hk hl hf] at hfee
        norm_num at hfee
      · rw [feeC_of_donors_only highCharge hk hl hf] at hfee
        norm_num at hfee
    · intro hlow
      exact absurd hlow hl

theorem feeB_of_shield (gradeFactor : ℕ) {Shield : Prop} [Decidable Shield]
    (h : Shield) : feeB gradeFactor Shield = 2 ^ 30 := by
  unfold feeB
  rw [ite_eq_left h]

theorem feeB_of_not_shield (gradeFactor : ℕ) {Shield : Prop}
    [Decidable Shield] (h : ¬Shield) :
    feeB gradeFactor Shield = gradeFactor := by
  unfold feeB
  rw [ite_eq_right h]

/-- The previous-price dichotomy of `n-6980391968` §3, in the
neither-certificate Live224 form `old = fee * value` taken as the
statement itself.  Explicit hypotheses: `LowDonors → Keep`, the grade
factor bound `2 ^ 96 ≤ gradeFactor`, and the high-charge bound
`feeB * B z < highCharge * C z`. -/
theorem previous_lt_iff (highCharge gradeFactor : ℕ)
    {Keep LowDonors Foot Shield : Prop}
    [Decidable Keep] [Decidable LowDonors] [Decidable Foot]
    [Decidable Shield]
    (hlow_keep : LowDonors → Keep)
    (hgrade : 2 ^ 96 ≤ gradeFactor)
    (z : ℕ)
    (hhigh : feeB gradeFactor Shield * B z < highCharge * C z) :
    feeC highCharge Keep LowDonors Foot * C z <
        feeB gradeFactor Shield * B z ↔
      LowDonors ∨ (Keep ∧ ¬Shield) := by
  have hCB := C_lt_B z
  have hB2 := B_lt_two_C z
  have hCpos := C_pos z
  have hBpos := B_pos z
  by_cases hl : LowDonors
  · have hk : Keep := hlow_keep hl
    rw [feeC_of_low highCharge hk hl]
    constructor
    · intro _
      exact Or.inl hl
    · intro _
      by_cases hs : Shield
      · rw [feeB_of_shield gradeFactor hs]
        calc 1 * C z = C z := one_mul _
          _ < B z := hCB
          _ ≤ 2 ^ 30 * B z :=
              Nat.le_mul_of_pos_left _ (by norm_num)
      · rw [feeB_of_not_shield gradeFactor hs]
        calc 1 * C z = C z := one_mul _
          _ < B z := hCB
          _ ≤ gradeFactor * B z :=
              Nat.le_mul_of_pos_left _ (by omega)
  · by_cases hk : Keep
    · by_cases hs : Shield
      · rw [feeB_of_shield gradeFactor hs]
        constructor
        · intro hlt
          exfalso
          have hfee : 2 ^ 65 ≤ feeC highCharge Keep LowDonors Foot := by
            by_cases hf : Foot
            · rw [feeC_of_foot highCharge hk hl hf]
            · rw [feeC_of_donors_only highCharge hk hl hf]
              norm_num
          have h1 : 2 ^ 30 * B z < 2 ^ 31 * C z := by
            calc 2 ^ 30 * B z < 2 ^ 30 * (2 * C z) :=
                  Nat.mul_lt_mul_of_pos_left hB2 (by norm_num)
              _ = 2 ^ 31 * C z := by ring
          have h2 : 2 ^ 31 * C z ≤
              feeC highCharge Keep LowDonors Foot * C z :=
            Nat.mul_le_mul_right _ (by
              calc 2 ^ 31 ≤ 2 ^ 65 := by norm_num
                _ ≤ feeC highCharge Keep LowDonors Foot := hfee)
          omega
        · rintro (hlow | ⟨-, hns⟩)
          · exact absurd hlow hl
          · exact absurd hs hns
      · rw [feeB_of_not_shield gradeFactor hs]
        constructor
        · intro _
          exact Or.inr ⟨hk, hs⟩
        · intro _
          have hfee : feeC highCharge Keep LowDonors Foot ≤ 2 ^ 94 := by
            by_cases hf : Foot
            · rw [feeC_of_foot highCharge hk hl hf]
              norm_num
            · rw [feeC_of_donors_only highCharge hk hl hf]
          calc feeC highCharge Keep LowDonors Foot * C z
              ≤ 2 ^ 94 * C z := Nat.mul_le_mul_right _ hfee
            _ < 2 ^ 96 * C z :=
                Nat.mul_lt_mul_of_pos_right (by norm_num) hCpos
            _ ≤ gradeFactor * C z := Nat.mul_le_mul_right _ hgrade
            _ < gradeFactor * B z :=
                Nat.mul_lt_mul_of_pos_left hCB (by omega)
    · rw [feeC_of_not_keep highCharge hk]
      constructor
      · intro hlt
        omega
      · rintro (hlow | ⟨hkeep, -⟩)
        · exact absurd hlow hl
        · exact absurd hkeep hk

end Depth12FeeDichotomy

#print axioms Depth12FeeDichotomy.hc_mod_288
#print axioms Depth12FeeDichotomy.not_middle_form
#print axioms Depth12FeeDichotomy.not_image_form
#print axioms Depth12FeeDichotomy.middle_iff_foot
#print axioms Depth12FeeDichotomy.floorLow_iff_lowDonors
#print axioms Depth12FeeDichotomy.keep_iff
#print axioms Depth12FeeDichotomy.idxB_eq
#print axioms Depth12FeeDichotomy.feeC_cases
#print axioms Depth12FeeDichotomy.feeC_eq_one_iff
#print axioms Depth12FeeDichotomy.previous_lt_iff
