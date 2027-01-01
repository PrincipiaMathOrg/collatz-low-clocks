import Collatz.Community.Ledger.Row314D7Kernel

/-! Fee dichotomy for the nested row-7 Shield family donor `D` at its
actual caller `B7`, at the `Row314D7Kernel.weight L` rank.  Both points
are own-one (`% 576 = 82`) with grade `1`, so each fee is `2^30` exactly
on `Splus` and `2^128` off it; donor affordability is therefore exactly
`Splus (B7 w) → Splus (D w)`, with no intermediate fee level. -/
namespace CollatzConjecture.Row314D7FeeDichotomy

open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314FootRank (idx low factor)
open Row314MiddleFootprints (Allowed)
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

def D (w : ℕ) : ℕ := 15825768363154 + 95105071448064 * w
def B7 (w : ℕ) : ℕ := 1200413837323666 + 7213895789838336 * w

noncomputable abbrev fee : ℕ → ℕ :=
  Row314ShieldFloorDiscount.fee Row314D7Kernel.Safe

theorem D_mod576 (w : ℕ) : D w % 576 = 82 := by unfold D; omega
theorem B7_mod576 (w : ℕ) : B7 w % 576 = 82 := by unfold B7; omega

theorem relation (w : ℕ) : 27 * B7 w + 410 = 2048 * D w := by
  unfold D B7; ring

theorem D_lt_B7 (w : ℕ) : D w < B7 w := by unfold D B7; omega

theorem B7_lt (w : ℕ) : B7 w < 2 ^ 98 * D w := by
  have h1 : B7 w ≤ 76 * D w := by unfold D B7; omega
  have hpos : 0 < D w := by unfold D; omega
  have h2 : 76 * D w < 2 ^ 98 * D w :=
    Nat.mul_lt_mul_of_pos_right (by decide) hpos
  omega

theorem idx_D (w : ℕ) : idx (D w) = 362 := by
  unfold idx D; omega

theorem idx_B7 (w : ℕ) : idx (B7 w) = 658 := by
  unfold idx B7; omega

theorem grade_D (w : ℕ) : grade (idx (D w)) = 1 := by
  rw [idx_D]; decide

theorem grade_B7 (w : ℕ) : grade (idx (B7 w)) = 1 := by
  rw [idx_B7]; decide

theorem step_two_mul (s : ℕ) : shortcutStep (2 * s) = s := by
  unfold shortcutStep
  rw [if_pos ⟨s, by ring⟩]
  omega

theorem step_two_mul_add_one (s : ℕ) : shortcutStep (2 * s + 1) = 3 * s + 2 := by
  unfold shortcutStep
  rw [if_neg (by intro h; obtain ⟨r, hr⟩ := h; omega)]
  omega

theorem contact (w : ℕ) : shortcutStep^[11] (B7 w) = 9 * D w - 1 := by
    have e1 : shortcutStep (1200413837323666 + 7213895789838336 * w) = 600206918661833 + 3606947894919168 * w := by
      have h0 : 1200413837323666 + 7213895789838336 * w = 2 * (600206918661833 + 3606947894919168 * w) := by ring
      rw [h0, step_two_mul]
    have e2 : shortcutStep (600206918661833 + 3606947894919168 * w) = 900310377992750 + 5410421842378752 * w := by
      have h0 : 600206918661833 + 3606947894919168 * w = 2 * (300103459330916 + 1803473947459584 * w) + 1 := by ring
      rw [h0, step_two_mul_add_one]; ring
    have e3 : shortcutStep (900310377992750 + 5410421842378752 * w) = 450155188996375 + 2705210921189376 * w := by
      have h0 : 900310377992750 + 5410421842378752 * w = 2 * (450155188996375 + 2705210921189376 * w) := by ring
      rw [h0, step_two_mul]
    have e4 : shortcutStep (450155188996375 + 2705210921189376 * w) = 675232783494563 + 4057816381784064 * w := by
      have h0 : 450155188996375 + 2705210921189376 * w = 2 * (225077594498187 + 1352605460594688 * w) + 1 := by ring
      rw [h0, step_two_mul_add_one]; ring
    have e5 : shortcutStep (675232783494563 + 4057816381784064 * w) = 1012849175241845 + 6086724572676096 * w := by
      have h0 : 675232783494563 + 4057816381784064 * w = 2 * (337616391747281 + 2028908190892032 * w) + 1 := by ring
      rw [h0, step_two_mul_add_one]; ring
    have e6 : shortcutStep (1012849175241845 + 6086724572676096 * w) = 1519273762862768 + 9130086859014144 * w := by
      have h0 : 1012849175241845 + 6086724572676096 * w = 2 * (506424587620922 + 3043362286338048 * w) + 1 := by ring
      rw [h0, step_two_mul_add_one]; ring
    have e7 : shortcutStep (1519273762862768 + 9130086859014144 * w) = 759636881431384 + 4565043429507072 * w := by
      have h0 : 1519273762862768 + 9130086859014144 * w = 2 * (759636881431384 + 4565043429507072 * w) := by ring
      rw [h0, step_two_mul]
    have e8 : shortcutStep (759636881431384 + 4565043429507072 * w) = 379818440715692 + 2282521714753536 * w := by
      have h0 : 759636881431384 + 4565043429507072 * w = 2 * (379818440715692 + 2282521714753536 * w) := by ring
      rw [h0, step_two_mul]
    have e9 : shortcutStep (379818440715692 + 2282521714753536 * w) = 189909220357846 + 1141260857376768 * w := by
      have h0 : 379818440715692 + 2282521714753536 * w = 2 * (189909220357846 + 1141260857376768 * w) := by ring
      rw [h0, step_two_mul]
    have e10 : shortcutStep (189909220357846 + 1141260857376768 * w) = 94954610178923 + 570630428688384 * w := by
      have h0 : 189909220357846 + 1141260857376768 * w = 2 * (94954610178923 + 570630428688384 * w) := by ring
      rw [h0, step_two_mul]
    have e11 : shortcutStep (94954610178923 + 570630428688384 * w) = 142431915268385 + 855945643032576 * w := by
      have h0 : 94954610178923 + 570630428688384 * w = 2 * (47477305089461 + 285315214344192 * w) + 1 := by ring
      rw [h0, step_two_mul_add_one]; ring
    have hB : B7 w = 1200413837323666 + 7213895789838336 * w := rfl
    rw [show (11 : ℕ) = 10 + 1 from rfl, Function.iterate_succ_apply,
      show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply,
      show (9 : ℕ) = 8 + 1 from rfl, Function.iterate_succ_apply,
      show (8 : ℕ) = 7 + 1 from rfl, Function.iterate_succ_apply,
      show (7 : ℕ) = 6 + 1 from rfl, Function.iterate_succ_apply,
      show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply,
      show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply,
      show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply,
      show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply,
      show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply,
      Function.iterate_one, hB, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    unfold D; omega

/-- The old (pre-discount) price at an own-one grade-1 point. -/
theorem old_price {n : ℕ} (one : n % 576 = 82) (g : grade (idx n) = 1) :
    Row314ShieldFloor.price' Allowed n
      = if Shield n then 2 ^ 30 else 2 ^ 128 := by
  have h1 : Row314ShieldFloor.price' Allowed n
      = Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade n :=
    Row314ShieldFloor.non_five (by omega)
  rw [h1, Row314TwoFamilyPrice.off_six grade (by omega)]
  by_cases hs : Shield n
  · rw [if_pos hs, Row314FlexiblePrice.at_low grade one hs]
    rfl
  · rw [if_neg hs, Row314FlexiblePrice.at_grade grade one hs, g]
    rfl

/-- Fee dichotomy at any own-one grade-1 point. -/
theorem fee_eq {n : ℕ} (one : n % 576 = 82) (g : grade (idx n) = 1) :
    fee n = if Row314D7Kernel.Splus n then 2 ^ 30 else 2 ^ 128 := by
  by_cases hs : Row314D7Kernel.Safe n
  · have hplus : Row314D7Kernel.Splus n := Or.inr hs
    rw [if_pos hplus]
    show Row314InteriorDiscount.fee Row314D7Kernel.Safe
        (Row314ShieldFloor.price' Allowed) n = 2 ^ 30
    simp only [Row314InteriorDiscount.fee, hs, old_price one g, if_true]
    split_ifs <;> decide
  · by_cases hsh : Shield n
    · have hplus : Row314D7Kernel.Splus n := Or.inl hsh
      rw [if_pos hplus]
      show Row314InteriorDiscount.fee Row314D7Kernel.Safe
          (Row314ShieldFloor.price' Allowed) n = 2 ^ 30
      rw [Row314InteriorDiscount.fee_eq_of_out _ hs, old_price one g, if_pos hsh]
    · have hplus : ¬ Row314D7Kernel.Splus n :=
        fun hit => hit.elim hsh hs
      rw [if_neg hplus]
      show Row314InteriorDiscount.fee Row314D7Kernel.Safe
          (Row314ShieldFloor.price' Allowed) n = 2 ^ 128
      rw [Row314InteriorDiscount.fee_eq_of_out _ hs, old_price one g, if_neg hsh]

theorem fee_D (w : ℕ) :
    fee (D w) = if Row314D7Kernel.Splus (D w) then 2 ^ 30 else 2 ^ 128 :=
  fee_eq (D_mod576 w) (grade_D w)

theorem fee_B7 (w : ℕ) :
    fee (B7 w) = if Row314D7Kernel.Splus (B7 w) then 2 ^ 30 else 2 ^ 128 :=
  fee_eq (B7_mod576 w) (grade_B7 w)

/-- Weight at an own-one grade-1 point is fee times the point. -/
theorem weight_eq {n : ℕ} (one : n % 576 = 82) (g : grade (idx n) = 1)
    (L : ℕ) :
    Row314D7Kernel.weight L n
      = (if Row314D7Kernel.Splus n then 2 ^ 30 else 2 ^ 128) * n := by
  by_cases hplus : Row314D7Kernel.Splus n
  · rw [if_pos hplus]
    have h := Row314ShieldFloorDiscount.one_weight (A := Row314D7Kernel.Safe)
      L one hplus
    exact h
  · rw [if_neg hplus]
    have hs : ¬ Row314D7Kernel.Safe n := fun hit => hplus (Or.inr hit)
    have hsh : ¬ Shield n := fun hit => hplus (Or.inl hit)
    have h1 : Row314D7Kernel.weight L n
        = Row314ShieldFloor.weight' Allowed L n :=
      Row314ShieldFloorDiscount.weight_eq_of_out L hs
    rw [h1]
    have live : ThreeRow224Price.Live n := by
      have eq : n = 82 + 576 * (n / 576) := by omega
      rw [eq]
      exact Original54HeightOneRank.live _
    change ThreeRow314Price.weight L (Row314ShieldFloor.price' Allowed) _ n
      = 2 ^ 128 * n
    rw [ThreeRow314Price.at_open314 live (by omega), old_price one g,
      if_neg hsh]

theorem weight_D (L w : ℕ) :
    Row314D7Kernel.weight L (D w)
      = (if Row314D7Kernel.Splus (D w) then 2 ^ 30 else 2 ^ 128) * D w :=
  weight_eq (D_mod576 w) (grade_D w) L

theorem weight_B7 (L w : ℕ) :
    Row314D7Kernel.weight L (B7 w)
      = (if Row314D7Kernel.Splus (B7 w) then 2 ^ 30 else 2 ^ 128) * B7 w :=
  weight_eq (B7_mod576 w) (grade_B7 w) L

/-- Donor affordability at the actual caller, exactly. -/
theorem weight_lt_iff (L w : ℕ) :
    Row314D7Kernel.weight L (D w) < Row314D7Kernel.weight L (B7 w) ↔
      ¬ (Row314D7Kernel.Splus (B7 w) ∧ ¬ Row314D7Kernel.Splus (D w)) := by
  rw [weight_D, weight_B7]
  by_cases hD : Row314D7Kernel.Splus (D w)
  · rw [if_pos hD]
    by_cases hB : Row314D7Kernel.Splus (B7 w)
    · rw [if_pos hB]
      constructor
      · intro _; simp [hD]
      · intro _
        exact mul_lt_mul_of_pos_left (D_lt_B7 w) (by decide)
    · rw [if_neg hB]
      constructor
      · intro _; simp [hD]
      · intro _
        calc 2 ^ 30 * D w ≤ 2 ^ 128 * D w :=
              Nat.mul_le_mul_right _ (by decide)
          _ < 2 ^ 128 * B7 w :=
              mul_lt_mul_of_pos_left (D_lt_B7 w) (by decide)
  · rw [if_neg hD]
    by_cases hB : Row314D7Kernel.Splus (B7 w)
    · rw [if_pos hB]
      constructor
      · intro hlt
        exfalso
        have hge : 2 ^ 30 * B7 w < 2 ^ 128 * D w := by
          calc 2 ^ 30 * B7 w < 2 ^ 30 * (2 ^ 98 * D w) :=
                mul_lt_mul_of_pos_left (B7_lt w) (by decide)
            _ = 2 ^ 128 * D w := by ring
        omega
      · intro hbad
        exact absurd ⟨hB, hD⟩ hbad
    · rw [if_neg hB]
      constructor
      · intro _; simp [hB]
      · intro _
        exact mul_lt_mul_of_pos_left (D_lt_B7 w) (by decide)

#print axioms contact
#print axioms fee_D
#print axioms fee_B7
#print axioms weight_lt_iff

end CollatzConjecture.Row314D7FeeDichotomy
