import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Lemma S(C) finiteness bound and periodicity: arithmetic/counting core

Formalization of the explicit bound arithmetic in tcejvan19's note
`n-f067e8d52d` (part `lean-d91ae16ee7dc`), building on the
fixed-padding dichotomy core. This is verification/formalization of
someone else's argument, not a new mechanism.

Contents, with `S = max(0, C - 199)` and `L = 2^228 / 3^151`:
1. `S` arithmetic: `S = 0` for `C ≤ 199`, `S = C - 199` for
   `C ≥ 199`, `C ≤ 199 + S`, `S ≤ C`, and `S(233) = 34`.
2. Cap bounds: for `Cap_g = (81/4) * 2^(-g) * L`,
   `2^(-g-8) < Cap_g < 2^(-g-6)` for every integer `g`.
3. Candidate counting: any finite candidate set injecting into the
   product of ranges of sizes `2^(4S+3)`, `C+3S+2`, `C+2S+1`,
   `2C+3S+1` has cardinality at most the product bound.
4. Periodicity: a period dividing `81 * 2^max(6,W)` with `W ≤ 2S`
   also divides `81 * 2^max(6,2S)`, hence is at most that.
5. `E` range: `min(g+7, 2g+13) ≤ E ≤ C+1-g` gives `E + g ≤ C+1`,
   the two cases `g ≥ -6` / `g ≤ -6` for the lower bound, and the
   width bound `E - (g+7) ≤ C - 2g - 6` in the first case. In
   particular there is no `E`-tail at fixed `C`.

Explicit remaining links (not proved here): the screen hypotheses
H1-H6 themselves, identification of candidates/period/`E` with the
actual fixed-padding admissibility at original Paid prices
(Paid/port/price/B/U/clock definitions), uniformity in `K` for
periodicity, and any Paid/Remaining composition. No callback is
discharged and Collatz is not proved.
-/

namespace LemmaSC

/-- `S = max(0, C - 199)`, in natural-number form. -/
def S (C : ℕ) : ℕ := C - 199

/-- The candidate-list product bound. -/
def boundOf (C s : ℕ) : ℕ :=
  2 ^ (4 * s + 3) * (C + 3 * s + 2) * (C + 2 * s + 1)
    * (2 * C + 3 * s + 1)

def bound (C : ℕ) : ℕ := boundOf C (S C)

/-- `L = 2^228 / 3^151`. -/
def L : ℚ := 2 ^ 228 / 3 ^ 151

/-- `Cap_g = (81/4) * 2^(-g) * L`. -/
def cap (g : ℤ) : ℚ := (81 / 4) * (2 : ℚ) ^ (-g) * L

theorem S_eq (C : ℕ) : S C = C - 199 := rfl

theorem S_eq_zero_of_le {C : ℕ} (h : C ≤ 199) : S C = 0 := by
  rw [S_eq]; omega

theorem S_eq_of_ge {C : ℕ} (h : 199 ≤ C) : S C + 199 = C := by
  rw [S_eq]; omega

theorem le_add_S (C : ℕ) : C ≤ 199 + S C := by
  rw [S_eq]; omega

theorem S_le (C : ℕ) : S C ≤ C := by
  rw [S_eq]; omega

theorem S_233 : S 233 = 34 := by decide

theorem bound_pos (C : ℕ) : 0 < bound C := by
  simp [bound, boundOf]

/-- The key rational estimate `1/256 < 81L/4 < 1/64`. -/
theorem key : (1 : ℚ) / 256 < 81 / 4 * L ∧ 81 / 4 * L < 1 / 64 := by
  constructor <;> norm_num [L]

/-- Cap bounds at every integer grade. -/
theorem cap_bounds (g : ℤ) :
    (2 : ℚ) ^ (-g - 8) < cap g ∧ cap g < (2 : ℚ) ^ (-g - 6) := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (-g) := zpow_pos (by norm_num) _
  have h8 : (2 : ℚ) ^ (-g - 8) = (2 : ℚ) ^ (-g) * (1 / 256) := by
    rw [show (-g - 8 : ℤ) = -g + (-8) by ring, zpow_add₀ (by norm_num)]
    norm_num
  have h6 : (2 : ℚ) ^ (-g - 6) = (2 : ℚ) ^ (-g) * (1 / 64) := by
    rw [show (-g - 6 : ℤ) = -g + (-6) by ring, zpow_add₀ (by norm_num)]
    norm_num
  have hcap : cap g = (2 : ℚ) ^ (-g) * (81 / 4 * L) := by
    simp [cap]; ring
  constructor
  · rw [h8, hcap]
    exact mul_lt_mul_of_pos_left key.1 hpos
  · rw [h6, hcap]
    exact mul_lt_mul_of_pos_left key.2 hpos

/- Candidate counting: an injection into the product of the four
ranges bounds the candidate cardinality by `bound C`. The injection
itself (screen hypotheses H1-H6) is an explicit input. -/
theorem candidate_card_le_aux {α : Type*} (a b c d : ℕ) (cand : Finset α)
    (f : α → ℕ × ℕ × ℕ × ℕ)
    (hmaps : ∀ x ∈ cand, f x ∈ Finset.range a
      ×ˢ (Finset.range b ×ˢ (Finset.range c ×ˢ Finset.range d)))
    (hinj : Set.InjOn f cand) :
    cand.card ≤ a * (b * (c * d)) := by
  have hsub : cand.image f ⊆ Finset.range a
      ×ˢ (Finset.range b ×ˢ (Finset.range c ×ˢ Finset.range d)) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hmaps y hy
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product,
    Finset.card_product, Finset.card_product, Finset.card_range,
    Finset.card_range, Finset.card_range, Finset.card_range] at h
  exact h

theorem candidate_card_le {α : Type*} (C s : ℕ) (cand : Finset α)
    (f : α → ℕ × ℕ × ℕ × ℕ)
    (hmaps : ∀ a ∈ cand, f a ∈ Finset.range (2 ^ (4 * s + 3))
      ×ˢ (Finset.range (C + 3 * s + 2)
      ×ˢ (Finset.range (C + 2 * s + 1)
      ×ˢ Finset.range (2 * C + 3 * s + 1))))
    (hinj : Set.InjOn f cand) :
    cand.card ≤ boundOf C s := by
  have h := candidate_card_le_aux (2 ^ (4 * s + 3)) (C + 3 * s + 2)
    (C + 2 * s + 1) (2 * C + 3 * s + 1) cand f hmaps hinj
  calc cand.card ≤ 2 ^ (4 * s + 3)
        * ((C + 3 * s + 2) * ((C + 2 * s + 1)
          * (2 * C + 3 * s + 1))) := h
    _ = boundOf C s := by unfold boundOf; ring

/-- Periodicity: with `W ≤ 2S`, a period dividing `81 * 2^max(6,W)`
also divides, and hence is at most, `81 * 2^max(6,2S)`. -/
theorem period_dvd_le {p W C : ℕ} (hW : W ≤ 2 * S C)
    (hp : p ∣ 81 * 2 ^ max 6 W) :
    p ∣ 81 * 2 ^ max 6 (2 * S C) ∧ p ≤ 81 * 2 ^ max 6 (2 * S C) := by
  have hdvd : p ∣ 81 * 2 ^ max 6 (2 * S C) :=
    dvd_trans hp (mul_dvd_mul_left 81
      (pow_dvd_pow 2 (max_le_max le_rfl hW)))
  exact ⟨hdvd, Nat.le_of_dvd (by positivity) hdvd⟩

/-- The `E` range: upper bound, lower-bound cases, and width. -/
theorem e_range {g E C : ℤ}
    (hlo : min (g + 7) (2 * g + 13) ≤ E) (hhi : E ≤ C + 1 - g) :
    E + g ≤ C + 1
      ∧ (-6 ≤ g → g + 7 ≤ E)
      ∧ (g ≤ -6 → 2 * g + 13 ≤ E)
      ∧ (-6 ≤ g → E - (g + 7) ≤ C - 2 * g - 6) := by
  refine ⟨by linarith, fun hg => ?_, fun hg => ?_, fun hg => by linarith⟩
  · have : min (g + 7) (2 * g + 13) = g + 7 := by
      rw [min_eq_left]; linarith
    omega
  · have : min (g + 7) (2 * g + 13) = 2 * g + 13 := by
      rw [min_eq_right]; linarith
    omega

end LemmaSC

#print axioms LemmaSC.cap_bounds
#print axioms LemmaSC.candidate_card_le
#print axioms LemmaSC.period_dvd_le
#print axioms LemmaSC.e_range
