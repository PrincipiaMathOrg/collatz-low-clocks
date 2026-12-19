import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.Row314D7FeeDichotomy

/-! # The gate-0 donor progression against row-7 `D` and `B7`: no double contact (part lean-9e8f8611d830)

Notation (`T = shortcutStep`):
- `donor t = 31129325362 + 19327352832 t` (`Row314DirectSupport.Donors.gate0`; slope `9·2^31`)
- `D w = 15825768363154 + 95105071448064 w` (slope `2^29 · odd`)
- `B7 w = 1200413837323666 + 7213895789838336 w` (slope `2^40 · odd`)

These are `Row314D7FeeDichotomy.D` and `Row314D7FeeDichotomy.B7`.

At these clocks every iterate below is one affine form in the parameter (a fixed parity word):
`T^i` on `donor` and `9·donor-1` for `i ≤ 31`, `T^j` on `D` and `9D-1` for `j ≤ 29`, and `T^j` on
`B7` and `9B7-1` for `j ≤ 40`.

* `upper_D`: for `i ≤ 31`, `j ≤ 29` and all `t, w`, the donor's upper arm `T^i (9·donor t - 1)`
  equals neither `T^j (9 D w - 1)` nor `T^j (D w)`.
* `upper_B7`: the same for `j ≤ 40` against `9 B7 w - 1` and `B7 w`.

  In every case the gcd of the two slopes separates the two constants, so the affine equation has
  no integer solution.
* Hence there is no double contact (lower arm together with upper arm, straight or crossed) between
  the donor and `D` or `B7` at these clocks. `no_double_D` and `no_double_B7` state this.
* The lower arm alone does meet. `lower_D`:
  `donor (4565447984 + 3^21 k) = T^28 (D (468637373 + 2^30 k))`, and `lower_B7`:
  `donor (249500070569 + 3^24 k) = T^39 (B7 (948550439 + 2^30 k))`. So the obstruction comes from
  the upper arm.

Contacts at larger clocks (non-affine, depending on the parity word) are not covered. -/

namespace CollatzConjecture.Row314Gate0DonorContacts

open Function
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 100000

def donor (t : ℕ) : ℕ := 31129325362 + 19327352832 * t

def donorForm : Form := ⟨31129325362, 19327352832⟩
def DForm : Form := ⟨15825768363154, 95105071448064⟩
def B7Form : Form := ⟨1200413837323666, 7213895789838336⟩

/-- The gcd of the slopes separates the constants. -/
def apart (F G : Form) : Bool :=
  F.constant % Nat.gcd F.slope G.slope ≠ G.constant % Nat.gcd F.slope G.slope

theorem apart_sound {F G : Form} (h : apart F G = true) (t w : ℕ) : value F t ≠ value G w := by
  unfold apart at h
  generalize hg : Nat.gcd F.slope G.slope = g at h
  have da : g ∣ F.slope := hg ▸ Nat.gcd_dvd_left _ _
  have db : g ∣ G.slope := hg ▸ Nat.gcd_dvd_right _ _
  obtain ⟨a, ha⟩ := da
  obtain ⟨b, hb⟩ := db
  intro e
  change F.constant + F.slope * t = G.constant + G.slope * w at e
  rw [ha, hb] at e
  have e2 : (F.constant + g * (a * t)) % g = (G.constant + g * (b * w)) % g := by
    rw [← mul_assoc, ← mul_assoc, e]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at e2
  exact (of_decide_eq_true h) e2

/-- All pairs of clocks `i ≤ I`, `j ≤ J` are `apart`. -/
def free (F G : Form) (I J : ℕ) : Bool :=
  (List.range (I+1)).all fun i => (List.range (J+1)).all fun j => apart (endpoint F i) (endpoint G j)

theorem free_sound {F G : Form} {I J : ℕ} (h : free F G I J = true) (pF : 2^I ∣ F.slope)
    (pG : 2^J ∣ G.slope) {i j : ℕ} (hi : i ≤ I) (hj : j ≤ J) (t w : ℕ) :
    shortcutStep^[i] (value F t) ≠ shortcutStep^[j] (value G w) := by
  rw [endpoint_value F i t ((pow_dvd_pow 2 hi).trans pF),
    endpoint_value G j w ((pow_dvd_pow 2 hj).trans pG)]
  simp only [free, List.all_eq_true, List.mem_range] at h
  exact apart_sound (h i (by omega) j (by omega)) t w

theorem donor_upper (t : ℕ) : 9 * donor t - 1 = value (upper donorForm) t :=
  (upper_value donorForm t (by decide)).symm

theorem D_val (w : ℕ) : Row314D7FeeDichotomy.D w = value DForm w := rfl
theorem B7_val (w : ℕ) : Row314D7FeeDichotomy.B7 w = value B7Form w := rfl

theorem D_upper (w : ℕ) : 9 * Row314D7FeeDichotomy.D w - 1 = value (upper DForm) w :=
  (upper_value DForm w (by decide)).symm

theorem B7_upper (w : ℕ) : 9 * Row314D7FeeDichotomy.B7 w - 1 = value (upper B7Form) w :=
  (upper_value B7Form w (by decide)).symm

theorem free_uD : free (upper donorForm) (upper DForm) 31 29 = true := by decide +kernel
theorem free_D : free (upper donorForm) DForm 31 29 = true := by decide +kernel
theorem free_uB7 : free (upper donorForm) (upper B7Form) 31 40 = true := by decide +kernel
theorem free_B7 : free (upper donorForm) B7Form 31 40 = true := by decide +kernel

theorem upper_D {i j : ℕ} (hi : i ≤ 31) (hj : j ≤ 29) (t w : ℕ) :
    shortcutStep^[i] (9 * donor t - 1) ≠ shortcutStep^[j] (9 * Row314D7FeeDichotomy.D w - 1) ∧
    shortcutStep^[i] (9 * donor t - 1) ≠ shortcutStep^[j] (Row314D7FeeDichotomy.D w) := by
  rw [donor_upper, D_upper, D_val]
  exact ⟨free_sound free_uD (by decide) (by decide) hi hj t w,
    free_sound free_D (by decide) (by decide) hi hj t w⟩

theorem upper_B7 {i j : ℕ} (hi : i ≤ 31) (hj : j ≤ 40) (t w : ℕ) :
    shortcutStep^[i] (9 * donor t - 1) ≠ shortcutStep^[j] (9 * Row314D7FeeDichotomy.B7 w - 1) ∧
    shortcutStep^[i] (9 * donor t - 1) ≠ shortcutStep^[j] (Row314D7FeeDichotomy.B7 w) := by
  rw [donor_upper, B7_upper, B7_val]
  exact ⟨free_sound free_uB7 (by decide) (by decide) hi hj t w,
    free_sound free_B7 (by decide) (by decide) hi hj t w⟩

/-- No straight double contact (`donor ~ D` and `9·donor-1 ~ 9D-1`) and no crossed double contact
(`donor ~ 9D-1` and `9·donor-1 ~ D`) at clocks `i, i' ≤ 31`, `j, j' ≤ 29`. -/
theorem no_double_D {i i' j j' : ℕ} (hi' : i' ≤ 31) (hj' : j' ≤ 29) (t w : ℕ) :
    ¬ (shortcutStep^[i] (donor t) = shortcutStep^[j] (Row314D7FeeDichotomy.D w) ∧
        shortcutStep^[i'] (9 * donor t - 1) = shortcutStep^[j'] (9 * Row314D7FeeDichotomy.D w - 1)) ∧
    ¬ (shortcutStep^[i] (donor t) = shortcutStep^[j] (9 * Row314D7FeeDichotomy.D w - 1) ∧
        shortcutStep^[i'] (9 * donor t - 1) = shortcutStep^[j'] (Row314D7FeeDichotomy.D w)) :=
  ⟨fun h => (upper_D hi' hj' t w).1 h.2, fun h => (upper_D hi' hj' t w).2 h.2⟩

/-- The same for `B7` at clocks `i, i' ≤ 31`, `j, j' ≤ 40`. -/
theorem no_double_B7 {i i' j j' : ℕ} (hi' : i' ≤ 31) (hj' : j' ≤ 40) (t w : ℕ) :
    ¬ (shortcutStep^[i] (donor t) = shortcutStep^[j] (Row314D7FeeDichotomy.B7 w) ∧
        shortcutStep^[i'] (9 * donor t - 1) = shortcutStep^[j'] (9 * Row314D7FeeDichotomy.B7 w - 1)) ∧
    ¬ (shortcutStep^[i] (donor t) = shortcutStep^[j] (9 * Row314D7FeeDichotomy.B7 w - 1) ∧
        shortcutStep^[i'] (9 * donor t - 1) = shortcutStep^[j'] (Row314D7FeeDichotomy.B7 w)) :=
  ⟨fun h => (upper_B7 hi' hj' t w).1 h.2, fun h => (upper_B7 hi' hj' t w).2 h.2⟩

/-- The lower arm alone meets `D` on an affine family. -/
theorem lower_D (k : ℕ) :
    donor (4565447984 + 10460353203 * k) =
      shortcutStep^[28] (Row314D7FeeDichotomy.D (468637373 + 1073741824 * k)) := by
  have hd : Row314D7FeeDichotomy.D (468637373 + 1073741824 * k) =
      value ⟨Row314D7FeeDichotomy.D 468637373, 95105071448064 * 1073741824⟩ k := by
    show 15825768363154 + 95105071448064 * (468637373 + 1073741824 * k) =
      (15825768363154 + 95105071448064 * 468637373) + 95105071448064 * 1073741824 * k
    ring
  have hc : donor (4565447984 + 10460353203 * k) =
      value ⟨donor 4565447984, 19327352832 * 10460353203⟩ k := by
    show 31129325362 + 19327352832 * (4565447984 + 10460353203 * k) =
      (31129325362 + 19327352832 * 4565447984) + 19327352832 * 10460353203 * k
    ring
  rw [hd, hc, endpoint_value _ 28 k (by decide +kernel)]
  exact congrArg (value · k) (by decide +kernel)

/-- The lower arm alone meets `B7` on an affine family. -/
theorem lower_B7 (k : ℕ) :
    donor (249500070569 + 282429536481 * k) =
      shortcutStep^[39] (Row314D7FeeDichotomy.B7 (948550439 + 1073741824 * k)) := by
  have hd : Row314D7FeeDichotomy.B7 (948550439 + 1073741824 * k) =
      value ⟨Row314D7FeeDichotomy.B7 948550439, 7213895789838336 * 1073741824⟩ k := by
    show 1200413837323666 + 7213895789838336 * (948550439 + 1073741824 * k) =
      (1200413837323666 + 7213895789838336 * 948550439) + 7213895789838336 * 1073741824 * k
    ring
  have hc : donor (249500070569 + 282429536481 * k) =
      value ⟨donor 249500070569, 19327352832 * 282429536481⟩ k := by
    show 31129325362 + 19327352832 * (249500070569 + 282429536481 * k) =
      (31129325362 + 19327352832 * 249500070569) + 19327352832 * 282429536481 * k
    ring
  rw [hd, hc, endpoint_value _ 39 k (by decide +kernel)]
  exact congrArg (value · k) (by decide +kernel)

#print axioms no_double_D
#print axioms no_double_B7
#print axioms lower_D
#print axioms lower_B7
end CollatzConjecture.Row314Gate0DonorContacts
