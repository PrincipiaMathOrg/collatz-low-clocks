import Collatz.Community.Ledger.Node1156X66Crossed
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.Lower16ThirdCost
import Collatz.Community.Ledger.Row314BatchMixedPrice

set_option exponentiation.threshold 4096
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-!
# The 2089-bit physical X = 66 payment at the original weight

Part `lean-04fd6091017d`, claim of n-35ede1aa79 ("Independent direct physical payment").

On the hard line of n-ad05ced0bb, `X = 89603608130323343 + 3^39 t`,
`B(z) = 2223208050643090 + 5135673858195456 z`, `z = 23184 + 2^20 t`.
The class `X = 66 + 2^2089 w` is `t = t0 + 2^2089 n`, `w = w0 + 3^39 n` (`n : ℕ`, `w0 > 0`).
The helper is `d = O(2^193 3^928 w)` with `O z = 1524834053938 + 3522410053632 z`.

Proved here, for every `n`:
* the clock-2139 arms of `B` equal the clock-222 arms of `d`:
  `T^2139 B = 2 + 3^1051 w = T^222 d`, `T^2139 (9B-1) = 1 + 3^1048 w = T^222 (9d-1)`;
* `old d ≤ K * (2^65 * d) < B ≤ old B` for the original
  `old = Row314CrossedFloorBatchCriterion.weight` and `K = Row314CostedPointed.K`
  (the owner price `Lower16ThirdCost.owner_exact` with the subset-weight ceiling
  `Row314BatchMixedPrice.ceiling`, and `Row314BatchMixedPrice.physical`);
* hence the literal third disjunct of `Row314CommonRank.Paid old h` at every `h` with
  `parent h = B` (`paid`).
-/

namespace CollatzConjecture.X66PaidAtWeight

open Node1156X66Crossed (T iter oddCount transport)
open Row314CommonRank (parent Guard)

/-- Least positive `w` of the class. -/
def w0 : ℕ := 1319669346531912667

/-- Corresponding `t`. -/
def t0 : ℕ := 23141800054193861335524240186091993717052307785401571357083738660749423311978710243797777957302128265716645404879189545518367865448161429566094155492769419206143878593060590478258131962400457271939916591810472393784213010562031747392649499119249371617703233548230563465362202839543401214978617128285528760836546105609613131447129926720926895516629603992750888770296747337909702339349629489171438475152079684517055286943743867511075126679360203824205962237457317453468867145256107261916460269223705837824409349598625148275844529095622775148324531020661188993122042229446280875507473919741642509783706216924628541399368397541535481

def tOf (n : ℕ) : ℕ := t0 + 2 ^ 2089 * n
def wOf (n : ℕ) : ℕ := w0 + 3 ^ 39 * n

/-- The buyer `B(23184 + 2^20 t)` on the hard line. -/
def BAt (n : ℕ) : ℕ := 2223208050643090 + 5135673858195456 * (23184 + 2 ^ 20 * tOf n)

/-- The helper `d = O(2^193 3^928 w)`. -/
def dAt (n : ℕ) : ℕ := Lower16SiblingPrice.O (2 ^ 193 * 3 ^ 928 * wOf n)

/-- The row index of the helper: `parent (hd n) = dAt n`. -/
def hd (n : ℕ) : ℕ := 5294562687 + 12230590464 * (2 ^ 193 * 3 ^ 928 * wOf n)

theorem base_eq : 89603608130323343 + 3 ^ 39 * t0 = 66 + 2 ^ 2089 * w0 := by
  decide +kernel

/-- The class is exactly `X = 66 + 2^2089 w` on the hard line. -/
theorem x_eq (n : ℕ) : 89603608130323343 + 3 ^ 39 * tOf n = 66 + 2 ^ 2089 * wOf n := by
  unfold tOf wOf
  calc 89603608130323343 + 3 ^ 39 * (t0 + 2 ^ 2089 * n)
      = (89603608130323343 + 3 ^ 39 * t0) + 3 ^ 39 * 2 ^ 2089 * n := by ring
    _ = (66 + 2 ^ 2089 * w0) + 3 ^ 39 * 2 ^ 2089 * n := by rw [base_eq]
    _ = 66 + 2 ^ 2089 * (w0 + 3 ^ 39 * n) := by ring

theorem w_pos (n : ℕ) : 0 < wOf n := by unfold wOf w0; omega

theorem B_row (n : ℕ) : BAt n % 576 = 82 := by
  have h : BAt n = 82 + 576 * (3859736199033 + 8916100448256 * (23184 + 2 ^ 20 * tOf n)) := by
    unfold BAt; ring
  rw [h, Nat.add_mul_mod_self_left]

theorem d_parent (n : ℕ) : parent (hd n) = dAt n := by
  unfold parent hd dAt Lower16SiblingPrice.O; ring

theorem d_pos (n : ℕ) : 0 < dAt n := by
  unfold dAt; generalize 2 ^ 193 * 3 ^ 928 * wOf n = u; unfold Lower16SiblingPrice.O; omega

theorem d_mod_nine (n : ℕ) : dAt n % 9 = 1 := by
  unfold dAt; generalize 2 ^ 193 * 3 ^ 928 * wOf n = u; unfold Lower16SiblingPrice.O; omega

theorem guard (n : ℕ) : Guard (hd n) := by
  generalize hu : 2 ^ 193 * 3 ^ 928 * wOf n = u
  have e : hd n = 5294562687 + 12230590464 * u := by rw [← hu]; rfl
  rw [e]
  rintro (⟨z, hz⟩ | ⟨z, hz⟩ | ⟨g, w, hw, _⟩)
  · change 46 + 162 * (5294562687 + 12230590464 * u) = 64 * z at hz; omega
  · change 56 + 216 * (5294562687 + 12230590464 * u) = 128 * z at hz; omega
  · have hdvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := hdvd
    rw [hz] at hw
    change 3 * (82 + 288 * (5294562687 + 12230590464 * u)) = 278 + 4194304 * z at hw
    omega

/-! ## Affine forms and the exact base replays -/

theorem B_affine (n : ℕ) : BAt n = BAt 0 + 2 ^ 2139 * (3 ^ 14 * n) := by
  unfold BAt tOf; ring

theorem B_upper_affine (n : ℕ) : 9 * BAt n - 1 = (9 * BAt 0 - 1) + 2 ^ 2139 * (3 ^ 16 * n) := by
  have h := B_affine n
  have key : 9 * BAt n = 9 * BAt 0 + 2 ^ 2139 * (3 ^ 16 * n) := by rw [h]; ring
  have p0 : 0 < BAt 0 := by unfold BAt; omega
  omega

theorem d_affine (n : ℕ) : dAt n = dAt 0 + 2 ^ 222 * (3 ^ 975 * n) := by
  unfold dAt wOf Lower16SiblingPrice.O; ring

theorem d_upper_affine (n : ℕ) : 9 * dAt n - 1 = (9 * dAt 0 - 1) + 2 ^ 222 * (3 ^ 977 * n) := by
  have h := d_affine n
  have key : 9 * dAt n = 9 * dAt 0 + 2 ^ 222 * (3 ^ 977 * n) := by rw [h]; ring
  have p0 := d_pos 0
  omega

theorem base_B : iter 2139 (BAt 0) = 2 + 3 ^ 1051 * w0 ∧ oddCount 2139 (BAt 0) = 1076 := by
  decide +kernel

theorem base_B_upper :
    iter 2139 (9 * BAt 0 - 1) = 1 + 3 ^ 1048 * w0 ∧ oddCount 2139 (9 * BAt 0 - 1) = 1071 := by
  decide +kernel

theorem base_d : iter 222 (dAt 0) = 2 + 3 ^ 1051 * w0 ∧ oddCount 222 (dAt 0) = 115 := by
  decide +kernel

theorem base_d_upper :
    iter 222 (9 * dAt 0 - 1) = 1 + 3 ^ 1048 * w0 ∧ oddCount 222 (9 * dAt 0 - 1) = 110 := by
  decide +kernel

/-! ## The four arms, uniformly in `n` -/

theorem arm_B (n : ℕ) : iter 2139 (BAt n) = 2 + 3 ^ 1051 * wOf n := by
  rw [B_affine, transport 2139 2139 (BAt 0) (3 ^ 14 * n) (le_refl _), base_B.1, base_B.2]
  unfold wOf; ring

theorem arm_B_upper (n : ℕ) : iter 2139 (9 * BAt n - 1) = 1 + 3 ^ 1048 * wOf n := by
  rw [B_upper_affine, transport 2139 2139 (9 * BAt 0 - 1) (3 ^ 16 * n) (le_refl _),
    base_B_upper.1, base_B_upper.2]
  unfold wOf; ring

theorem arm_d (n : ℕ) : iter 222 (dAt n) = 2 + 3 ^ 1051 * wOf n := by
  rw [d_affine, transport 222 222 (dAt 0) (3 ^ 975 * n) (le_refl _), base_d.1, base_d.2]
  unfold wOf; ring

theorem arm_d_upper (n : ℕ) : iter 222 (9 * dAt n - 1) = 1 + 3 ^ 1048 * wOf n := by
  rw [d_upper_affine, transport 222 222 (9 * dAt 0 - 1) (3 ^ 977 * n) (le_refl _),
    base_d_upper.1, base_d_upper.2]
  unfold wOf; ring

theorem iter_eq (k x : ℕ) : iter k x = shortcutStep^[k] x := by
  have hT : T = shortcutStep := eq_shortcutStep_of_mod_two fun _ => rfl
  rw [← hT]
  exact eq_iterate_of_succ (fun _ => rfl) (fun _ _ => rfl) k x

/-- The parallel contacts: clock-2139 arms of `B` equal the clock-222 arms of `d`. -/
theorem contacts (n : ℕ) :
    shortcutStep^[2139] (BAt n) = shortcutStep^[222] (dAt n) ∧
      shortcutStep^[2139] (9 * BAt n - 1) = shortcutStep^[222] (9 * dAt n - 1) := by
  rw [← iter_eq, ← iter_eq, ← iter_eq, ← iter_eq, arm_B, arm_d, arm_B_upper, arm_d_upper]
  exact ⟨rfl, rfl⟩

/-! ## Prices at the original weight -/

theorem gap_base :
    Row314CostedPointed.K * (2 ^ 65 * dAt 0) < BAt 0 := by
  decide +kernel

theorem gap_slope :
    Row314CostedPointed.K * (2 ^ 65 * (2 ^ 222 * 3 ^ 975)) ≤ 2 ^ 2139 * 3 ^ 14 := by
  decide +kernel

private theorem affine_lt {a d0 s b0 S n : ℕ} (h1 : a * d0 < b0) (h2 : a * s ≤ S) :
    a * (d0 + s * n) < b0 + S * n := by
  rw [mul_add, ← mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right n h2)

/-- The physical middle comparison `K * 2^65 * d < B`. -/
theorem gap (n : ℕ) : Row314CostedPointed.K * (2 ^ 65 * dAt n) < BAt n := by
  have hdA := d_affine n
  have hbA := B_affine n
  have e1 : 2 ^ 65 * dAt n = 2 ^ 65 * dAt 0 + (2 ^ 65 * (2 ^ 222 * 3 ^ 975)) * n := by
    rw [hdA]; ring
  have e2 : BAt n = BAt 0 + (2 ^ 2139 * 3 ^ 14) * n := by rw [hbA]; ring
  rw [e1, e2]
  exact affine_lt gap_base gap_slope

/-- Owner price and subset-weight ceiling: `old d ≤ K * (2^65 * d)`. -/
theorem old_d (n : ℕ) :
    Row314CrossedFloorBatchCriterion.weight (dAt n) ≤ Row314CostedPointed.K * (2 ^ 65 * dAt n) := by
  have c : Row314CrossedFloorBatchCriterion.weight (dAt n) ≤ _ :=
    Row314BatchMixedPrice.ceiling _ (dAt n)
  have e := Lower16ThirdCost.owner_exact (L := ThreeRow224Closed.scale) (d_parent n) (guard n)
  rw [d_parent n] at e
  have e' : Lower16SiblingPrice.stock ThreeRow224Closed.scale (dAt n) = 2 ^ 65 * dAt n := e
  refine c.trans (le_of_eq ?_)
  exact congrArg (Row314CostedPointed.K * ·) e'

/-- The physical floor at the buyer: `B ≤ old B`. -/
theorem old_B (n : ℕ) : BAt n ≤ Row314CrossedFloorBatchCriterion.weight (BAt n) :=
  Row314BatchMixedPrice.physical _ (B_row n)

theorem cheaper (n : ℕ) :
    Row314CrossedFloorBatchCriterion.weight (dAt n) <
      Row314CrossedFloorBatchCriterion.weight (BAt n) :=
  ((old_d n).trans_lt (gap n)).trans_le (old_B n)

/-- The original `Row314CommonRank.Paid` disjunct at every caller `parent h = B` of the
2089-bit `X = 66` class. -/
theorem paid (n h : ℕ) (atB : parent h = BAt n) :
    Row314CommonRank.Paid Row314CrossedFloorBatchCriterion.weight h := by
  refine Or.inr (Or.inr (Or.inl ⟨dAt n, d_pos n, d_mod_nine n, ?_, ?_, ?_⟩))
  · rw [atB]; exact cheaper n
  · rw [atB]; exact ⟨2139, 222, (contacts n).1⟩
  · rw [atB]; exact ⟨2139, 222, (contacts n).2⟩

/-- The same, as `PaidCrossed` (the form excluded by `Row314CrossedFloorBatchCriterion.Remaining`). -/
theorem paidCrossed (n h : ℕ) (atB : parent h = BAt n) :
    Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h :=
  Or.inl (paid n h atB)

end CollatzConjecture.X66PaidAtWeight
