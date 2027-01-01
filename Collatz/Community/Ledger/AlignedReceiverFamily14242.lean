import Collatz.Community.Ledger.AffineContactOddGap
import Collatz.Community.Ledger.AlignedReceiverPaid

/-!
# Numerical premises for the family (14242,39897,-5) of n-da3d922ac8

`B v = B0 + B1 v` is the parent progression `b + w j` on the grid `j = z + 2^256 v`
(`w = 2^316 3^32`), `U v = T^[317] (9 B v - 1)` and `D v = 10 + 144 (U v - 152)/2187`.
For every `v` we prove `154 ≤ D`, `D % 144 = 10`, `D < B < 9·196609·D`,
`196609·T^[86] B ≤ B`, `196609·T^[79] D ≤ B` and the meeting `T^[317](9B-1) = T^[4](9D-1)`.
These are the numerical hypotheses of `AlignedReceiverPaid.paid_of_row_zero`; the
row-zero survival of `4D-1` and `S B` are NOT proved here.
Constants are evaluated by the kernel (`decide +kernel`, no native code);
`AffineContactOddGap.iter_affine` moves them along the progression.
-/

namespace CollatzConjecture.AlignedReceiverFamily14242
open ThreeGradeLadder AffineContactOddGap

def b : ℕ := 24101688233799814630463073519614284925841163709088118555870476911369753878760822655625977732702087030510882778
def z : ℕ := 11505459521391305845507219962254800291254588499705647507761292749075664160935
def w : ℕ := 2^316 * 3^32
def B0 : ℕ := b + w*z
def B1 : ℕ := w * 2^256
def c0 : ℕ := 9*B0 - 1
def u0 : ℕ := shortcutStep^[317] c0
def us : ℕ := 3^(oddc 317 c0) * (2^255 * 9 * 3^32)
def d0 : ℕ := 10 + 144*((u0-152)/2187)
def d1 : ℕ := 144*(us/2187)

theorem u0_mod : u0 % 2187 = 152 := by decide +kernel
theorem us_dvd : us % 2187 = 0 := by decide +kernel
theorem c0_pos : 1 ≤ 9*B0 := by decide +kernel
theorem X_eq : 9*B1 = 2^317 * (2^255 * 9 * 3^32) := by decide +kernel
theorem d0_ge : 154 ≤ d0 := by decide +kernel
theorem d0_lt : d0 < B0 := by decide +kernel
theorem d1_lt : d1 < B1 := by decide +kernel
theorem nine_d0 : B0 < 9*196609*d0 := by decide +kernel
theorem nine_d1_ge : B1 ≤ 9*196609*d1 := by decide +kernel
theorem B1_eq : B1 = 2^86 * (B1 / 2^86) := by decide +kernel
theorem bLow0 : 196609 * shortcutStep^[86] B0 ≤ B0 := by decide +kernel
theorem bLow1 : 196609 * (3^(oddc 86 B0) * (B1/2^86)) ≤ B1 := by decide +kernel
theorem d1_eq : d1 = 2^79 * (d1 / 2^79) := by decide +kernel
theorem dLow0 : 196609 * shortcutStep^[79] d0 ≤ B0 := by decide +kernel
theorem dLow1 : 196609 * (3^(oddc 79 d0) * (d1/2^79)) ≤ B1 := by decide +kernel
theorem nine_d1 : 9*d1 = 2^4 * (9*d1/2^4) := by decide +kernel
theorem meet0 : shortcutStep^[4] (9*d0-1) = u0 := by decide +kernel
theorem meet1 : 3^(oddc 4 (9*d0-1)) * (9*d1/2^4) = us := by decide +kernel

/-- The parent `B` on the grid. -/
def B (v : ℕ) : ℕ := B0 + B1*v
/-- The helper `D` read off the 317-step upper arm. -/
def D (v : ℕ) : ℕ := 10 + 144*((shortcutStep^[317] (9*B v - 1) - 152)/2187)

theorem upper (v : ℕ) : shortcutStep^[317] (9*B v - 1) = u0 + us*v := by
  have e : 9*B v - 1 = c0 + 2^317 * ((2^255 * 9 * 3^32) * v) := by
    have h1 := c0_pos; have h2 := X_eq
    unfold B c0; rw [Nat.mul_add, ← mul_assoc 9 B1 v, h2]; ring_nf; omega
  rw [e, iter_affine]; unfold u0 us; ring

theorem D_eq (v : ℕ) : D v = d0 + d1*v := by
  unfold D; rw [upper]
  obtain ⟨a, ha⟩ : 2187 ∣ u0 - 152 := by have := u0_mod; omega
  obtain ⟨c, hc⟩ : 2187 ∣ us := Nat.dvd_of_mod_eq_zero us_dvd
  have hu : 152 ≤ u0 := by have := u0_mod; omega
  have : u0 + us*v - 152 = 2187*(a + c*v) := by rw [hc, mul_assoc]; omega
  rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  unfold d0 d1; rw [ha, hc, Nat.mul_div_cancel_left _ (by norm_num),
    Nat.mul_div_cancel_left _ (by norm_num)]; ring

theorem premises (v : ℕ) :
    154 ≤ D v ∧ D v % 144 = 10 ∧ D v < B v ∧ B v < 9*196609*D v ∧
    196609 * shortcutStep^[86] (B v) ≤ B v ∧
    196609 * shortcutStep^[79] (D v) ≤ B v ∧
    shortcutStep^[317] (9*B v - 1) = shortcutStep^[4] (9*D v - 1) := by
  have hD := D_eq v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD]; exact le_trans d0_ge (Nat.le_add_right _ _)
  · unfold D; omega
  · rw [hD]; unfold B
    exact Nat.add_lt_add_of_lt_of_le d0_lt (Nat.mul_le_mul_right v (le_of_lt d1_lt))
  · rw [hD]; unfold B
    have h0 := nine_d0
    have h1 : B1*v ≤ 9*196609*d1*v := Nat.mul_le_mul_right v nine_d1_ge
    rw [Nat.mul_add, ← mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le h0 h1
  · unfold B
    have e : B0 + B1*v = B0 + 2^86 * ((B1/2^86)*v) := by
      conv_lhs => rw [B1_eq]
      ring
    rw [e, iter_affine]
    have h0 := bLow0; have h1 := bLow1
    have h2 : 196609 * (3^(oddc 86 B0) * ((B1/2^86)*v)) ≤ B1*v := by
      calc _ = 196609 * (3^(oddc 86 B0) * (B1/2^86)) * v := by ring
        _ ≤ B1*v := Nat.mul_le_mul_right v h1
    rw [← e]; nlinarith
  · rw [hD]; unfold B
    have e : d0 + d1*v = d0 + 2^79 * ((d1/2^79)*v) := by
      conv_lhs => rw [d1_eq]
      ring
    rw [e, iter_affine]
    have h0 := dLow0; have h1 := dLow1
    have h2 : 196609 * (3^(oddc 79 d0) * ((d1/2^79)*v)) ≤ B1*v := by
      calc _ = 196609 * (3^(oddc 79 d0) * (d1/2^79)) * v := by ring
        _ ≤ B1*v := Nat.mul_le_mul_right v h1
    nlinarith
  · rw [upper, hD]
    have e : 9*(d0 + d1*v) - 1 = (9*d0 - 1) + 2^4 * ((9*d1/2^4)*v) := by
      have := d0_ge
      have h := nine_d1
      have : 9*d1*v = 2^4 * ((9*d1/2^4)*v) := by
        calc 9*d1*v = 2^4 * (9*d1/2^4) * v := by rw [← h]
          _ = _ := by ring
      rw [Nat.mul_add, ← mul_assoc, this]; omega
    rw [e, iter_affine, meet0, ← meet1]; ring

/-- On this family strict Below pays `Q P B`, given only the two membership inputs:
`B` is in the sparse set and the helper's row-zero source survives. -/
theorem paid_on_family {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (hB : TriplingMersenneSupport.S (B v))
    (live : TriplingOneFamilySparseRequests.drops (4*D v-1) (Nat.size (4*D v-1)) (4*D v-1) = false)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B v)) :
    TriplingOneFamilySparseRequests.Q P (B v) := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := premises v
  exact AlignedReceiverPaid.paid_of_row_zero hp hB h1 h2 live h3 below h5 h6 h7

end CollatzConjecture.AlignedReceiverFamily14242

#print axioms CollatzConjecture.AlignedReceiverFamily14242.premises
#print axioms CollatzConjecture.AlignedReceiverFamily14242.paid_on_family
