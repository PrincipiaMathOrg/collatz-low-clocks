import Collatz.Community.Ledger.ThreeRow303Closed
import Collatz.Community.Ledger.ThreeRow314StoppedArms

/-! # Row 314 at the row-303-closed rank: prices and the stopped-arm gate

`ThreeRow303Closed.residue_agreement_iff_remaining` works at `ThreeRow303Closed.weight =
ThreeLowPairRank.W (2^34)`. There every row-303 number is lifted (factor at least `step (2^34)`),
while row-224 numbers below height eight keep factor one and their companion-seven price, and no
number is charged less than its companion-seven price. Stopped-arm certificates whose helpers are
row-224 numbers below height eight therefore survive at that rank. To keep them usable at later
ranks they are stated for any rank function `W` with

* `LowOK W`: row-224 helpers below height eight cost at most their companion-seven price;
* `CallerOK W`: row-314 numbers cost at least their companion-seven price.

## Main results
* `weight_ge`, `weight_low`, `weight_caller`: `ThreeRow303Closed.weight` satisfies both.
* `price224`, `price224w`: helper bounds `7296 * c`, and `4617 * c` off `c / 288 ≡ 9 mod 12`.
* `gate`: the stopped-arm gate for an arbitrary rank function.
* `callerOne`, ..., `callerSpecial`: the seven caller floors of `ThreeRow314StoppedArms`.
-/

namespace CollatzConjecture.ThreeRow314BaseArmsCore

open TriplingNineStackedThree ThreeGradeLadder ThreeOriginalPrices

noncomputable abbrev weight := ThreeRow303Closed.weight

private theorem not_pow_dvd {k m x : ℕ} (hkm : k ≤ m) (h : ¬ 2^k ∣ x) : ¬ 2^m ∣ x :=
  fun hm => h ((Nat.pow_dvd_pow 2 hkm).trans hm)

/-- Sharper old-rank price of a row-224 helper of height below eight off `k ≡ 9 mod 12`. -/
theorem price224w7 (c : ℕ) (h1 : c % 288 = 244) (h2 : ¬ 256 ∣ 56 + 72 * (c / 288))
    (h3 : (c / 288) % 12 ≠ 9) : ThreeCompanionSevenRank.W c ≤ 4617 * c := by
  have bot : Bottom c := Or.inl h1
  have h8 : ¬ 2^8 ∣ 56 + 72 * (c / 288) := by rw [show (2:ℕ)^8 = 256 by norm_num]; exact h2
  have h13 : ¬ 2^13 ∣ 56 + 72 * (c / 288) := not_pow_dvd (by norm_num) h8
  have h19 : ¬ 2^19 ∣ 56 + 72 * (c / 288) := not_pow_dvd (by norm_num) h8
  have h21 : ¬ 2^21 ∣ c - 20 := by
    intro h
    apply h2
    obtain ⟨m, hm⟩ := h
    refine ⟨2048 * m, ?_⟩
    norm_num at hm
    omega
  rw [ThreeCompanionSevenRank.W, if_pos (Or.inl ⟨h1, h8⟩), ThreeDeepShiftRank.W,
    if_pos (Or.inl ⟨h1, h8⟩), ThreeAllRowsDropRank.W, if_pos (Or.inl ⟨h1, h13⟩),
    ThreeHeightFourNineRank.W, if_pos (Or.inl ⟨h1, h21⟩), ThreeHeightFourTransferRank.W,
    if_neg (by rintro ⟨h, _, _⟩; omega), ThreeSharedEndpointRank.W,
    if_neg (by
      rintro (h | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact h bot
      · exact h19 h
      · omega
      · omega),
    if_neg (by rintro ⟨h, _, _⟩; omega), residueRank, residueMultiplier, if_pos h1,
    rank_bottom c bot, weight224]
  split <;> omega

/-- No number is cheaper at `weight` than at the companion-seven rank. -/
theorem weight_ge (b : ℕ) : ThreeCompanionSevenRank.W b ≤ weight b := by
  have h6 : ThreeCompanionSevenRank.W b ≤ ThreeHeightSixRank.W b := by
    unfold ThreeHeightSixRank.W
    split
    · exact le_rfl
    · exact Nat.le_mul_of_pos_left _ (by decide)
  have hs : 0 < ThreeLowPairRank.step (2^34) := Nat.succ_pos _
  have f : 0 < ThreeLowPairRank.factor (2^34) b := by
    unfold ThreeLowPairRank.factor
    split_ifs
    · exact hs
    · exact Nat.one_pos
    · exact Nat.mul_pos hs hs
  calc ThreeCompanionSevenRank.W b ≤ ThreeHeightSixRank.W b := h6
    _ ≤ ThreeLowPairRank.factor (2^34) b * ThreeHeightSixRank.W b := Nat.le_mul_of_pos_left _ f

private theorem weight_eq224 (c : ℕ) (h1 : c % 288 = 244) (h2 : ¬ 256 ∣ 56 + 72 * (c / 288)) :
    weight c = ThreeCompanionSevenRank.W c := by
  classical
  have cheap : ThreeCompanionSevenRank.Cheap7 c :=
    Or.inl ⟨h1, by rw [show (2:ℕ)^8 = 256 by norm_num]; exact h2⟩
  have six : ¬ ThreeHeightSixGateCertificates.Height6 c := fun ⟨r, _⟩ => by omega
  have four : c % 288 ≠ 91 := by omega
  have five : c % 576 ≠ 523 := by omega
  have f : ThreeLowPairRank.factor (2^34) c = 1 := by
    simp [ThreeLowPairRank.factor, cheap, six, four, five]
  have e6 : ThreeHeightSixRank.W c = ThreeCompanionSevenRank.W c := by
    unfold ThreeHeightSixRank.W
    exact if_pos ⟨cheap, six⟩
  show ThreeLowPairRank.factor (2^34) c * ThreeHeightSixRank.W c = _
  rw [f, e6, Nat.one_mul]

/-- A rank function that charges row-224 helpers of height below eight no more than the
companion-seven rank does. -/
def LowOK (W : ℕ → ℕ) : Prop :=
  ∀ c, c % 288 = 244 → ¬ 256 ∣ 56 + 72 * (c / 288) → W c ≤ ThreeCompanionSevenRank.W c

/-- A rank function that charges every row-314 number at least the companion-seven price. -/
def CallerOK (W : ℕ → ℕ) : Prop :=
  ∀ b, b % 288 = 82 → ThreeCompanionSevenRank.W b ≤ W b

theorem weight_low : LowOK weight := fun c h1 h2 => (weight_eq224 c h1 h2).le

theorem weight_caller : CallerOK weight := fun b _ => weight_ge b

/-- A row-224 helper of height below eight costs at most `7296 * c`. -/
theorem price224 {W : ℕ → ℕ} (hl : LowOK W) (c : ℕ) (h1 : c % 288 = 244)
    (h2 : ¬ 256 ∣ 56 + 72 * (c / 288)) : W c ≤ 7296 * c :=
  (hl c h1 h2).trans (ThreeRow314StoppedArms.price224 c h1 h2)

/-- Off `k ≡ 9 mod 12` the same helper costs at most `4617 * c`. -/
theorem price224w {W : ℕ → ℕ} (hl : LowOK W) (c : ℕ) (h1 : c % 288 = 244)
    (h2 : ¬ 256 ∣ 56 + 72 * (c / 288)) (h3 : (c / 288) % 12 ≠ 9) : W c ≤ 4617 * c :=
  (hl c h1 h2).trans (price224w7 c h1 h2 h3)

/-- A stopped-arm gate for any rank function: one cheaper helper family identifies its two
stopped arms. -/
theorem gate {W : ℕ → ℕ} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b c0 A e K t M1 o1 M2 o2 x1 x2 : ℕ}
    (hK : 2^A * 3^e = K)
    (r1 : shortcutStep^[A] c0 = M1 ∧ oddc A c0 = o1)
    (r2 : shortcutStep^[A] (9 * c0 - 1) = M2 ∧ oddc A (9 * c0 - 1) = o2)
    (hx1 : e + o1 = x1) (hx2 : e + 2 + o2 = x2)
    (hc0 : 0 < c0) (h9 : (c0 + K * t) % 9 = 1)
    (price : W (c0 + K * t) < W b)
    (below : TriplingAgreementBelowWith W P b) :
    P (M1 + 3^x1 * t) ↔ P (M2 + 3^x2 * t) := by
  have hq := below (c0 + K * t) (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9 price
  have lo : P (c0 + K * t) ↔ P (M1 + 3^x1 * t) := by
    have h := affine_run hp A c0 (3^e * t)
    rw [r1.1, r1.2] at h
    have e1 : c0 + 2^A * (3^e * t) = c0 + K * t := by rw [← hK]; ring
    have e2 : M1 + 3^o1 * (3^e * t) = M1 + 3^x1 * t := by rw [← hx1]; ring
    rw [e1, e2] at h
    exact h
  have hi : P (9 * (c0 + K * t) - 1) ↔ P (M2 + 3^x2 * t) := by
    have h := affine_run hp A (9 * c0 - 1) (3^(e + 2) * t)
    rw [r2.1, r2.2] at h
    have e1 : 9 * c0 - 1 + 2^A * (3^(e + 2) * t) = 9 * (c0 + K * t) - 1 := by
      have hm : 2^A * (3^(e + 2) * t) = 9 * (K * t) := by rw [← hK]; ring
      rw [hm]
      generalize K * t = X
      omega
    have e2 : M2 + 3^o2 * (3^(e + 2) * t) = M2 + 3^x2 * t := by rw [← hx2]; ring
    rw [e1, e2] at h
    exact h
  exact (lo.symm.trans hq).trans hi

theorem callerOne {W : ℕ → ℕ} (hc : CallerOK W) (t : ℕ) :
    16777216 * (1048576 * (57 * (243 * (82 + 576 * t)))) ≤ W (82 + 576 * t) :=
  (ThreeRow314StoppedArms.callerOne t).trans (hc _ (by omega))

theorem callerFour {W : ℕ → ℕ} (hc : CallerOK W) (t : ℕ) :
    16777216 * (1048576 * (57 * (243 * (370 + 4608 * t)))) ≤ W (370 + 4608 * t) :=
  (ThreeRow314StoppedArms.callerFour t).trans (hc _ (by omega))

theorem callerTwoSix {W : ℕ → ℕ} (hc : CallerOK W) (t : ℕ) :
    16777216 * (1048576 * (57 * (16384 * (946 + 4608 * t)))) ≤ W (946 + 4608 * t) :=
  (ThreeRow314StoppedArms.callerTwoSix t).trans (hc _ (by omega))

theorem callerTwoFive {W : ℕ → ℕ} (hc : CallerOK W) (t : ℕ) (hsp : (2098 + 2304 * t) % 9437184 ≠ 6010930) :
    16777216 * (1048576 * (57 * (16384 * (2098 + 2304 * t)))) ≤ W (2098 + 2304 * t) :=
  (ThreeRow314StoppedArms.callerTwoFive t hsp).trans (hc _ (by omega))

theorem callerThree {W : ℕ → ℕ} (hc : CallerOK W) (t : ℕ) :
    16777216 * (1048576 * (57 * (243 * (1522 + 2304 * t)))) ≤ W (1522 + 2304 * t) :=
  (ThreeRow314StoppedArms.callerThree t).trans (hc _ (by omega))

theorem callerSpecial {W : ℕ → ℕ} (hc : CallerOK W) (t : ℕ) :
    57 * (16384 * (6010930 + 9437184 * t)) ≤ W (6010930 + 9437184 * t) :=
  (ThreeRow314StoppedArms.callerSpecial t).trans (hc _ (by omega))

theorem callerFive {W : ℕ → ℕ} (hc : CallerOK W) (t : ℕ) :
    16777216 * (1048576 * (57 * (243 * (2674 + 9216 * t)))) ≤ W (2674 + 9216 * t) :=
  (ThreeRow314StoppedArms.callerFive t).trans (hc _ (by omega))

#print axioms weight_ge
#print axioms price224
#print axioms price224w
#print axioms gate
#print axioms weight_low
#print axioms weight_caller

end CollatzConjecture.ThreeRow314BaseArmsCore
