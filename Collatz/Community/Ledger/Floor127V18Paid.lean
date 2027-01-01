import Collatz.Community.Ledger.Row314Floor127FeeOne
import Collatz.Community.Ledger.X66PaidAtWeight

set_option exponentiation.threshold 4096
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-!
# Floor127 class 1, `v ≡ 18 mod 81`: a 3-adic Floor helper pays the caller at Middle rank

Part `lean-a3c8c41e9d10`, claim of n-24a8f78260.

Put `u w = 62082 + 3^13 (18 + 81 w)` (so `u w = 62082 + 1594323 v` with `v = 18 + 81 w`, the
class-1 cofactor of `Row314Floor127FeeOne`), `C w = Row314Floor127FeeOne.C (u w)` and the helper
`c w = (11·2^1158 (1+81 u w) − 8080223836508750) / 3^16`. Uniformly in `w : ℕ`:

* `3^16 ∣ 11·2^1158 (1+81 u w) − 8080223836508750`, `0 < c w < C w`, `c w % 9 = 1`;
* `c w % 2304 = 2098`, `¬ Raised (c w)`, `Live (c w)`, `c w % 288 = 82`;
* `Floor LowDonors (c w)` through the 127 ray, `c w = parent (127+288 t)`, with
  `Foot (parent (226+512 t))` at the companion gate `b243_104[12] = ⟨2588950162,1811939328⟩`;
* price one: `Row314MiddleRaise.price Allowed (c w) = 1`;
* contacts `T^42 (C w) = T^68 (c w)` and `T^66 (9 C w − 1) = T^92 (9 c w − 1)`;
* hence the third disjunct of `Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h` at every
  `h` with `parent h = C w`, for every `L` (`paid`).
-/

namespace CollatzConjecture.Floor127V18Paid

open Node1156X66Crossed (iter oddCount transport)
open Row314CommonRank (parent Guard)
open ThreeRow224Price (Live)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Donors)
open ThreeHeightSixGateCertificates (Gate)

/-- The class-1 cofactor with `v = 18 + 81 w`. -/
def u (w : ℕ) : ℕ := 62082 + 3 ^ 13 * (18 + 81 * w)

/-- The Floor127 class-1 caller. -/
def CAt (w : ℕ) : ℕ := Row314Floor127FeeOne.C (u w)

/-- The 3-adic numerator. -/
def num (w : ℕ) : ℕ := 11 * 2 ^ 1158 * (1 + 81 * u w) - 8080223836508750

/-- The helper, as in the part statement. -/
def cAt (w : ℕ) : ℕ := num w / 3 ^ 16

/-- Base helper value. -/
def c0 : ℕ := num 0 / 3 ^ 16

theorem u_class1 (w : ℕ) : u w = 62082 + 1594323 * (18 + 81 * w) := by
  unfold u; norm_num

/-! ## Affine forms -/

theorem num_base : num 0 = 3 ^ 16 * c0 := by decide +kernel

theorem num_affine (w : ℕ) : num w = 3 ^ 16 * (c0 + 2 ^ 1158 * (2673 * w)) := by
  have e : 11 * 2 ^ 1158 * (1 + 81 * u w) =
      11 * 2 ^ 1158 * (1 + 81 * u 0) + 3 ^ 16 * (2 ^ 1158 * (2673 * w)) := by
    unfold u; ring
  have p : 8080223836508750 ≤ 11 * 2 ^ 1158 * (1 + 81 * u 0) := by decide +kernel
  unfold num
  rw [e, Nat.sub_add_comm p,
    show 11 * 2 ^ 1158 * (1 + 81 * u 0) - 8080223836508750 = num 0 from rfl, num_base, mul_add]

/-- (1) The numerator is divisible by `3^16`. -/
theorem dvd (w : ℕ) : 3 ^ 16 ∣ 11 * 2 ^ 1158 * (1 + 81 * u w) - 8080223836508750 :=
  ⟨_, num_affine w⟩

theorem c_affine (w : ℕ) : cAt w = c0 + 2 ^ 1158 * (2673 * w) := by
  unfold cAt; rw [num_affine]; exact Nat.mul_div_cancel_left _ (by norm_num)

/-- `3^16 · c = numerator`. -/
theorem c_spec (w : ℕ) : 3 ^ 16 * cAt w = 11 * 2 ^ 1158 * (1 + 81 * u w) - 8080223836508750 := by
  rw [c_affine]; exact (num_affine w).symm

theorem C_affine (w : ℕ) : CAt w = CAt 0 + 2 ^ 1132 * (11 * 3 ^ 22 * w) := by
  have e : 33 * 2 ^ 22 * Row314Floor127FeeOne.X (u w) =
      33 * 2 ^ 22 * Row314Floor127FeeOne.X (u 0) + 2 ^ 1132 * (11 * 3 ^ 22 * w) := by
    unfold Row314Floor127FeeOne.X u; ring
  have p : 361024718 ≤ 33 * 2 ^ 22 * Row314Floor127FeeOne.X (u 0) := by decide +kernel
  unfold CAt Row314Floor127FeeOne.C
  rw [e]
  generalize 33 * 2 ^ 22 * Row314Floor127FeeOne.X (u 0) = A at *
  generalize 2 ^ 1132 * (11 * 3 ^ 22 * w) = B
  omega

theorem C_upper_affine (w : ℕ) :
    9 * CAt w - 1 = (9 * CAt 0 - 1) + 2 ^ 1132 * (11 * 3 ^ 24 * w) := by
  have h := C_affine w
  have key : 9 * CAt w = 9 * CAt 0 + 2 ^ 1132 * (11 * 3 ^ 24 * w) := by rw [h]; ring
  have p0 : 0 < CAt 0 := by decide +kernel
  omega

theorem c_upper_affine (w : ℕ) :
    9 * cAt w - 1 = (9 * c0 - 1) + 2 ^ 1158 * (24057 * w) := by
  have h := c_affine w
  have key : 9 * cAt w = 9 * c0 + 2 ^ 1158 * (24057 * w) := by rw [h]; ring
  have p0 : 0 < c0 := by decide +kernel
  omega

/-! ## Residues -/

theorem c0_res : c0 % 9437184 = 2958130 := by decide +kernel
theorem C0_res : CAt 0 % 9437184 = 3879730 := by decide +kernel

theorem c_res (w : ℕ) : cAt w % 9437184 = 2958130 := by
  rw [c_affine]
  have e : 2 ^ 1158 * (2673 * w) = 9437184 * (2 ^ 1138 * 297 * w) := by ring
  rw [e, Nat.add_mul_mod_self_left, c0_res]

theorem C_res (w : ℕ) : CAt w % 9437184 = 3879730 := by
  rw [C_affine]
  have e : 2 ^ 1132 * (11 * 3 ^ 22 * w) = 9437184 * (2 ^ 1112 * 11 * 3 ^ 20 * w) := by ring
  rw [e, Nat.add_mul_mod_self_left, C0_res]

theorem c_pos (w : ℕ) : 0 < cAt w := by have := c_res w; omega
theorem c_mod_nine (w : ℕ) : cAt w % 9 = 1 := by have := c_res w; omega
theorem c_row (w : ℕ) : cAt w % 288 = 82 := by have := c_res w; omega
theorem c_five (w : ℕ) : cAt w % 2304 = 2098 := by have := c_res w; omega
theorem C_row (w : ℕ) : CAt w % 288 = 82 := by have := C_res w; omega

theorem c_not_raised (w : ℕ) : ¬ Row314OwnThreeFourFive.Raised (cAt w) := by
  have := c_res w
  unfold Row314OwnThreeFourFive.Raised
  omega

/-- `Guard` from the residue mod `9437184 = 2^20·9`. -/
theorem guard_of_res {h r : ℕ} (hr : (82 + 288 * h) % 9437184 = r)
    (a : (46 + 162 * ((r - 82) / 288)) % 64 ≠ 0) (b : (56 + 216 * ((r - 82) / 288)) % 128 ≠ 0)
    (r82 : r % 288 = 82) (c : (3 * r) % 256 ≠ 278 % 256) : Guard h := by
  rintro (⟨z, hz⟩ | ⟨z, hz⟩ | ⟨g, w, hw, _⟩)
  · change 46 + 162 * h = 64 * z at hz; omega
  · change 56 + 216 * h = 128 * z at hz; omega
  · have hdvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := hdvd
    rw [hz] at hw
    change 3 * (82 + 288 * h) = 278 + 4194304 * z at hw
    omega

theorem live_of_res {b r : ℕ} (hr : b % 9437184 = r)
    (a : (46 + 162 * ((r - 82) / 288)) % 64 ≠ 0) (bb : (56 + 216 * ((r - 82) / 288)) % 128 ≠ 0)
    (r82 : r % 288 = 82) (c : (3 * r) % 256 ≠ 278 % 256) : Live b := by
  obtain ⟨h, rfl⟩ : ∃ h, b = 82 + 288 * h := ⟨b / 288, by omega⟩
  exact ⟨Or.inr (Or.inr ⟨h, rfl, guard_of_res hr a bb r82 c⟩), Or.inr (by omega)⟩

theorem c_live (w : ℕ) : Live (cAt w) :=
  live_of_res (c_res w) (by decide) (by decide) (by decide) (by decide)

theorem C_live (w : ℕ) : Live (CAt w) :=
  live_of_res (C_res w) (by decide) (by decide) (by decide) (by decide)

/-! ## The 127-ray Floor of the helper -/

/-- Base 127-ray time. -/
def tc0 : ℕ := (c0 - 82 - 288 * 127) / (288 * 288)

def tc (w : ℕ) : ℕ := tc0 + 2 ^ 1148 * (33 * w)

theorem tc0_spec : c0 = 82 + 288 * (127 + 288 * tc0) := by decide +kernel

theorem c_form (w : ℕ) : cAt w = 82 + 288 * (127 + 288 * tc w) := by
  rw [c_affine, tc0_spec]; unfold tc; ring

private def gate : Gate := ⟨⟨2588950162, 1811939328⟩, 26, false⟩

private theorem gate_mem : gate ∈ Row314FootRank.b243_104 :=
  List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩

theorem foot_base : (82 + 288 * (226 + 512 * tc0)) % 1811939328 = 777010834 := by decide +kernel

/-- The paired 226 source is a Foot through `b243_104[12]`. -/
theorem c_foot (w : ℕ) : Row314FootRank.Foot (82 + 288 * (226 + 512 * tc w)) := by
  refine ⟨_, .of243_104, gate, gate_mem, ?_⟩
  change (82 + 288 * (226 + 512 * tc w)) % 1811939328 = 2588950162 % 1811939328
  have e : 82 + 288 * (226 + 512 * tc w) =
      (82 + 288 * (226 + 512 * tc0)) + 1811939328 * (2 ^ 1136 * 11 * w) := by
    unfold tc; ring
  rw [e, Nat.add_mul_mod_self_left, foot_base]

theorem c_floor (A : ℕ → Prop) (w : ℕ) : Row314StratifiedPrice.Floor A (cAt w) :=
  Or.inr (Or.inl ⟨tc w, c_form w, c_foot w⟩)

/-! ## Price one and the comparison -/

theorem c_price (w : ℕ) : Row314MiddleRaise.price Row314MiddleFootprints.Allowed (cAt w) = 1 := by
  have five := c_five w
  have nr := c_not_raised w
  have floor := c_floor LowDonors w
  have keep : Row314StratifiedPrice.Keep LowDonors Donors (cAt w) :=
    (Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl floor)
  rw [Row314MiddleRaise.at_floor floor, Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six _ (by omega), Row314FlexiblePrice.at_not_one _ (by omega)]
  exact Row314StratifiedPrice.at_floor _ five nr keep floor

theorem c0_lt : c0 < CAt 0 := by decide +kernel

theorem c_lt (w : ℕ) : cAt w < CAt w := by
  rw [c_affine, C_affine]
  have s : 2 ^ 1158 * (2673 * w) ≤ 2 ^ 1132 * (11 * 3 ^ 22 * w) := by
    have k : 2 ^ 1158 * 2673 ≤ 2 ^ 1132 * (11 * 3 ^ 22) := by norm_num
    calc 2 ^ 1158 * (2673 * w) = (2 ^ 1158 * 2673) * w := by ring
      _ ≤ (2 ^ 1132 * (11 * 3 ^ 22)) * w := Nat.mul_le_mul_right w k
      _ = 2 ^ 1132 * (11 * 3 ^ 22 * w) := by ring
  exact Nat.add_lt_add_of_lt_of_le c0_lt s

theorem weight_c (L w : ℕ) : Row314MiddleFootprints.weight L (cAt w) = cAt w := by
  change ThreeRow314Price.weight L _ _ (cAt w) = cAt w
  rw [ThreeRow314Price.at_open314 (c_live w) (c_row w), c_price, one_mul]

theorem weight_C (L w : ℕ) : CAt w ≤ Row314MiddleFootprints.weight L (CAt w) := by
  change CAt w ≤ ThreeRow314Price.weight L _ _ (CAt w)
  rw [ThreeRow314Price.at_open314 (C_live w) (C_row w)]
  exact Nat.le_mul_of_pos_left _ (Row314MiddleRaise.positive _ _)

theorem cheaper (L w : ℕ) :
    Row314MiddleFootprints.weight L (cAt w) < Row314MiddleFootprints.weight L (CAt w) := by
  rw [weight_c]; exact (c_lt w).trans_le (weight_C L w)

/-! ## The contacts -/

theorem base_C : iter 42 (CAt 0) = iter 68 c0 ∧ oddCount 42 (CAt 0) = 12 ∧ oddCount 68 c0 = 29 := by
  decide +kernel

theorem base_C_upper : iter 66 (9 * CAt 0 - 1) = iter 92 (9 * c0 - 1) ∧
    oddCount 66 (9 * CAt 0 - 1) = 29 ∧ oddCount 92 (9 * c0 - 1) = 46 := by
  decide +kernel

theorem arm (w : ℕ) : iter 42 (CAt w) = iter 68 (cAt w) := by
  rw [C_affine, c_affine, transport 42 1132 _ _ (by norm_num),
    transport 68 1158 _ _ (by norm_num), base_C.1, base_C.2.1, base_C.2.2]
  congr 1
  ring

theorem arm_upper (w : ℕ) : iter 66 (9 * CAt w - 1) = iter 92 (9 * cAt w - 1) := by
  rw [C_upper_affine, c_upper_affine, transport 66 1132 _ _ (by norm_num),
    transport 92 1158 _ _ (by norm_num), base_C_upper.1, base_C_upper.2.1, base_C_upper.2.2]
  congr 1
  ring

theorem contacts (w : ℕ) :
    shortcutStep^[42] (CAt w) = shortcutStep^[68] (cAt w) ∧
      shortcutStep^[66] (9 * CAt w - 1) = shortcutStep^[92] (9 * cAt w - 1) := by
  rw [← X66PaidAtWeight.iter_eq, ← X66PaidAtWeight.iter_eq, ← X66PaidAtWeight.iter_eq,
    ← X66PaidAtWeight.iter_eq]
  exact ⟨arm w, arm_upper w⟩

/-! ## The payment -/

/-- Every caller `parent h = C w` of the class `v ≡ 18 mod 81` is Paid at the Middle rank. -/
theorem paid (L w h : ℕ) (atC : parent h = CAt w) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h := by
  refine Or.inr (Or.inr (Or.inl ⟨cAt w, c_pos w, c_mod_nine w, ?_, ?_, ?_⟩))
  · rw [atC]; exact cheaper L w
  · rw [atC]; exact ⟨42, 68, (contacts w).1⟩
  · rw [atC]; exact ⟨66, 92, (contacts w).2⟩

/-- The same in the cofactor: every `u ≡ 62082 + 18·3^13 (mod 3^17)` caller. -/
theorem paid_of_mod (L h u' : ℕ) (cls : u' % 129140163 = 28759896)
    (atC : parent h = Row314Floor127FeeOne.C u') :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h := by
  have e : u' = u (u' / 129140163) := by rw [u_class1]; omega
  rw [e] at atC
  exact paid L _ h atC

#print axioms paid
#print axioms paid_of_mod
end CollatzConjecture.Floor127V18Paid
