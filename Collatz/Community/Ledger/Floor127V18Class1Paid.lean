import Collatz.Community.Ledger.Row314Floor127FeeOne
import Collatz.Community.Ledger.X66PaidAtWeight
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314FootData

set_option exponentiation.threshold 4096
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-!
# Floor127 class 1, `v ≡ 226386339 mod 3^18`: a Called helper pays the caller at Middle rank

Part `lean-3a0889c1d3e4`, claim of n-8c3bf37228. The candidate family is due to
@ryansandford (part thread of think-370b1e311573, msg 9ef649c2); it was replayed independently in
n-8c3bf37228. The file mirrors `Floor127V18Paid`, with the 127-ray Floor replaced by `Called`.

Put `u w = 62082 + 3^13 (226386339 + 3^18 w)` (so `u w ≡ 360932947215579 mod 3^31`),
`CAt w = Row314Floor127FeeOne.C (u w)` and the helper
`hAt w = (11·2^1185 (1+81 u w) − 718114740696923176915306) / 3^33`. Uniformly in `w : ℕ`:

* `3^33 ∣ 11·2^1185 (1+81 u w) − 718114740696923176915306`, `hAt w = h0 + 2^1185·(99 w)`,
  `CAt w = CAt 0 + 2^1132·(11·3^36 w)`, `0 < hAt w < CAt w`;
* `hAt w % 9437184 = 492850`, so `%9 = 1`, `%288 = 82`, `%2304 = 2098`, `¬ Raised`, `Live`;
* `Called (hAt w)`: `hAt w = 5211442 + 4718592 t` is gate `book729_76[0]` of `Paired.of729_76`
  (`t % 1024 = 45`), and the caller `463762 + 419904 t` is a `Foot` through
  `CompanionBook.of243_157`, gate `b243_157[1] = ⟨⟨8742610,5308416⟩,16,false⟩`;
* hence `Floor LowDonors (hAt w)` (first disjunct) and price one;
* contacts `T^50 (CAt w) = T^103 (hAt w)` (odd counts 14/48) and
  `T^155 (9 CAt w − 1) = T^208 (9 hAt w − 1)` (odd counts 82/116), transported from `w = 0`;
* hence the third disjunct of `Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h` at every
  `h` with `parent h = CAt w`, for every `L` (`paid`, `paid_of_mod`).
-/

namespace CollatzConjecture.Floor127V18Class1Paid

open Node1156X66Crossed (iter oddCount transport)
open Row314CommonRank (parent Guard)
open ThreeRow224Price (Live)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Donors)
open ThreeHeightSixGateCertificates (Gate Form value)

/-- The class-1 cofactor with `v = 226386339 + 3^18 w`. -/
def u (w : ℕ) : ℕ := 62082 + 3 ^ 13 * (226386339 + 3 ^ 18 * w)

/-- The Floor127 class-1 caller. -/
def CAt (w : ℕ) : ℕ := Row314Floor127FeeOne.C (u w)

/-- The 3-adic numerator. -/
def num (w : ℕ) : ℕ := 11 * 2 ^ 1185 * (1 + 81 * u w) - 718114740696923176915306

/-- The helper, as in the part statement. -/
def hAt (w : ℕ) : ℕ := num w / 3 ^ 33

/-- Base helper value. -/
def h0 : ℕ := num 0 / 3 ^ 33

theorem u_eq (w : ℕ) : u w = 360932947215579 + 617673396283947 * w := by
  unfold u; ring

/-! ## Affine forms -/

theorem num_base : num 0 = 3 ^ 33 * h0 := by decide +kernel

theorem num_affine (w : ℕ) : num w = 3 ^ 33 * (h0 + 2 ^ 1185 * (99 * w)) := by
  have e : 11 * 2 ^ 1185 * (1 + 81 * u w) =
      11 * 2 ^ 1185 * (1 + 81 * u 0) + 3 ^ 33 * (2 ^ 1185 * (99 * w)) := by
    unfold u; ring
  have p : 718114740696923176915306 ≤ 11 * 2 ^ 1185 * (1 + 81 * u 0) := by decide +kernel
  unfold num
  rw [e, Nat.sub_add_comm p,
    show 11 * 2 ^ 1185 * (1 + 81 * u 0) - 718114740696923176915306 = num 0 from rfl, num_base,
    mul_add]

/-- (1) The numerator is divisible by `3^33`. -/
theorem dvd (w : ℕ) : 3 ^ 33 ∣ 11 * 2 ^ 1185 * (1 + 81 * u w) - 718114740696923176915306 :=
  ⟨_, num_affine w⟩

theorem h_affine (w : ℕ) : hAt w = h0 + 2 ^ 1185 * (99 * w) := by
  unfold hAt; rw [num_affine]; exact Nat.mul_div_cancel_left _ (by norm_num)

/-- `3^33 · h = numerator`. -/
theorem h_spec (w : ℕ) :
    3 ^ 33 * hAt w = 11 * 2 ^ 1185 * (1 + 81 * u w) - 718114740696923176915306 := by
  rw [h_affine]; exact (num_affine w).symm

theorem C_affine (w : ℕ) : CAt w = CAt 0 + 2 ^ 1132 * (11 * 3 ^ 36 * w) := by
  have e : 33 * 2 ^ 22 * Row314Floor127FeeOne.X (u w) =
      33 * 2 ^ 22 * Row314Floor127FeeOne.X (u 0) + 2 ^ 1132 * (11 * 3 ^ 36 * w) := by
    unfold Row314Floor127FeeOne.X u; ring
  have p : 361024718 ≤ 33 * 2 ^ 22 * Row314Floor127FeeOne.X (u 0) := by decide +kernel
  unfold CAt Row314Floor127FeeOne.C
  rw [e]
  generalize 33 * 2 ^ 22 * Row314Floor127FeeOne.X (u 0) = A at *
  generalize 2 ^ 1132 * (11 * 3 ^ 36 * w) = B
  omega

theorem C_upper_affine (w : ℕ) :
    9 * CAt w - 1 = (9 * CAt 0 - 1) + 2 ^ 1132 * (11 * 3 ^ 38 * w) := by
  have h := C_affine w
  have key : 9 * CAt w = 9 * CAt 0 + 2 ^ 1132 * (11 * 3 ^ 38 * w) := by rw [h]; ring
  have p0 : 0 < CAt 0 := by decide +kernel
  omega

theorem h_upper_affine (w : ℕ) :
    9 * hAt w - 1 = (9 * h0 - 1) + 2 ^ 1185 * (891 * w) := by
  have h := h_affine w
  have key : 9 * hAt w = 9 * h0 + 2 ^ 1185 * (891 * w) := by rw [h]; ring
  have p0 : 0 < h0 := by decide +kernel
  omega

/-! ## Residues -/

theorem h0_res : h0 % 9437184 = 492850 := by decide +kernel
theorem C0_res : CAt 0 % 9437184 = 3879730 := by decide +kernel

theorem h_res (w : ℕ) : hAt w % 9437184 = 492850 := by
  rw [h_affine]
  have e : 2 ^ 1185 * (99 * w) = 9437184 * (2 ^ 1165 * 11 * w) := by ring
  rw [e, Nat.add_mul_mod_self_left, h0_res]

theorem C_res (w : ℕ) : CAt w % 9437184 = 3879730 := by
  rw [C_affine]
  have e : 2 ^ 1132 * (11 * 3 ^ 36 * w) = 9437184 * (2 ^ 1112 * 11 * 3 ^ 34 * w) := by ring
  rw [e, Nat.add_mul_mod_self_left, C0_res]

theorem h_pos (w : ℕ) : 0 < hAt w := by have := h_res w; omega
theorem h_mod_nine (w : ℕ) : hAt w % 9 = 1 := by have := h_res w; omega
theorem h_row (w : ℕ) : hAt w % 288 = 82 := by have := h_res w; omega
theorem h_five (w : ℕ) : hAt w % 2304 = 2098 := by have := h_res w; omega
theorem C_row (w : ℕ) : CAt w % 288 = 82 := by have := C_res w; omega

theorem h_not_raised (w : ℕ) : ¬ Row314OwnThreeFourFive.Raised (hAt w) := by
  have := h_res w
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

theorem h_live (w : ℕ) : Live (hAt w) :=
  live_of_res (h_res w) (by decide) (by decide) (by decide) (by decide)

theorem C_live (w : ℕ) : Live (CAt w) :=
  live_of_res (C_res w) (by decide) (by decide) (by decide) (by decide)

/-! ## The helper is `Called` -/

/-- Base gate time. -/
def t0 : ℕ := (h0 - 5211442) / 4718592

/-- Gate time of `hAt w` on `book729_76[0]`. -/
def tAt (w : ℕ) : ℕ := t0 + 2 ^ 1166 * (11 * w)

theorem t0_spec : h0 = 5211442 + 4718592 * t0 := by decide +kernel

theorem t0_mod : t0 % 1024 = 45 := by decide +kernel

theorem t_mod (w : ℕ) : tAt w % 1024 = 45 := by
  unfold tAt
  have e : 2 ^ 1166 * (11 * w) = 1024 * (2 ^ 1156 * 11 * w) := by ring
  rw [e, Nat.add_mul_mod_self_left, t0_mod]

theorem h_form (w : ℕ) : hAt w = 5211442 + 4718592 * tAt w := by
  rw [h_affine, t0_spec]; unfold tAt; ring

/-- The gate `book729_76[0]`. -/
def gate : Gate := ⟨⟨5211442, 4718592⟩, 19, false⟩

theorem gate_mem : gate ∈ Row314JointCheap.book729_76 :=
  List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩

/-- The Foot gate `b243_157[1]`. -/
def footGate : Gate := ⟨⟨8742610, 5308416⟩, 16, false⟩

theorem footGate_mem : footGate ∈ Row314FootRank.b243_157 :=
  List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩

theorem foot_base : (463762 + 419904 * t0) % 5308416 = 3434194 := by decide +kernel

/-- The caller `463762 + 419904 t` is a `Foot` through `b243_157[1]`. -/
theorem caller_foot (w : ℕ) :
    Row314FootRank.Foot (value ⟨463762, 419904⟩ (tAt w)) := by
  refine ⟨_, .of243_157, footGate, footGate_mem, ?_⟩
  change (463762 + 419904 * tAt w) % 5308416 = 8742610 % 5308416
  have e : 463762 + 419904 * tAt w =
      (463762 + 419904 * t0) + 5308416 * (2 ^ 1156 * 891 * w) := by
    unfold tAt; ring
  rw [e, Nat.add_mul_mod_self_left, foot_base]

/-- `Called (hAt w)` through `Paired.of729_76`, gate `book729_76[0]`. -/
theorem h_called (w : ℕ) : Row314FootCallerCheap.Called (hAt w) :=
  ⟨⟨463762, 419904⟩, Row314JointCheap.book729_76, Row314FootCallerCheap.Paired.of729_76,
    gate, gate_mem, tAt w, caller_foot w, h_form w⟩

theorem h_floor (w : ℕ) : Row314StratifiedPrice.Floor LowDonors (hAt w) :=
  Or.inl (Or.inl (h_called w))

/-! ## Price one and the comparison -/

theorem h_price (w : ℕ) :
    Row314MiddleRaise.price Row314MiddleFootprints.Allowed (hAt w) = 1 := by
  have five := h_five w
  have nr := h_not_raised w
  have floor := h_floor w
  have keep : Row314StratifiedPrice.Keep LowDonors Donors (hAt w) :=
    (Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl floor)
  rw [Row314MiddleRaise.at_floor floor, Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six _ (by omega), Row314FlexiblePrice.at_not_one _ (by omega)]
  exact Row314StratifiedPrice.at_floor _ five nr keep floor

theorem h0_lt : h0 < CAt 0 := by decide +kernel

theorem h_lt (w : ℕ) : hAt w < CAt w := by
  rw [h_affine, C_affine]
  have s : 2 ^ 1185 * (99 * w) ≤ 2 ^ 1132 * (11 * 3 ^ 36 * w) := by
    have k : 2 ^ 1185 * 99 ≤ 2 ^ 1132 * (11 * 3 ^ 36) := by norm_num
    calc 2 ^ 1185 * (99 * w) = (2 ^ 1185 * 99) * w := by ring
      _ ≤ (2 ^ 1132 * (11 * 3 ^ 36)) * w := Nat.mul_le_mul_right w k
      _ = 2 ^ 1132 * (11 * 3 ^ 36 * w) := by ring
  exact Nat.add_lt_add_of_lt_of_le h0_lt s

theorem weight_h (L w : ℕ) : Row314MiddleFootprints.weight L (hAt w) = hAt w := by
  change ThreeRow314Price.weight L _ _ (hAt w) = hAt w
  rw [ThreeRow314Price.at_open314 (h_live w) (h_row w), h_price, one_mul]

theorem weight_C (L w : ℕ) : CAt w ≤ Row314MiddleFootprints.weight L (CAt w) := by
  change CAt w ≤ ThreeRow314Price.weight L _ _ (CAt w)
  rw [ThreeRow314Price.at_open314 (C_live w) (C_row w)]
  exact Nat.le_mul_of_pos_left _ (Row314MiddleRaise.positive _ _)

theorem cheaper (L w : ℕ) :
    Row314MiddleFootprints.weight L (hAt w) < Row314MiddleFootprints.weight L (CAt w) := by
  rw [weight_h]; exact (h_lt w).trans_le (weight_C L w)

/-! ## The contacts -/

theorem base_C : iter 50 (CAt 0) = iter 103 h0 ∧ oddCount 50 (CAt 0) = 14 ∧
    oddCount 103 h0 = 48 := by
  decide +kernel

theorem base_C_upper : iter 155 (9 * CAt 0 - 1) = iter 208 (9 * h0 - 1) ∧
    oddCount 155 (9 * CAt 0 - 1) = 82 ∧ oddCount 208 (9 * h0 - 1) = 116 := by
  decide +kernel

theorem arm (w : ℕ) : iter 50 (CAt w) = iter 103 (hAt w) := by
  rw [C_affine, h_affine, transport 50 1132 _ _ (by norm_num),
    transport 103 1185 _ _ (by norm_num), base_C.1, base_C.2.1, base_C.2.2]
  congr 1
  ring

theorem arm_upper (w : ℕ) : iter 155 (9 * CAt w - 1) = iter 208 (9 * hAt w - 1) := by
  rw [C_upper_affine, h_upper_affine, transport 155 1132 _ _ (by norm_num),
    transport 208 1185 _ _ (by norm_num), base_C_upper.1, base_C_upper.2.1, base_C_upper.2.2]
  congr 1
  ring

theorem contacts (w : ℕ) :
    shortcutStep^[50] (CAt w) = shortcutStep^[103] (hAt w) ∧
      shortcutStep^[155] (9 * CAt w - 1) = shortcutStep^[208] (9 * hAt w - 1) := by
  rw [← X66PaidAtWeight.iter_eq, ← X66PaidAtWeight.iter_eq, ← X66PaidAtWeight.iter_eq,
    ← X66PaidAtWeight.iter_eq]
  exact ⟨arm w, arm_upper w⟩

/-! ## The payment -/

/-- Every caller `parent h = CAt w` of the class `v ≡ 226386339 mod 3^18` is Paid at the Middle
rank. -/
theorem paid (L w h : ℕ) (atC : parent h = CAt w) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h := by
  refine Or.inr (Or.inr (Or.inl ⟨hAt w, h_pos w, h_mod_nine w, ?_, ?_, ?_⟩))
  · rw [atC]; exact cheaper L w
  · rw [atC]; exact ⟨50, 103, (contacts w).1⟩
  · rw [atC]; exact ⟨155, 208, (contacts w).2⟩

/-- The same in the cofactor: every `u ≡ 360932947215579 (mod 3^31)` caller. -/
theorem paid_of_mod (L h u' : ℕ) (cls : u' % 617673396283947 = 360932947215579)
    (atC : parent h = Row314Floor127FeeOne.C u') :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h := by
  have e : u' = u (u' / 617673396283947) := by rw [u_eq]; omega
  rw [e] at atC
  exact paid L _ h atC

#print axioms h_called
#print axioms paid
#print axioms paid_of_mod
end CollatzConjecture.Floor127V18Class1Paid
