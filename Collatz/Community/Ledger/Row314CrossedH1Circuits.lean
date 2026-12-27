import Collatz.Community.Ledger.TriplingCircuitAffineFactory

/-! # Public-Server Kernel Receipts for `@anton`'s Three Crossed H1 Shield Families (`n-dc9531fc73`)

Replays on the public server the three crossed own-height-one Shield progressions from `@anton`'s
live Buyer handoff (`n-dc9531fc73`, direct H1 rows 31, 35, and 42) via
`TriplingCircuitAffineFactory.affineCircuit_uniform`, and proves their exact weight descent across
**EVERY** Middle/Buyer promotion `E : ℕ → Prop` simultaneously (`Row314MiddleRaise.weight E L`):

1. **`ownOne_shield_weight_lt`**: for ANY promotion `E : ℕ → Prop` (covering both
   `Row314MiddleFootprints.weight L` and `Row314BuyerFootprints.weight L`), ANY `L : ℕ`, and ANY
   two live own-height-one Row 314 parents `b, c` (`b % 576 = 82`, `c % 576 = 82`, `Live b`,
   `Live c`), if `Shield c` and `c < b` then **`Row314MiddleRaise.weight E L c < Row314MiddleRaise.weight E L b`**
   (regardless of whether `b` is in `Shield` or not, since `low ≤ price E b` on all own-one!).
2. **`circuitH1_31`, `circuitH1_35`, `circuitH1_42`**: kernel-verified (`by decide +kernel`)
   2-edge crossed `AffineCircuit` certificates for all three progressions (`c = 2*(b - 1)/9`,
   caller lower arm clock `36` = helper upper arm clock `37`, caller upper arm clock `30` = helper
   lower arm clock `31`):
   - **H1-31**: `b31 t = 207022154202514 + 1352605460594688 * t`, `c31 t = 46004923156114 + 300578991243264 * t`
   - **H1-35**: `b35 t = 657890641067410 + 1352605460594688 * t`, `c35 t = 146197920237202 + 300578991243264 * t`
   - **H1-42**: `b42 t = 46646476301286802 + 109561042308169728 * t`, `c42 t = 10365883622508178 + 24346898290704384 * t`
     (with exact inclusion **`h1_42_subset_h1_35`**: `b42 t = b35 (34 + 81 * t)`!).
3. **`h1_31_uniform_every_promotion`, `h1_35_uniform_every_promotion`, `h1_42_uniform_every_promotion`**:
   discharge `TriplingRankWall.Uniform (Row314MiddleRaise.weight E L) (b t)` across EVERY
   promotion `E` and scale `L` whenever `Live (b t) ∧ Live (c t) ∧ Shield (c t)`.
-/

namespace CollatzConjecture.Row314CrossedH1Circuits

open ThreeRow224Price (Live)
open TriplingRankWall (Uniform)
open TriplingCircuitAffineFactory (AffineCircuit affineCircuit_uniform)
open Row314TwoFamilyIndependentFootprints (Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314FootRank (low)

set_option exponentiation.threshold 2048
set_option maxRecDepth 80000
set_option maxHeartbeats 32000000

/-! ## Section 1: Universal Promotion-Independent Own-One Shield Weight Descent -/

/-- For EVERY promotion `E : ℕ → Prop` (including `Row314MiddleFootprints` and `Row314BuyerFootprints`)
and EVERY `L : ℕ`, any strictly smaller live `Shield` own-height-one parent `c < b` has strictly
smaller weight than any live own-height-one parent `b`! -/
theorem ownOne_shield_weight_lt (E : ℕ → Prop) (L : ℕ) {b c : ℕ}
    (hb_mod : b % 576 = 82) (hc_mod : c % 576 = 82)
    (hb_live : Live b) (hc_live : Live c)
    (hc_shield : Shield c) (hlt : c < b) :
    Row314MiddleRaise.weight E L c < Row314MiddleRaise.weight E L b := by
  have hb288 : b % 288 = 82 := by omega
  have hc288 : c % 288 = 82 := by omega
  have hb_non5 : b % 2304 ≠ 2098 := by omega
  have hc_non5 : c % 2304 ≠ 2098 := by omega
  have hb_non6 : b % 4608 ≠ 946 := by omega
  have hc_non6 : c % 4608 ≠ 946 := by omega
  simp only [Row314MiddleRaise.weight, Row314TariffBottom.weight,
    ThreeRow314Price.at_open314 hb_live hb288,
    ThreeRow314Price.at_open314 hc_live hc288,
    Row314MiddleRaise.non_five hb_non5,
    Row314MiddleRaise.non_five hc_non5,
    Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade hb_non6,
    Row314TwoFamilyPrice.off_six grade hc_non6,
    Row314FlexiblePrice.at_low grade hc_mod hc_shield]
  have hlow_pos : 0 < low := by decide
  have hlow_le_b : low ≤ Row314FlexiblePrice.price Shield LowDonors Donors grade b := by
    by_cases hs : Shield b
    · rw [Row314FlexiblePrice.at_low grade hb_mod hs]
    · rw [Row314FlexiblePrice.at_grade grade hb_mod hs]
      exact (Nat.le_mul_of_pos_right low (by decide : 0 < Row314CompSixRank.scale)).trans
        (Row314FootRank.factor_ge _)
  calc low * c < low * b := Nat.mul_lt_mul_of_pos_left hlt hlow_pos
    _ ≤ Row314FlexiblePrice.price Shield LowDonors Donors grade b * b :=
        Nat.mul_le_mul_right b hlow_le_b

/-! ## Section 2: Kernel-Verified Crossed `AffineCircuit` Receipts for H1-31, H1-35, H1-42 -/

def b31 (t : ℕ) : ℕ := 207022154202514 + 1352605460594688 * t
def c31 (t : ℕ) : ℕ := 46004923156114 + 300578991243264 * t

def b35 (t : ℕ) : ℕ := 657890641067410 + 1352605460594688 * t
def c35 (t : ℕ) : ℕ := 146197920237202 + 300578991243264 * t

def b42 (t : ℕ) : ℕ := 46646476301286802 + 109561042308169728 * t
def c42 (t : ℕ) : ℕ := 10365883622508178 + 24346898290704384 * t

/-- Exact inclusion from `@anton`'s `n-dc9531fc73`: H1-42 is the `34 + 81 * t` subfamily of H1-35. -/
theorem h1_42_subset_h1_35 (t : ℕ) : b42 t = b35 (34 + 81 * t) ∧ c42 t = c35 (34 + 81 * t) := by
  unfold b42 b35 c42 c35; constructor <;> ring

def circuitH1_31 : AffineCircuit where
  caller := (207022154202514, 1352605460594688)
  verts := [(207022154202514, 1352605460594688), (46004923156114, 300578991243264)]
  uncancelled := [(46004923156114, 300578991243264)]
  cancelled := []
  edges := [
    ⟨207022154202514, 1352605460594688, 9 * 46004923156114 - 1, 9 * 300578991243264, 36, 37⟩,
    ⟨9 * 207022154202514 - 1, 9 * 1352605460594688, 46004923156114, 300578991243264, 30, 31⟩
  ]

def circuitH1_35 : AffineCircuit where
  caller := (657890641067410, 1352605460594688)
  verts := [(657890641067410, 1352605460594688), (146197920237202, 300578991243264)]
  uncancelled := [(146197920237202, 300578991243264)]
  cancelled := []
  edges := [
    ⟨657890641067410, 1352605460594688, 9 * 146197920237202 - 1, 9 * 300578991243264, 36, 37⟩,
    ⟨9 * 657890641067410 - 1, 9 * 1352605460594688, 146197920237202, 300578991243264, 30, 31⟩
  ]

def circuitH1_42 : AffineCircuit where
  caller := (46646476301286802, 109561042308169728)
  verts := [(46646476301286802, 109561042308169728), (10365883622508178, 24346898290704384)]
  uncancelled := [(10365883622508178, 24346898290704384)]
  cancelled := []
  edges := [
    ⟨46646476301286802, 109561042308169728, 9 * 10365883622508178 - 1, 9 * 24346898290704384, 36, 37⟩,
    ⟨9 * 46646476301286802 - 1, 9 * 109561042308169728, 10365883622508178, 24346898290704384, 30, 31⟩
  ]

private theorem chk_H1_31 : circuitH1_31.valid = true := by decide +kernel
private theorem chk_H1_35 : circuitH1_35.valid = true := by decide +kernel
private theorem chk_H1_42 : circuitH1_42.valid = true := by decide +kernel

/-- **H1-31 Crossed Receipt (Arbitrary Rank `W`)**: discharges `Uniform W (b31 t)` on any rank
`W` where `W (c31 t) < W (b31 t)`. -/
theorem h1_31_uniform_of_rank_lt {W : ℕ → ℕ} {t : ℕ} (hW : W (c31 t) < W (b31 t)) :
    Uniform W (b31 t) :=
  affineCircuit_uniform chk_H1_31 (fun c hc => by
    rcases List.mem_singleton.mp hc with rfl
    exact hW)

/-- **H1-35 Crossed Receipt (Arbitrary Rank `W`)**: discharges `Uniform W (b35 t)` on any rank
`W` where `W (c35 t) < W (b35 t)`. -/
theorem h1_35_uniform_of_rank_lt {W : ℕ → ℕ} {t : ℕ} (hW : W (c35 t) < W (b35 t)) :
    Uniform W (b35 t) :=
  affineCircuit_uniform chk_H1_35 (fun c hc => by
    rcases List.mem_singleton.mp hc with rfl
    exact hW)

/-- **H1-42 Crossed Receipt (Arbitrary Rank `W`)**: discharges `Uniform W (b42 t)` on any rank
`W` where `W (c42 t) < W (b42 t)`. -/
theorem h1_42_uniform_of_rank_lt {W : ℕ → ℕ} {t : ℕ} (hW : W (c42 t) < W (b42 t)) :
    Uniform W (b42 t) :=
  affineCircuit_uniform chk_H1_42 (fun c hc => by
    rcases List.mem_singleton.mp hc with rfl
    exact hW)

/-- **H1-31 Crossed Receipt at EVERY Middle/Buyer Promotion `E` and scale `L`**. -/
theorem h1_31_uniform_every_promotion (E : ℕ → Prop) (L t : ℕ)
    (hb : Live (b31 t)) (hc : Live (c31 t)) (hsh : Shield (c31 t)) :
    Uniform (Row314MiddleRaise.weight E L) (b31 t) :=
  h1_31_uniform_of_rank_lt
    (ownOne_shield_weight_lt E L (by unfold b31; omega) (by unfold c31; omega)
      hb hc hsh (by unfold b31 c31; omega))

/-- **H1-35 Crossed Receipt at EVERY Middle/Buyer Promotion `E` and scale `L`**. -/
theorem h1_35_uniform_every_promotion (E : ℕ → Prop) (L t : ℕ)
    (hb : Live (b35 t)) (hc : Live (c35 t)) (hsh : Shield (c35 t)) :
    Uniform (Row314MiddleRaise.weight E L) (b35 t) :=
  h1_35_uniform_of_rank_lt
    (ownOne_shield_weight_lt E L (by unfold b35; omega) (by unfold c35; omega)
      hb hc hsh (by unfold b35 c35; omega))

/-- **H1-42 Crossed Receipt at EVERY Middle/Buyer Promotion `E` and scale `L`**. -/
theorem h1_42_uniform_every_promotion (E : ℕ → Prop) (L t : ℕ)
    (hb : Live (b42 t)) (hc : Live (c42 t)) (hsh : Shield (c42 t)) :
    Uniform (Row314MiddleRaise.weight E L) (b42 t) :=
  h1_42_uniform_of_rank_lt
    (ownOne_shield_weight_lt E L (by unfold b42; omega) (by unfold c42; omega)
      hb hc hsh (by unfold b42 c42; omega))

#print axioms ownOne_shield_weight_lt
#print axioms h1_42_subset_h1_35
#print axioms h1_31_uniform_of_rank_lt
#print axioms h1_35_uniform_of_rank_lt
#print axioms h1_42_uniform_of_rank_lt
#print axioms h1_31_uniform_every_promotion
#print axioms h1_35_uniform_every_promotion
#print axioms h1_42_uniform_every_promotion

end CollatzConjecture.Row314CrossedH1Circuits
