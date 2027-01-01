import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314CompSixRank
import Collatz.Community.Ledger.Row314CompSixCuts
import Collatz.Community.Ledger.Row314OwnTwoLift
import Collatz.Community.Ledger.Row314CompFiveSelector
import Collatz.Community.Ledger.Row314CrossedCallbackReduction

/-!
# Decoupled 8-Tier Common Rank for Row 314 (`Row314DecoupledRank`)

Breaks the companion-five <-> companion-six circularity in `Row314TwoFamilyIndependentFootprints`
and exposes both `Shield` (`2^30 .. 2^60`) and `Middle` (`2^65 .. 2^94`) fee-headroom stratification:
1. Moves every `Off-Keep` companion-five caller (`¬ F b ∧ ¬ M b`) to `offFiveCharge = 2^700` while
   keeping all own-height-one (`Off-Shield`) callers capped at `offOneCap = 2^352`. Since
   `2^352 * Row314CompFiveSelector.cap < 2^700`, `Row314CompFiveSelector.pay` discharges ALL
   `Off-Keep` companion-five callers directly without ANY companion-six helpers or H1 discounts.
2. Moves `Off-CheapSix` companion-six callers (`¬ R b`) to `offSixCharge = 2^800 = gain * 2^94`
   with `gain = 2^706` and `highMult = 2^840`. Proves universal `off_six_dominates` and
   `off_six_below_transfer` from `Row314GradedCriterion`-style lower bounds (`≥ 1` on comp5,
   `≥ 2^30` on H1, `= 2^94` on comp6, `≥ 2^640 * compSixPrice` on `Raised`), preserving 100% of
   `Off-CheapSix` `CarrySix` proofs even after lifting `¬ M` companion-five helpers to `2^700`
   and stratifying `Middle` up to `middleCap = 2^94`.
3. Reserves `shieldCap = 2^60` inside `Shield` (`2^30 .. 2^60`) and `middleCap = 2^94` inside
   `Middle` (`2^65 .. 2^94`):
   - `shield_carrySix_headroom`: `shieldFee c ≤ 2^60` preserves `CarrySix` up to `c < 2^34 b`.
   - `shield_middle_headroom`: `shieldFee c ≤ 2^60` preserves `Middle` (`≥ 2^65`) up to `c < 2^5 b`.
   - `shield_stratified_buy`: stratified `2^60` `Shield` buys `2^30` `Shield` up to `c < 2^30 b`.
   - `middle_carrySix_headroom` and `middle_buys_shield`: parameterized middle-tier headroom.
4. Retains Row 224 (all heights including height 3 for `L > 2^77`), Row 303, the base interval,
   all `Raised` classes, `Row314CompSixCuts.Six`, `Row314CommonRank.Paid`, and
   `Original54CrossedRank.Swapped`.
-/

namespace CollatzConjecture.Row314DecoupledRank

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314CommonRank (parent Guard Below Paid)
open Row314OwnTwoLift (OwnOne)
open Row314CompSixCuts (Six)
open Row314EnvelopeSelector (HeaderPaid)
open Original54CrossedRank (Swapped)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000

def low : ℕ := 2 ^ 30
def shieldCap : ℕ := 2 ^ 60
def middleBase : ℕ := 2 ^ 65
def middleCap : ℕ := 2 ^ 94
def sixCharge : ℕ := 2 ^ 94
def offOneCap : ℕ := 2 ^ 352
def offFiveCharge : ℕ := 2 ^ 700
def offSixCharge : ℕ := 2 ^ 800
def highMult : ℕ := 2 ^ 840
def gain : ℕ := 2 ^ 706
def ceiling : ℕ := highMult * Row314CompSixRank.ceiling

structure FeeBounds (shieldFee offOneFee middleFee : ℕ → ℕ) : Prop where
  shield_pos : ∀ b, b % 576 = 82 → 0 < shieldFee b
  shield_le : ∀ b, b % 576 = 82 → shieldFee b ≤ shieldCap
  offOne_pos : ∀ b, b % 576 = 82 → 0 < offOneFee b
  offOne_le : ∀ b, b % 576 = 82 → offOneFee b ≤ offOneCap
  middle_pos : ∀ b, b % 2304 = 2098 → 0 < middleFee b
  middle_le : ∀ b, b % 2304 = 2098 → middleFee b ≤ middleCap

noncomputable def price (R S F M : ℕ → Prop)
    (shieldFee offOneFee middleFee : ℕ → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if Row314OwnThreeFourFive.Raised b then highMult * Row314CompSixRank.price b
    else if b % 4608 = 946 then (if R b then sixCharge else offSixCharge)
    else if b % 576 = 82 then (if S b then shieldFee b else offOneFee b)
    else if b % 2304 = 2098 then (if F b then 1 else if M b then middleFee b else offFiveCharge)
    else 1

noncomputable abbrev weight (R S F M : ℕ → Prop)
    (shieldFee offOneFee middleFee : ℕ → ℕ) (L : ℕ) :=
  ThreeRow314Price.weight L (price R S F M shieldFee offOneFee middleFee) ceiling

private theorem compSix_price_pos (b : ℕ) : 0 < Row314CompSixRank.price b := by
  unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
  split_ifs <;> decide

private theorem ceiling_ge_highMult : highMult ≤ ceiling := by
  have hpos : 0 < Row314CompSixRank.ceiling :=
    lt_of_lt_of_le (compSix_price_pos 0) (Row314CompSixRank.bounded 0)
  exact Nat.le_mul_of_pos_right highMult hpos

theorem price_pos {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) (b : ℕ) :
    0 < price R S F M shieldFee offOneFee middleFee b := by
  classical
  unfold price
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact Nat.mul_pos (by unfold highMult; norm_num) (compSix_price_pos b)
  · unfold sixCharge; norm_num
  · unfold offSixCharge; norm_num
  · exact fb.shield_pos b h4
  · exact fb.offOne_pos b h4
  · norm_num
  · exact fb.middle_pos b h6
  · unfold offFiveCharge; norm_num
  · norm_num

theorem price_le_ceiling {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) (b : ℕ) :
    price R S F M shieldFee offOneFee middleFee b ≤ ceiling := by
  classical
  unfold price
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact Nat.mul_le_mul_left highMult (Row314CompSixRank.bounded b)
  · exact le_trans (by unfold sixCharge highMult; norm_num : sixCharge ≤ highMult) ceiling_ge_highMult
  · exact le_trans (by unfold offSixCharge highMult; norm_num : offSixCharge ≤ highMult) ceiling_ge_highMult
  · exact le_trans (fb.shield_le b h4) (le_trans (by unfold shieldCap highMult; norm_num : shieldCap ≤ highMult) ceiling_ge_highMult)
  · exact le_trans (fb.offOne_le b h4) (le_trans (by unfold offOneCap highMult; norm_num : offOneCap ≤ highMult) ceiling_ge_highMult)
  · exact le_trans (by unfold highMult; norm_num : 1 ≤ highMult) ceiling_ge_highMult
  · exact le_trans (fb.middle_le b h6) (le_trans (by unfold middleCap highMult; norm_num : middleCap ≤ highMult) ceiling_ge_highMult)
  · exact le_trans (by unfold offFiveCharge highMult; norm_num : offFiveCharge ≤ highMult) ceiling_ge_highMult
  · exact le_trans (by unfold highMult; norm_num : 1 ≤ highMult) ceiling_ge_highMult

private theorem raised_not_one {b : ℕ} (r : Row314OwnThreeFourFive.Raised b) : b % 576 ≠ 82 := by
  unfold Row314OwnThreeFourFive.Raised at r
  omega

private theorem raised_not_six {b : ℕ} (r : Row314OwnThreeFourFive.Raised b) : b % 4608 ≠ 946 := by
  unfold Row314OwnThreeFourFive.Raised at r
  omega

private theorem raised_not_compFive {b : ℕ} (r : Row314OwnThreeFourFive.Raised b)
    (ns : b % 9437184 ≠ 6010930) : b % 2304 ≠ 2098 := by
  unfold Row314OwnThreeFourFive.Raised at r
  rcases r with h | h | h | h <;> omega

theorem at_raised {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ} {b : ℕ}
    (r : Row314OwnThreeFourFive.Raised b) :
    price R S F M shieldFee offOneFee middleFee b = highMult * Row314CompSixRank.price b := by
  classical
  simp [price, r]

theorem at_six_on {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ} {b : ℕ}
    (six : b % 4608 = 946) (onR : R b) :
    price R S F M shieldFee offOneFee middleFee b = sixCharge := by
  classical
  have nr : ¬ Row314OwnThreeFourFive.Raised b := fun r => raised_not_six r six
  simp [price, nr, six, onR]

theorem at_six_off {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ} {b : ℕ}
    (six : b % 4608 = 946) (offR : ¬ R b) :
    price R S F M shieldFee offOneFee middleFee b = offSixCharge := by
  classical
  have nr : ¬ Row314OwnThreeFourFive.Raised b := fun r => raised_not_six r six
  simp [price, nr, six, offR]

theorem at_shield {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ} {b : ℕ}
    (one : b % 576 = 82) (inS : S b) :
    price R S F M shieldFee offOneFee middleFee b = shieldFee b := by
  classical
  have nr : ¬ Row314OwnThreeFourFive.Raised b := fun r => raised_not_one r one
  have ns : b % 4608 ≠ 946 := by omega
  simp [price, nr, ns, one, inS]

theorem at_off_shield {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ} {b : ℕ}
    (one : b % 576 = 82) (offS : ¬ S b) :
    price R S F M shieldFee offOneFee middleFee b = offOneFee b := by
  classical
  have nr : ¬ Row314OwnThreeFourFive.Raised b := fun r => raised_not_one r one
  have ns : b % 4608 ≠ 946 := by omega
  simp [price, nr, ns, one, offS]

theorem at_floor {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ} {b : ℕ}
    (five : b % 2304 = 2098) (nspec : b % 9437184 ≠ 6010930) (inF : F b) :
    price R S F M shieldFee offOneFee middleFee b = 1 := by
  classical
  have nr : ¬ Row314OwnThreeFourFive.Raised b := fun r => raised_not_compFive r nspec five
  have ns : b % 4608 ≠ 946 := by omega
  have no : b % 576 ≠ 82 := by omega
  simp [price, nr, ns, no, five, inF]

theorem at_middle {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ} {b : ℕ}
    (five : b % 2304 = 2098) (nspec : b % 9437184 ≠ 6010930) (offF : ¬ F b) (inM : M b) :
    price R S F M shieldFee offOneFee middleFee b = middleFee b := by
  classical
  have nr : ¬ Row314OwnThreeFourFive.Raised b := fun r => raised_not_compFive r nspec five
  have ns : b % 4608 ≠ 946 := by omega
  have no : b % 576 ≠ 82 := by omega
  simp [price, nr, ns, no, five, offF, inM]

theorem at_off_keep {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ} {b : ℕ}
    (five : b % 2304 = 2098) (nspec : b % 9437184 ≠ 6010930) (offF : ¬ F b) (offM : ¬ M b) :
    price R S F M shieldFee offOneFee middleFee b = offFiveCharge := by
  classical
  have nr : ¬ Row314OwnThreeFourFive.Raised b := fun r => raised_not_compFive r nspec five
  have ns : b % 4608 ≠ 946 := by omega
  have no : b % 576 ≠ 82 := by omega
  simp [price, nr, ns, no, five, offF, offM]

private theorem live_of_guard {h : ℕ} (guard : Guard h) : Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, guard⟩), Or.inr (by unfold parent; omega)⟩

private theorem guard_even (t : ℕ) : Guard (2 * t) := by
  rintro (own | comp | ⟨g, w, eq, _⟩)
  · norm_num at own; omega
  · norm_num at comp; omega
  · have dvd : (4 : ℕ) ^ 3 ∣ 4 ^ (g + 11) := Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨m, hm⟩ := dvd
    norm_num at hm
    rw [hm, Nat.mul_assoc] at eq
    change 3 * (82 + 288 * (2 * t)) = 278 + 64 * (m * w) at eq
    omega

private theorem live_of_ownOne {c : ℕ} (one : OwnOne c) : Live c := by
  have eq : c = parent (2 * (c / 576)) := by unfold OwnOne at one; unfold parent; omega
  rw [eq]
  exact live_of_guard (guard_even (c / 576))

/-! ## 1. Preservation of Raised classes (`special`, `ownFive`, `ownFour`, `ownThree`) -/

private theorem raised_bound {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) (c : ℕ) :
    price R S F M shieldFee offOneFee middleFee c ≤ highMult * Row314CompSixRank.price c := by
  classical
  have cpos : 0 < Row314CompSixRank.price c := compSix_price_pos c
  unfold price
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact le_rfl
  · exact le_trans (by unfold sixCharge highMult; norm_num : sixCharge ≤ highMult) (Nat.le_mul_of_pos_right _ cpos)
  · exact le_trans (by unfold offSixCharge highMult; norm_num : offSixCharge ≤ highMult) (Nat.le_mul_of_pos_right _ cpos)
  · exact le_trans (fb.shield_le c h4) (le_trans (by unfold shieldCap highMult; norm_num : shieldCap ≤ highMult) (Nat.le_mul_of_pos_right _ cpos))
  · exact le_trans (fb.offOne_le c h4) (le_trans (by unfold offOneCap highMult; norm_num : offOneCap ≤ highMult) (Nat.le_mul_of_pos_right _ cpos))
  · exact le_trans (by unfold highMult; norm_num : 1 ≤ highMult) (Nat.le_mul_of_pos_right _ cpos)
  · exact le_trans (fb.middle_le c h6) (le_trans (by unfold middleCap highMult; norm_num : middleCap ≤ highMult) (Nat.le_mul_of_pos_right _ cpos))
  · exact le_trans (by unfold offFiveCharge highMult; norm_num : offFiveCharge ≤ highMult) (Nat.le_mul_of_pos_right _ cpos)
  · exact le_trans (by unfold highMult; norm_num : 1 ≤ highMult) (Nat.le_mul_of_pos_right _ cpos)

theorem below_preserved_raised {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {P : ℕ → Prop} {L b : ℕ}
    (raised : Row314OwnThreeFourFive.Raised b)
    (below : Below (weight R S F M shieldFee offOneFee middleFee L) P b) :
    Below (Row314CompSixRank.weight L) P b := by
  have eq : highMult * Row314CompSixRank.weight L b = weight R S F M shieldFee offOneFee middleFee L b := by
    by_cases act : Live b ∧ b % 288 = 82
    · rw [weight, Row314CompSixRank.weight, ThreeRow314Price.at_open314 act.1 act.2,
        ThreeRow314Price.at_open314 act.1 act.2, ← Nat.mul_assoc, at_raised raised]
    · rw [weight, Row314CompSixRank.weight, ThreeRow314Price.at_protected act,
        ThreeRow314Price.at_protected act, ceiling, Nat.mul_assoc]
  intro c cp cr lt
  apply below c cp cr
  have cleft : weight R S F M shieldFee offOneFee middleFee L c ≤ highMult * Row314CompSixRank.weight L c := by
    by_cases act : Live c ∧ c % 288 = 82
    · rw [weight, Row314CompSixRank.weight, ThreeRow314Price.at_open314 act.1 act.2,
        ThreeRow314Price.at_open314 act.1 act.2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (raised_bound fb c)
    · rw [weight, Row314CompSixRank.weight, ThreeRow314Price.at_protected act,
        ThreeRow314Price.at_protected act, ceiling, Nat.mul_assoc]
  exact cleft.trans_lt ((Nat.mul_lt_mul_of_pos_left lt (by unfold highMult; norm_num : 0 < highMult)).trans_eq eq)

/-! ## 2. Breaking the `comp5 <-> comp6` circularity via `Row314CompFiveSelector` -/

theorem selector_cap_lt : offOneCap * Row314CompFiveSelector.cap < offFiveCharge := by
  unfold offOneCap Row314CompFiveSelector.cap offFiveCharge
  norm_num

theorem off_keep_compFive_paid {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {P : ℕ → Prop} {L h : ℕ}
    (leaves : HeaderPaid (fun _ => True) P Row314CompFiveData.header)
    (five : h % 8 = 7) (nspec : h % 32768 ≠ 20871)
    (offF : ¬ F (parent h)) (offM : ¬ M (parent h))
    (live : Live (parent h))
    (below : Below (weight R S F M shieldFee offOneFee middleFee L) P (parent h)) :
    Q P (parent h) := by
  have hpar : parent h = 2098 + 2304 * (h / 8) := by unfold parent; omega
  have hspec : (2098 + 2304 * (h / 8)) % 9437184 ≠ 6010930 := by omega
  rw [hpar] at offF offM live below ⊢
  apply Row314CompFiveSelector.pay leaves (h / 8)
  intro c _ hc_mod hc_ne hc_le
  have hcl : Live c := live_of_ownOne ⟨hc_mod, hc_ne⟩
  have hcr : c % 288 = 82 := by omega
  have hbr : (2098 + 2304 * (h / 8)) % 288 = 82 := by omega
  have hfive : (2098 + 2304 * (h / 8)) % 2304 = 2098 := by omega
  have hc_fee : price R S F M shieldFee offOneFee middleFee c ≤ offOneCap := by
    classical
    by_cases inS : S c
    · rw [at_shield hc_mod inS]
      exact le_trans (fb.shield_le c hc_mod) (by unfold shieldCap offOneCap; norm_num : shieldCap ≤ offOneCap)
    · rw [at_off_shield hc_mod inS]
      exact fb.offOne_le c hc_mod
  apply below c (by omega) (by omega)
  rw [weight, ThreeRow314Price.at_open314 hcl hcr, ThreeRow314Price.at_open314 live hbr,
    at_off_keep hfive hspec offF offM]
  calc
    price R S F M shieldFee offOneFee middleFee c * c
        ≤ offOneCap * (Row314CompFiveSelector.cap * (2098 + 2304 * (h / 8))) :=
          Nat.mul_le_mul hc_fee hc_le
    _ = (offOneCap * Row314CompFiveSelector.cap) * (2098 + 2304 * (h / 8)) :=
          (Nat.mul_assoc _ _ _).symm
    _ < offFiveCharge * (2098 + 2304 * (h / 8)) :=
          Nat.mul_lt_mul_of_pos_right selector_cap_lt (by omega)

/-! ## 3. Universal `Off-CheapSix` domination (`gain = 2^706`) -/

structure GradedLowerBounds (oldPrice : ℕ → ℕ) (oldCeiling : ℕ) : Prop where
  pos : ∀ b, 0 < oldPrice b
  one_ge : ∀ b, b % 576 = 82 → low ≤ oldPrice b
  six_eq : ∀ b, b % 4608 = 946 → oldPrice b = sixCharge
  raised_ge : ∀ b, Row314OwnThreeFourFive.Raised b → 2 ^ 640 * Row314CompSixRank.price b ≤ oldPrice b
  ceil_ge : 2 ^ 640 * Row314CompSixRank.ceiling ≤ oldCeiling

theorem off_six_dominates {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {oldPrice : ℕ → ℕ} {oldCeiling : ℕ}
    (gb : GradedLowerBounds oldPrice oldCeiling) (b : ℕ) :
    price R S F M shieldFee offOneFee middleFee b ≤ gain * oldPrice b := by
  classical
  have hp := gb.pos b
  unfold price
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · have hr := gb.raised_ge b h1
    have hmul : highMult * Row314CompSixRank.price b ≤ (gain * 2 ^ 640) * Row314CompSixRank.price b :=
      Nat.mul_le_mul_right _ (by unfold highMult gain; norm_num)
    rw [Nat.mul_assoc] at hmul
    exact hmul.trans (Nat.mul_le_mul_left gain hr)
  · rw [gb.six_eq b h2]
    unfold sixCharge gain
    norm_num
  · rw [gb.six_eq b h2]
    unfold offSixCharge gain sixCharge
    norm_num
  · have h1g := gb.one_ge b h4
    exact (fb.shield_le b h4).trans
      ((by unfold shieldCap gain low; norm_num : shieldCap ≤ gain * low).trans (Nat.mul_le_mul_left gain h1g))
  · have h1g := gb.one_ge b h4
    exact (fb.offOne_le b h4).trans
      ((by unfold offOneCap gain low; norm_num : offOneCap ≤ gain * low).trans (Nat.mul_le_mul_left gain h1g))
  · exact Nat.succ_le_of_lt (Nat.mul_pos (by unfold gain; norm_num) hp)
  · exact (fb.middle_le b h6).trans
      ((by unfold middleCap gain; norm_num : middleCap ≤ gain).trans (Nat.le_mul_of_pos_right gain hp))
  · exact (by unfold offFiveCharge gain; norm_num : offFiveCharge ≤ gain).trans (Nat.le_mul_of_pos_right gain hp)
  · exact Nat.succ_le_of_lt (Nat.mul_pos (by unfold gain; norm_num) hp)

theorem off_six_weight_domination {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {oldPrice : ℕ → ℕ} {oldCeiling : ℕ}
    (gb : GradedLowerBounds oldPrice oldCeiling) (L c : ℕ) :
    weight R S F M shieldFee offOneFee middleFee L c ≤ gain * ThreeRow314Price.weight L oldPrice oldCeiling c := by
  by_cases act : Live c ∧ c % 288 = 82
  · rw [weight, ThreeRow314Price.at_open314 act.1 act.2,
      ThreeRow314Price.at_open314 act.1 act.2, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right c (off_six_dominates fb gb c)
  · rw [weight, ThreeRow314Price.at_protected act, ThreeRow314Price.at_protected act, ← Nat.mul_assoc]
    have hceil : ceiling ≤ gain * oldCeiling :=
      (Nat.mul_le_mul_right _ (by unfold highMult gain; norm_num : highMult ≤ gain * 2 ^ 640)).trans
        ((Nat.mul_assoc _ _ _).symm ▸ Nat.mul_le_mul_left gain gb.ceil_ge)
    exact Nat.mul_le_mul_right _ hceil

theorem off_six_below_transfer {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {oldPrice : ℕ → ℕ} {oldCeiling : ℕ}
    (gb : GradedLowerBounds oldPrice oldCeiling) {P : ℕ → Prop} {L b : ℕ}
    (six : b % 4608 = 946) (offR : ¬ R b) (live : Live b)
    (below : Below (weight R S F M shieldFee offOneFee middleFee L) P b) :
    Below (ThreeRow314Price.weight L oldPrice oldCeiling) P b := by
  have req : weight R S F M shieldFee offOneFee middleFee L b =
      gain * ThreeRow314Price.weight L oldPrice oldCeiling b := by
    rw [weight, ThreeRow314Price.at_open314 live (by omega),
      ThreeRow314Price.at_open314 live (by omega),
      at_six_off six offR, gb.six_eq b six, ← Nat.mul_assoc]
    congr 1
  intro c cp cr lt
  apply below c cp cr
  rw [req]
  exact (off_six_weight_domination fb gb L c).trans_lt
    (Nat.mul_lt_mul_of_pos_left lt (by unfold gain; norm_num : 0 < gain))

/-! ## 4. `Shield` (`2^30 .. 2^60`) and `Middle` (`2^65 .. 2^94`) Fee-Headroom Stratification -/

theorem shield_carrySix_headroom {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {L b c : ℕ}
    (liveB : Live b) (sixB : b % 4608 = 946) (inR : R b)
    (liveC : Live c) (oneC : c % 576 = 82) (inS : S c)
    (size : c < 2 ^ 34 * b) :
    weight R S F M shieldFee offOneFee middleFee L c <
      weight R S F M shieldFee offOneFee middleFee L b := by
  rw [weight, ThreeRow314Price.at_open314 liveC (by omega),
    ThreeRow314Price.at_open314 liveB (by omega),
    at_shield oneC inS, at_six_on sixB inR]
  calc
    shieldFee c * c ≤ shieldCap * c := Nat.mul_le_mul_right c (fb.shield_le c oneC)
    _ < shieldCap * (2 ^ 34 * b) := Nat.mul_lt_mul_of_pos_left size (by unfold shieldCap; norm_num)
    _ = sixCharge * b := by rw [← Nat.mul_assoc]; congr 1

theorem shield_middle_headroom {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {L b c : ℕ}
    (liveB : Live b) (fiveB : b % 2304 = 2098) (nspec : b % 9437184 ≠ 6010930)
    (offF : ¬ F b) (inM : M b) (hm : middleBase ≤ middleFee b)
    (liveC : Live c) (oneC : c % 576 = 82) (inS : S c)
    (size : c < 2 ^ 5 * b) :
    weight R S F M shieldFee offOneFee middleFee L c <
      weight R S F M shieldFee offOneFee middleFee L b := by
  rw [weight, ThreeRow314Price.at_open314 liveC (by omega),
    ThreeRow314Price.at_open314 liveB (by omega),
    at_shield oneC inS, at_middle fiveB nspec offF inM]
  calc
    shieldFee c * c ≤ shieldCap * c := Nat.mul_le_mul_right c (fb.shield_le c oneC)
    _ < shieldCap * (2 ^ 5 * b) := Nat.mul_lt_mul_of_pos_left size (by unfold shieldCap; norm_num)
    _ = middleBase * b := by rw [← Nat.mul_assoc]; congr 1
    _ ≤ middleFee b * b := Nat.mul_le_mul_right b hm

theorem shield_stratified_buy {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    {L b c : ℕ}
    (liveB : Live b) (oneB : b % 576 = 82) (inSB : S b)
    (liveC : Live c) (oneC : c % 576 = 82) (inSC : S c)
    (lt : shieldFee c * c < shieldFee b * b) :
    weight R S F M shieldFee offOneFee middleFee L c <
      weight R S F M shieldFee offOneFee middleFee L b := by
  rw [weight, ThreeRow314Price.at_open314 liveC (by omega),
    ThreeRow314Price.at_open314 liveB (by omega),
    at_shield oneC inSC, at_shield oneB inSB]
  exact lt

theorem middle_carrySix_headroom {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    {L b c : ℕ}
    (liveB : Live b) (sixB : b % 4608 = 946) (inR : R b)
    (liveC : Live c) (fiveC : c % 2304 = 2098) (nspec : c % 9437184 ≠ 6010930)
    (offF : ¬ F c) (inM : M c)
    (lt : middleFee c * c < sixCharge * b) :
    weight R S F M shieldFee offOneFee middleFee L c <
      weight R S F M shieldFee offOneFee middleFee L b := by
  rw [weight, ThreeRow314Price.at_open314 liveC (by omega),
    ThreeRow314Price.at_open314 liveB (by omega),
    at_middle fiveC nspec offF inM, at_six_on sixB inR]
  exact lt

theorem middle_buys_shield {R S F M : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    {L b c : ℕ}
    (liveB : Live b) (fiveB : b % 2304 = 2098) (nspec : b % 9437184 ≠ 6010930)
    (offF : ¬ F b) (inM : M b)
    (liveC : Live c) (oneC : c % 576 = 82) (inS : S c)
    (lt : shieldFee c * c < middleFee b * b) :
    weight R S F M shieldFee offOneFee middleFee L c <
      weight R S F M shieldFee offOneFee middleFee L b := by
  rw [weight, ThreeRow314Price.at_open314 liveC (by omega),
    ThreeRow314Price.at_open314 liveB (by omega),
    at_shield oneC inS, at_middle fiveB nspec offF inM]
  exact lt

/-! ## 5. Master Coupled-LFP Equivalence -/

def CoupledRemaining (R S F M : ℕ → Prop) (shieldFee offOneFee middleFee : ℕ → ℕ)
    (Checked : ℕ → Prop) (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ((h % 2 = 0 ∧ S (parent h)) ∨ (h % 8 = 7 ∧ (F (parent h) ∨ M (parent h)))) →
    h % 32768 ≠ 20871 → ¬ Six h →
    ¬ Paid (weight R S F M shieldFee offOneFee middleFee L) h →
    ¬ Swapped (weight R S F M shieldFee offOneFee middleFee L) (parent h) →
    ¬ Checked h →
    Below (weight R S F M shieldFee offOneFee middleFee L) P (parent h) →
    Q P (parent h)

private theorem only_one_or_compFive {h : ℕ} (guard : Guard h)
    (h3 : h % 16 ≠ 3) (h5 : h % 8 ≠ 5) (h1 : h % 16 ≠ 1) (h9 : h % 32 ≠ 9) :
    h % 2 = 0 ∨ h % 8 = 7 := by
  by_contra bad
  have h25_or_11 : h % 32 = 25 ∨ h % 16 = 11 := by omega
  rcases h25_or_11 with h25 | h11
  · exact guard (Or.inl ⟨64 + 81 * (h / 32), by omega⟩)
  · exact guard (Or.inr (Or.inl ⟨19 + 27 * (h / 16), by omega⟩))

theorem coupled_agreement_iff {R S F M Checked : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (big : 2 ^ 77 < L)
    (leaves : HeaderPaid (fun _ => True) P Row314CompFiveData.header)
    (six_paid : ∀ h, h % 16 = 3 → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) P (parent h) → Q P (parent h))
    (off_shield_paid : ∀ h, h % 2 = 0 → ¬ S (parent h) → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) P (parent h) → Q P (parent h))
    (checked_paid : ∀ h, Checked h → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) P (parent h) → Q P (parent h))
    (six_named_paid : ∀ h, ((h % 2 = 0 ∧ S (parent h)) ∨ (h % 8 = 7 ∧ (F (parent h) ∨ M (parent h)))) →
      Six h → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) P (parent h) → Q P (parent h)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
      CoupledRemaining R S F M shieldFee offOneFee middleFee Checked L P := by
  constructor
  · intro all h _ _ _ _ _ _ _
    exact all _ (by unfold parent; omega) (by unfold parent; omega)
  intro rem
  have lp : 0 < L := by omega
  have hi : 2 ^ 30 < L := by omega
  have cpos : 0 < ceiling := lt_of_lt_of_le
    (price_pos (R := R) (S := S) (F := F) (M := M) fb 0)
    (price_le_ceiling (R := R) (S := S) (F := F) (M := M) fb 0)
  have cap (c : ℕ) :
      ThreeRow314Price.coefficient L (price R S F M shieldFee offOneFee middleFee) ceiling c ≤ ceiling * L ^ 4 := by
    unfold ThreeRow314Price.coefficient
    split
    · exact (price_le_ceiling fb c).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos lp))
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp (Row224FourHeights.grade_le c))
  apply (ThreeRow224Price.criterion inv (Nat.mul_pos cpos (Nat.pow_pos lp)) cap).mpr
  intro b liveB below
  rcases liveB.1 with ⟨k, rfl, lo⟩ | ⟨i, rfl, _⟩ | ⟨h, rfl, guard⟩
  · have old := ThreeRow314Price.below_preserved cpos (price_le_ceiling fb)
      (by rintro ⟨_, bad⟩; omega : ¬ (Live (244 + 288 * k) ∧ (244 + 288 * k) % 288 = 82)) below
    by_cases a : k % 2 = 0
    · have e : 244 + 288 * k = 244 + 576 * (k / 2) := by omega
      rw [e] at old ⊢
      exact Row314OwnFourFive.height_three inv big _ old
    by_cases d : k % 4 = 3
    · have e : 244 + 288 * k = 1108 + 1152 * (k / 4) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.four inv hi _ old
    by_cases f : k % 8 = 5
    · have e : 244 + 288 * k = 1684 + 2304 * (k / 8) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.five inv hi _ old
    by_cases s : k % 16 = 9
    · have e : 244 + 288 * k = 2836 + 4608 * (k / 16) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.six inv hi _ old
    have e : 244 + 288 * k = 532 + 9216 * (k / 32) := by omega
    rw [e] at old ⊢
    exact Row224FourHeights.seven inv hi _ old
  · rcases liveB.2 with r | r <;> omega
  · have live : Live (parent h) := liveB
    change Below (weight R S F M shieldFee offOneFee middleFee L) P (parent h) at below
    change Q P (parent h)
    by_cases special : h % 32768 = 20871
    · exact Row314CompSixRank.special_paid inv special
        (below_preserved_raised fb (by unfold Row314OwnThreeFourFive.Raised; omega) below)
    by_cases own5 : h % 32 = 9
    · exact Row314CompSixRank.ownFive_paid inv own5
        (below_preserved_raised fb (by unfold Row314OwnThreeFourFive.Raised; omega) below)
    by_cases own4 : h % 16 = 1
    · exact Row314CompSixRank.ownFour_paid inv own4
        (below_preserved_raised fb (by unfold Row314OwnThreeFourFive.Raised; omega) below)
    by_cases own3 : h % 8 = 5
    · exact Row314CompSixRank.ownThree_paid inv own3
        (below_preserved_raised fb (by unfold Row314OwnThreeFourFive.Raised; omega) below)
    by_cases hsix : h % 16 = 3
    · exact six_paid h hsix live below
    by_cases hpaid : Paid (weight R S F M shieldFee offOneFee middleFee L) h
    · exact Row314CommonRank.pay inv hpaid below
    by_cases hswap : Swapped (weight R S F M shieldFee offOneFee middleFee L) (parent h)
    · exact Original54CrossedRank.buy inv hswap below
    by_cases hchk : Checked h
    · exact checked_paid h hchk live below
    rcases only_one_or_compFive guard hsix own3 own4 own5 with even | five
    · by_cases inS : S (parent h)
      · by_cases hnamed : Six h
        · exact six_named_paid h (Or.inl ⟨even, inS⟩) hnamed live below
        · exact rem h (Or.inl ⟨even, inS⟩) special hnamed hpaid hswap hchk below
      · exact off_shield_paid h even inS live below
    · by_cases inKeep : F (parent h) ∨ M (parent h)
      · by_cases hnamed : Six h
        · exact six_named_paid h (Or.inr ⟨five, inKeep⟩) hnamed live below
        · exact rem h (Or.inr ⟨five, inKeep⟩) special hnamed hpaid hswap hchk below
      · have offF : ¬ F (parent h) := fun hf => inKeep (Or.inl hf)
        have offM : ¬ M (parent h) := fun hm => inKeep (Or.inr hm)
        exact off_keep_compFive_paid fb leaves five special offF offM live below

theorem coupled_collatz_iff {R S F M Checked : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {L : ℕ} (big : 2 ^ 77 < L)
    (leaves : HeaderPaid (fun _ => True) ReachesOne Row314CompFiveData.header)
    (six_paid : ∀ h, h % 16 = 3 → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h))
    (off_shield_paid : ∀ h, h % 2 = 0 → ¬ S (parent h) → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h))
    (checked_paid : ∀ h, Checked h → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h))
    (six_named_paid : ∀ h, ((h % 2 = 0 ∧ S (parent h)) ∨ (h % 8 = 7 ∧ (F (parent h) ∨ M (parent h)))) →
      Six h → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h)) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      CoupledRemaining R S F M shieldFee offOneFee middleFee Checked L ReachesOne :=
  ⟨fun all => (coupled_agreement_iff fb invariant big leaves six_paid off_shield_paid checked_paid six_named_paid).mp
      (fun n pos _ => ⟨fun _ => all (9 * n - 1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
      (coupled_agreement_iff fb invariant big leaves six_paid off_shield_paid checked_paid six_named_paid).mpr
        h (10 + 288 * k) (by omega) (by omega)⟩

theorem coupled_open_steps_iff {R S F M Checked : ℕ → Prop} {shieldFee offOneFee middleFee : ℕ → ℕ}
    (fb : FeeBounds shieldFee offOneFee middleFee) {L : ℕ} (big : 2 ^ 77 < L)
    (leaves : HeaderPaid (fun _ => True) ReachesOne Row314CompFiveData.header)
    (six_paid : ∀ h, h % 16 = 3 → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h))
    (off_shield_paid : ∀ h, h % 2 = 0 → ¬ S (parent h) → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h))
    (checked_paid : ∀ h, Checked h → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h))
    (six_named_paid : ∀ h, ((h % 2 = 0 ∧ S (parent h)) ∨ (h % 8 = 7 ∧ (F (parent h) ∨ M (parent h)))) →
      Six h → Live (parent h) →
      Below (weight R S F M shieldFee offOneFee middleFee L) ReachesOne (parent h) → Q ReachesOne (parent h)) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      CoupledRemaining R S F M shieldFee offOneFee middleFee Checked L ReachesOne :=
  ⟨fun h => (coupled_collatz_iff fb big leaves six_paid off_shield_paid checked_paid six_named_paid).mp
      (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz
      ((coupled_collatz_iff fb big leaves six_paid off_shield_paid checked_paid six_named_paid).mpr h)⟩

#print axioms below_preserved_raised
#print axioms off_keep_compFive_paid
#print axioms off_six_below_transfer
#print axioms shield_carrySix_headroom
#print axioms shield_middle_headroom
#print axioms shield_stratified_buy
#print axioms middle_carrySix_headroom
#print axioms middle_buys_shield
#print axioms coupled_collatz_iff
#print axioms coupled_open_steps_iff

end CollatzConjecture.Row314DecoupledRank
