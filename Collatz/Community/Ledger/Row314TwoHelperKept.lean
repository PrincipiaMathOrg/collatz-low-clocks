import Mathlib
import Collatz.Community.Ledger.SignedCycleUniformKept
import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.ThreeRow303Closed

/-!
# Two-helper Kept progression attached to the Sparse criterion

Part `lean-20c29f23c19d`, from note `n-8513b3db33`. On the progression
`z = 716326272 + 4294967296w` of the `SignedCycleUniformKept` chart,
the caller is paid at the existing `Row314MiddleFootprints.weight L`
by two fee-one helpers: the usual helper `A` (lower clocks 20/21,
upper prefix clocks 37/38 to `n, 3n+2`) and the second helper
`D = 2834913795982861821354802 + 16997648288528104232583168w`
(`T^10 n = D`, `T^10 (3n+2) = 9D-1`). Both helpers are strictly
cheaper than the caller at the same rank, so two `Below` instances
and four label transports give `Q P C`. The Sparse criterion is then
pruned by exactly this progression, without changing the rank.
-/

namespace CollatzConjecture.Row314TwoHelperKept

open Function
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (weight Kept Remaining)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314TariffBottom (parent Sparse Tight Goal)
open Row314CommonRank (Paid)
open Row314FootRank (Foot b243_104)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 40000

/-- The displayed subprogression parameter. -/
def zOf (w : ℕ) : ℕ := 716326272 + 4294967296 * w

/-- The second helper. -/
def D (w : ℕ) : ℕ :=
  2834913795982861821354802 + 16997648288528104232583168 * w

private theorem along (x a v j : ℕ) (dvd : 2 ^ j ∣ a) :
    shortcutStep^[j] (x + a * v) =
      shortcutStep^[j] x + (shortcutSlope j x * (a / 2 ^ j)) * v := by
  have form : a * v = 2 ^ j * ((a / 2 ^ j) * v) := by
    rw [← mul_assoc, Nat.mul_div_cancel' dvd]
  rw [form, shortcutIterate_add_pow, mul_assoc]

theorem caller_affine (w : ℕ) :
    SignedCycleUniformKept.caller (zOf w) =
      38141986184182648300540170034 + 228692691503821008993326727168 * w := by
  rw [(SignedCycleUniformKept.coordinates (zOf w)).1]
  have num : 2 ^ 37 * (1411243324270 + 2541865828329 * zOf w) - 809370914702 =
      6561 * (38141986184182648300540170034 +
        228692691503821008993326727168 * w) := by
    unfold zOf
    rw [Nat.sub_eq_iff_eq_add]
    · ring
    · have h1 : (809370914702 : ℕ) ≤ 2 ^ 37 * 1411243324270 := by
        decide +kernel
      refine h1.trans ?_
      rw [mul_add]
      exact Nat.le_add_right _ _
  rw [num]; exact Nat.mul_div_cancel_left _ (by decide : 0 < 6561)

theorem helper_affine (w : ℕ) :
    SignedCycleUniformKept.helper (zOf w) =
      2825332309939455429669642034 + 16940199370653408073579757568 * w := by
  rw [(SignedCycleUniformKept.coordinates (zOf w)).2]
  have num : 2 ^ 38 * (1411243324270 + 2541865828329 * zOf w) - 1618775618554 =
      177147 * (2825332309939455429669642034 +
        16940199370653408073579757568 * w) := by
    unfold zOf
    rw [Nat.sub_eq_iff_eq_add]
    · ring
    · have h1 : (1618775618554 : ℕ) ≤ 2 ^ 38 * 1411243324270 := by
        decide +kernel
      refine h1.trans ?_
      rw [mul_add]
      exact Nat.le_add_right _ _
  rw [num]; exact Nat.mul_div_cancel_left _ (by decide : 0 < 177147)

theorem seed_affine (w : ℕ) :
    SignedCycleUniformKept.upperSeed (zOf w) =
      107516730632831500187678408 + 644651549905658471635746816 * w := by
  rw [SignedCycleUniformKept.seed_chart]
  unfold zOf
  rw [Nat.sub_eq_iff_eq_add]
  · ring
  · have h1 : (347734 : ℕ) ≤ 59049 * 1411243324270 := by decide +kernel
    refine h1.trans ?_
    rw [mul_add]
    exact Nat.le_add_right _ _

theorem upper_D (w : ℕ) :
    shortcutStep^[10] (SignedCycleUniformKept.upperSeed (zOf w)) = D w := by
  rw [seed_affine]
  unfold D
  rw [along _ _ _ _ (by decide +kernel),
    show shortcutStep^[10] 107516730632831500187678408 =
      2834913795982861821354802 by decide +kernel,
    show shortcutSlope 10 107516730632831500187678408 *
        (644651549905658471635746816 / 2 ^ 10) =
      16997648288528104232583168 by decide +kernel]

theorem upper_D9 (w : ℕ) :
    shortcutStep^[10] (3 * SignedCycleUniformKept.upperSeed (zOf w) + 2) =
      9 * D w - 1 := by
  rw [seed_affine]
  have form : 3 * (107516730632831500187678408 +
        644651549905658471635746816 * w) + 2 =
      322550191898494500563035226 + 1933954649716975414907240448 * w := by ring
  rw [form, along _ _ _ _ (by decide +kernel),
    show shortcutStep^[10] 322550191898494500563035226 =
      9 * 2834913795982861821354802 - 1 by decide +kernel,
    show shortcutSlope 10 322550191898494500563035226 *
        (1933954649716975414907240448 / 2 ^ 10) =
      9 * 16997648288528104232583168 by decide +kernel]
  unfold D
  rw [← Nat.sub_add_comm (by decide +kernel :
    (1 : ℕ) ≤ 9 * 2834913795982861821354802), mul_add, mul_assoc]

/-- `D` is a fee-one Floor127 helper: its weight is itself. -/
theorem D_weight (w L : ℕ) : weight L (D w) = D w := by
  have eq : D w = Row314Floor127PromotionAudit.caller
      (34178648196166833301 + 204929208725502799872 * w) := by
    rw [Row314Floor127PromotionAudit.caller_chart]
    unfold D
    ring
  have foot : Foot (Row314Floor127PromotionAudit.buyer
      (34178648196166833301 + 204929208725502799872 * w)) := by
    refine ⟨b243_104, .of243_104, ⟨⟨2588950162, 1811939328⟩, 26, false⟩,
      List.mem_iff_getElem.mpr ⟨12, by decide, rfl⟩, ?_⟩
    change Row314Floor127PromotionAudit.buyer
        (34178648196166833301 + 204929208725502799872 * w) % 1811939328 =
      777010834
    rw [Row314Floor127PromotionAudit.buyer_chart,
      show 65170 + 147456 * (34178648196166833301 +
          204929208725502799872 * w) =
        777010834 + 1811939328 * (2781465510755764 +
          16677181699666569 * w) by ring,
      Nat.add_mul_mod_self_left]
  rw [eq]
  exact Row314Floor127PromotionAudit.old_weight foot L

private theorem caller_live (w : ℕ) :
    ThreeRow224Price.Live (SignedCycleUniformKept.caller (zOf w)) := by
  have form : SignedCycleUniformKept.caller (zOf w) =
      2098 + 2304 * (16554681503551496658220559 +
        99258980687422312931131392 * w) := by
    rw [caller_affine]; ring
  have row : SignedCycleUniformKept.caller (zOf w) % 288 = 82 := by
    rw [form]; omega
  have index : SignedCycleUniformKept.caller (zOf w) / 288 =
      7 + 8 * (16554681503551496658220559 +
        99258980687422312931131392 * w) := by
    rw [form]; omega
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row, by rw [index]; omega, by rw [index]; omega,
    by omega⟩)

/-- `D` is strictly cheaper than the caller at the same rank. -/
theorem D_affordable (w L : ℕ) :
    weight L (D w) < weight L (SignedCycleUniformKept.caller (zOf w)) := by
  have row : SignedCycleUniformKept.caller (zOf w) % 288 = 82 := by
    rw [caller_affine]; omega
  have price : 0 < Row314MiddleRaise.price Row314MiddleFootprints.Allowed
      (SignedCycleUniformKept.caller (zOf w)) :=
    Row314MiddleRaise.positive _ _
  have atCaller : weight L (SignedCycleUniformKept.caller (zOf w)) =
      Row314MiddleRaise.price Row314MiddleFootprints.Allowed
        (SignedCycleUniformKept.caller (zOf w)) *
        SignedCycleUniformKept.caller (zOf w) :=
    ThreeRow314Price.at_open314 (caller_live w) row
  have strict : D w < SignedCycleUniformKept.caller (zOf w) := by
    rw [caller_affine]
    unfold D
    omega
  rw [D_weight, atCaller]
  exact strict.trans_le (Nat.le_mul_of_pos_left _ price)

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (ih (shortcutStep x))

/-- The two-helper payment: `Q P C` from `Below` at the same rank. -/
theorem caller_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L w : ℕ)
    (below : TriplingAgreementBelowWith (weight L)
      P (SignedCycleUniformKept.caller (zOf w))) :
    Q P (SignedCycleUniformKept.caller (zOf w)) := by
  have hA : Q P (SignedCycleUniformKept.helper (zOf w)) := by
    apply below
    · rw [helper_affine]; omega
    · rw [helper_affine]; omega
    · exact SignedCycleUniformKept.affordable (zOf w) L
  have hD : Q P (D w) := by
    apply below
    · unfold D; omega
    · unfold D; omega
    · exact D_affordable w L
  have lowerEq : P (SignedCycleUniformKept.caller (zOf w)) ↔
      P (SignedCycleUniformKept.helper (zOf w)) :=
    (label inv 20 _).trans (by
      rw [SignedCycleUniformKept.lower]; exact (label inv 21 _).symm)
  have upperA : P (9 * SignedCycleUniformKept.helper (zOf w) - 1) ↔
      P (9 * D w - 1) := by
    have meet : shortcutStep^[48]
        (9 * SignedCycleUniformKept.helper (zOf w) - 1) = 9 * D w - 1 := by
      rw [show 48 = 10 + 38 by norm_num, Function.iterate_add_apply,
        SignedCycleUniformKept.upper_prefix_helper, upper_D9]
    exact (label inv 48 _).trans (by rw [meet])
  have upperC : P (9 * SignedCycleUniformKept.caller (zOf w) - 1) ↔ P (D w) := by
    have meet : shortcutStep^[47]
        (9 * SignedCycleUniformKept.caller (zOf w) - 1) = D w := by
      rw [show 47 = 10 + 37 by norm_num, Function.iterate_add_apply,
        SignedCycleUniformKept.upper_prefix_caller, upper_D]
    exact (label inv 47 _).trans (by rw [meet])
  exact lowerEq.trans (hA.trans (upperA.trans (hD.symm.trans upperC.symm)))

/-- The exact progression removed from the Sparse callback. -/
def Prog (h : ℕ) : Prop :=
  ∃ w, parent h = SignedCycleUniformKept.caller (zOf w)

/-- The Sparse criterion with exactly this progression pruned. -/
theorem remaining_iff_pruned {L : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining L P ↔
      ∀ h, Tight Shield Kept h → h % 32768 ≠ 20871 →
        ¬Row314CompSixCuts.Six h → ¬Paid (weight L) h → ¬Checked h →
        ¬Prog h → Goal (weight L) P h := by
  constructor
  · intro rem h tight ne six paid checked _
    exact rem h tight ne six paid checked
  intro pruned h tight ne six paid checked below
  by_cases prog : Prog h
  · obtain ⟨w, eq⟩ := prog
    rw [eq] at below ⊢
    exact caller_paid inv L w below
  · exact pruned h tight ne six paid checked prog below

theorem open_steps_iff_pruned {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Tight Shield Kept h → h % 32768 ≠ 20871 →
        ¬Row314CompSixCuts.Six h → ¬Paid (weight L) h → ¬Checked h →
        ¬Prog h → Goal (weight L) ReachesOne h :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans
    (remaining_iff_pruned invariant)

#print axioms caller_affine
#print axioms upper_D
#print axioms D_weight
#print axioms D_affordable
#print axioms caller_paid
#print axioms remaining_iff_pruned
#print axioms open_steps_iff_pruned

end CollatzConjecture.Row314TwoHelperKept
