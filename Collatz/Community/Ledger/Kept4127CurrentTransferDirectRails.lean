import Collatz.Community.Ledger.Kept4127CurrentTransfer

/-!
# Current-Floor Fee-One Transfers on the `h = 4127` Kept Rail Across All Compatible Direct Witnesses

Builds on `Kept4127CurrentTransfer` (`rawCaller s = 1188658 + 2359296 * s`,
`rawHelper s = 105778 + 209952 * s`, exact clocks `17 / 4` and `13 / 0`) and certifies:
1. A reusable parametric theorem (`direct_rail_paid`) certifying for ANY compatible
   `b729_54[16]` / `Row314DirectSupport.Donors` subprogression `s = s0 + sStep * z`:
   - `Floor LowDonors (rawCaller s)`, `Kept (rawCaller s)`, and `Row314MiddleFootprints.Explicit (4127 + 8192 * s)`,
   - `Live (rawHelper s)`, nonspecial (`((rawHelper s - 82) / 288) % 32768 ≠ 20871`),
     `¬Row314OwnThreeFourFive.Raised (rawHelper s)`, and `Floor LowDonors (rawHelper s)`,
   - True helper tariff `1` across **EVERY** promotion `E : ℕ → Prop` and scale `L : ℕ`:
     `Row314MiddleRaise.weight E L (rawHelper s) = rawHelper s`,
   - Strict weight descent and `Row314CommonRank.Paid (Row314MiddleRaise.weight E L) (4127 + 8192 * s)`
     (specializing immediately to both `Row314MiddleFootprints.weight L` and `Row314BuyerFootprints.weight L`).
2. Explicit certification of the requested **`gate0`** rail (`s = 39530616965008 + 106993205379072 * z`,
   `C = 93264426483076703026 + 252428641478023053312 * z`,
   `A = 8299532093037465394 + 22463437455746924544 * z`),
   PLUS all five additional compatible `Row314DirectSupport.Donors` witnesses on `b729_54[16]`
   (**`gate1`**, **`gate3`**, **`gate4`**, **`gate10`**, **`gate12`**),
   PLUS promotion-independent upgrade of **`gate5`** to arbitrary `Row314MiddleRaise.weight E L`.
-/

namespace CollatzConjecture.Kept4127CurrentTransferDirectRails

open Function
open Kept4127CurrentTransfer (rawCaller rawHelper lower_raw upper_raw)
open Row314FootRank (b729_54 Foot)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (Floor)
open Row314MiddleFootprints (Kept)
open ThreeRow224Price (Live)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1300

private theorem chart_mod (x d z M r : ℕ) (initial : x % M = r) (stride : d % M = 0) :
    (x + d * z) % M = r := by
  rw [Nat.add_mod, Nat.mul_mod d z M, stride, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, initial]

private theorem live_of_phase (n : ℕ) (row : n % 288 = 82) (five : (n / 288) % 8 = 7)
    (off : ¬(2 ^ 22 : ℕ) ∣ 3 * n - 278) : Live n := by
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row, by omega, by omega, off⟩)

private theorem named_off {v : ℕ} (phase : v % 1024 = 515) :
    (7 + 8 * v) % 32768 ≠ 20871 ∧ ¬Row314CompSixCuts.Six (7 + 8 * v) ∧
      ¬Row314TwoFamilyIndependentFootprints.Checked (7 + 8 * v) := by
  refine ⟨by omega, ?_, ?_⟩
  · rintro ⟨t, eq | eq | eq | eq | eq | eq⟩ <;> omega
  intro hit
  rcases hit with cheap | splice | inside | ⟨w, h, o⟩
  · have c := cheap_even cheap
    omega
  · have c := splice_even splice
    omega
  · have c := interior_even inside
    omega
  have id : w = v := by omega
  subst w
  rcases o with d | remote
  · rcases d with old | more
    · cases old <;> omega
    · cases more <;> omega
  · cases remote <;> omega

private theorem not_dvd_seed {x aSeed : ℕ} (hmod : x % 4194304 = aSeed)
    (hoff : (3 * aSeed) % 4194304 ≠ 278) (hpos : 278 ≤ 3 * x) :
    ¬(2 ^ 22 : ℕ) ∣ 3 * x - 278 := by
  rintro ⟨k, hk⟩
  have h1 : 3 * x = 4194304 * k + 278 := by
    change 3 * x - 278 = 4194304 * k at hk
    omega
  have h2 : (3 * x) % 4194304 = 278 := by
    rw [h1, add_comm, Nat.add_mul_mod_self_left]
  have h3 : (3 * x) % 4194304 = (3 * aSeed) % 4194304 := by
    rw [Nat.mul_mod, hmod, show 3 % 4194304 = 3 by rfl]
  exact hoff (h3.symm.trans h2)

private theorem mod_of_special {b : ℕ} (hb288 : b % 288 = 82)
    (h : ((b - 82) / 288) % 32768 = 20871) : b % 9437184 = 6010930 := by
  have h82 : 82 ≤ b := by
    have := Nat.mod_le b 288; omega
  have hmul : b - 82 = 288 * ((b - 82) / 288) := by omega
  have hq : (b - 82) / 288 = 32768 * (((b - 82) / 288) / 32768) + 20871 := by
    have := Nat.div_add_mod ((b - 82) / 288) 32768; omega
  have hbe : b = 6010930 + 9437184 * (((b - 82) / 288) / 32768) := by
    have h1 : b = 82 + (b - 82) := (Nat.add_sub_of_le h82).symm
    have h2 : b - 82 = 288 * (32768 * (((b - 82) / 288) / 32768) + 20871) := by
      conv_lhs => rw [hmul, hq]
    rw [h2] at h1
    conv_lhs => rw [h1]
    ring
  rw [hbe, Nat.add_mul_mod_self_left]

private theorem helper_tag_facts {b aTag : ℕ} (hmod : b % 9437184 = aTag)
    (hfive : aTag % 2304 = 2098) (hns : aTag ≠ 6010930) :
    b % 288 = 82 ∧ b % 2304 = 2098 ∧ (b / 288) % 8 = 7 ∧
    ¬Row314OwnThreeFourFive.Raised b ∧ ((b - 82) / 288) % 32768 ≠ 20871 := by
  have hb2304 : b % 2304 = 2098 := by
    have hd : 2304 ∣ 9437184 := by decide
    rw [← Nat.mod_mod_of_dvd b hd, hmod, hfive]
  have hb288 : b % 288 = 82 := by
    have hd : 288 ∣ 2304 := by decide
    rw [← Nat.mod_mod_of_dvd b hd, hb2304]
  have hbDiv : (b / 288) % 8 = 7 := by
    clear hmod
    have hq : b = 2304 * (b / 2304) + 2098 := by
      have := Nat.div_add_mod b 2304; omega
    have hdiv : b / 288 = 8 * (b / 2304) + 7 := by omega
    rw [hdiv, add_comm, Nat.add_mul_mod_self_left]
  have hb4608 : b % 4608 ≠ 370 := by
    intro h
    clear hmod
    have hd : 2304 ∣ 4608 := by decide
    have h1 : b % 2304 = 370 % 2304 := by rw [← Nat.mod_mod_of_dvd b hd, h]
    omega
  have hb9216 : b % 9216 ≠ 2674 := by
    intro h
    clear hmod
    have hd : 2304 ∣ 9216 := by decide
    have h1 : b % 2304 = 2674 % 2304 := by rw [← Nat.mod_mod_of_dvd b hd, h]
    omega
  have hnRaised : ¬Row314OwnThreeFourFive.Raised b := by
    unfold Row314OwnThreeFourFive.Raised
    rintro (h | h | h | h)
    · clear hmod; omega
    · exact hb4608 h
    · exact hb9216 h
    · exact hns (hmod.symm.trans h)
  have hNonspec : ((b - 82) / 288) % 32768 ≠ 20871 := fun h =>
    hns (hmod.symm.trans (mod_of_special hb288 h))
  exact ⟨hb288, hb2304, hbDiv, hnRaised, hNonspec⟩

private theorem floor127_of_mod {c : ℕ} (hres : c % 14693280768 = 7892904754) :
    Floor LowDonors c := by
  let w := c / 14693280768
  let t := 95159 + 177147 * w
  have raw := Nat.mod_add_div c 14693280768
  rw [hres] at raw
  change 7892904754 + 14693280768 * w = c at raw
  have form : c = Row314Floor127PromotionAudit.caller t := by
    rw [← raw, Row314Floor127PromotionAudit.caller_chart]
    unfold t
    omega
  have foot : Foot (Row314Floor127PromotionAudit.buyer t) := by
    refine ⟨b729_54, .of729_54, ⟨⟨14031830674, 13060694016⟩, 13, false⟩,
      List.mem_iff_getElem.mpr ⟨16, by decide, rfl⟩, ?_⟩
    change Row314Floor127PromotionAudit.buyer t % 13060694016 = 971136658
    rw [Row314Floor127PromotionAudit.buyer_chart]
    unfold t
    rw [show 65170 + 147456 * (95159 + 177147 * w) =
          (65170 + 147456 * 95159) + 13060694016 * (2 * w) by ring,
      Nat.add_mul_mod_self_left]
  rw [form]
  exact Row314Floor127PromotionAudit.previous_floor foot

private theorem caller_explicit_of_floor {s : ℕ} (hcFloor : Floor LowDonors (rawCaller s)) :
    Row314MiddleFootprints.Explicit (4127 + 8192 * s) := by
  let h := 4127 + 8192 * s
  let v := 515 + 1024 * s
  have hrowC : rawCaller s = 82 + 288 * h := by unfold h rawCaller; ring
  have hv : h = 7 + 8 * v := by unfold h v; omega
  have hoff := named_off (v := v) (by unfold v; omega)
  have hcKept : Kept (rawCaller s) :=
    ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (Or.inl hcFloor),
      fun hit => hit.2.2.2.1 hcFloor⟩
  change Row314MiddleFootprints.Explicit h
  rw [hv]
  refine ⟨Or.inr ⟨by omega, ?_⟩, hoff.1, hoff.2.1, hoff.2.2⟩
  change Kept (82 + 288 * (7 + 8 * v))
  rw [← hv, ← hrowC]
  exact hcKept

private theorem helper_unit_of_direct (E : ℕ → Prop) (L b : ℕ)
    (hrow : b % 288 = 82) (hfive : b % 2304 = 2098)
    (hord : ¬Row314OwnThreeFourFive.Raised b) (hlive : Live b)
    (hdir : Row314DirectSupport.Donors b) :
    Row314MiddleRaise.weight E L b = b := by
  have hextra : LowDonors b := Or.inr (Or.inr (Or.inl hdir))
  have hfl : Floor LowDonors b := Or.inl hextra
  have hoff : ¬Row314MiddleRaise.Promoted E b := fun hit => hit.2.2.2.1 hfl
  have hkeep := (Row314TwoFamilyIndependentFootprints.protected_five_iff b).mpr (Or.inl hfl)
  rw [Row314MiddleRaise.weight_eq hoff]
  change ThreeRow314Price.weight L (Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade)
    (Row314TariffBottom.ceiling Row314FootRank.high) b = b
  have hn4608 : b % 4608 ≠ 946 := by
    intro h
    have hd : 2304 ∣ 4608 := by decide
    have h1 : b % 2304 = 946 % 2304 := by rw [← Nat.mod_mod_of_dvd b hd, h]
    omega
  have hn576 : b % 576 ≠ 82 := by
    intro h
    have hd : 576 ∣ 2304 := by decide
    have h1 : b % 576 = 2098 % 576 := by rw [← Nat.mod_mod_of_dvd b hd, hfive]
    omega
  rw [ThreeRow314Price.at_open314 hlive hrow,
    Row314TwoFamilyPrice.off_six grade hn4608,
    Row314FlexiblePrice.at_not_one grade hn576,
    Row314StratifiedPrice.at_floor grade hfive hord hkeep hfl, Nat.one_mul]

private theorem raw_arith (s : ℕ) :
    rawCaller s % 288 = 82 ∧ (rawCaller s / 288) % 8 = 7 ∧ 278 ≤ 3 * rawCaller s ∧
    0 < rawHelper s ∧ rawHelper s % 9 = 1 ∧ 278 ≤ 3 * rawHelper s ∧
    rawHelper s < rawCaller s := by
  unfold rawCaller rawHelper
  omega

/-- Parametric theorem certifying any `h = 4127 + 8192 * s` direct-support rail on `b729_54[16]`
    across EVERY promotion `E : ℕ → Prop` and scale `L : ℕ`. -/
theorem direct_rail_paid {s0 sStep aTag aSeed : ℕ}
    (hcFloor0 : rawCaller s0 % 14693280768 = 7892904754)
    (hcFloorS : (2359296 * sStep) % 14693280768 = 0)
    (hcSeed0 : rawCaller s0 % 4194304 = 1188658)
    (hcSeedS : (2359296 * sStep) % 4194304 = 0)
    (haTag0 : rawHelper s0 % 9437184 = aTag)
    (haTagS : (209952 * sStep) % 9437184 = 0)
    (haFive : aTag % 2304 = 2098)
    (haNonspecial : aTag ≠ 6010930)
    (haSeed0 : rawHelper s0 % 4194304 = aSeed)
    (haSeedS : (209952 * sStep) % 4194304 = 0)
    (haSeedOff : (3 * aSeed) % 4194304 ≠ 278)
    (hdirect : ∀ z, Row314DirectSupport.Donors (rawHelper (s0 + sStep * z)))
    (E : ℕ → Prop) (L z : ℕ) :
    let s := s0 + sStep * z
    let h := 4127 + 8192 * s
    rawCaller s = 82 + 288 * h ∧
    Floor LowDonors (rawCaller s) ∧
    Row314MiddleFootprints.Explicit h ∧
    Live (rawHelper s) ∧
    ((rawHelper s - 82) / 288) % 32768 ≠ 20871 ∧
    Row314MiddleRaise.weight E L (rawHelper s) = rawHelper s ∧
    Row314MiddleRaise.weight E L (rawHelper s) < Row314MiddleRaise.weight E L (rawCaller s) ∧
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h := by
  intro s h
  obtain ⟨hc288, hcDiv, hc278, haPos, haUnit9, ha278, hsh⟩ := raw_arith s
  have hcEq : rawCaller s = rawCaller s0 + (2359296 * sStep) * z := by
    unfold s rawCaller; ring
  have haEq : rawHelper s = rawHelper s0 + (209952 * sStep) * z := by
    unfold s rawHelper; ring
  have hrowC : rawCaller s = 82 + 288 * h := by
    unfold h rawCaller; ring
  have hcFloor : Floor LowDonors (rawCaller s) :=
    floor127_of_mod (hcEq ▸ chart_mod _ _ _ _ _ hcFloor0 hcFloorS)
  have hExplicit : Row314MiddleFootprints.Explicit h := caller_explicit_of_floor hcFloor
  have hcLive : Live (rawCaller s) :=
    live_of_phase (rawCaller s) hc288 hcDiv
      (not_dvd_seed (hcEq ▸ chart_mod _ _ _ _ _ hcSeed0 hcSeedS) (by decide) hc278)
  obtain ⟨ha288, ha2304, haDiv, haOrd, haNonspec⟩ :=
    helper_tag_facts (haEq ▸ chart_mod _ _ _ _ _ haTag0 haTagS) haFive haNonspecial
  have haLive : Live (rawHelper s) :=
    live_of_phase (rawHelper s) ha288 haDiv
      (not_dvd_seed (haEq ▸ chart_mod _ _ _ _ _ haSeed0 haSeedS) haSeedOff ha278)
  have haUnit : Row314MiddleRaise.weight E L (rawHelper s) = rawHelper s :=
    helper_unit_of_direct E L (rawHelper s) ha288 ha2304 haOrd haLive (hdirect z)
  have hAfford : Row314MiddleRaise.weight E L (rawHelper s) <
      Row314MiddleRaise.weight E L (rawCaller s) := by
    have hpos : 0 < Row314MiddleRaise.price E (rawCaller s) := Row314MiddleRaise.positive E _
    have hpeq : Row314MiddleRaise.weight E L (rawCaller s) =
        Row314MiddleRaise.price E (rawCaller s) * rawCaller s :=
      ThreeRow314Price.at_open314 hcLive hc288
    rw [haUnit, hpeq]
    exact hsh.trans_le (Nat.le_mul_of_pos_left _ hpos)
  have hPaid : Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h := by
    refine Or.inr (Or.inr (Or.inl ⟨rawHelper s, haPos, haUnit9, ?_, ⟨17, 4, ?_⟩, ⟨13, 0, ?_⟩⟩))
    · change _ < Row314MiddleRaise.weight E L (82 + 288 * h)
      rw [← hrowC]
      exact hAfford
    · change shortcutStep^[17] (82 + 288 * h) = shortcutStep^[4] (rawHelper s)
      rw [← hrowC]
      exact lower_raw s
    · change shortcutStep^[13] (9 * (82 + 288 * h) - 1) = 9 * rawHelper s - 1
      rw [← hrowC]
      exact upper_raw s
  exact ⟨hrowC, hcFloor, hExplicit, haLive, haNonspec, haUnit, hAfford, hPaid⟩

/-! ## Rail 0 (`Row314DirectSupport.Donors.gate0`, exact witness requested in `lean-0bd0278678b4`) -/

def paramGate0 (z : ℕ) : ℕ := 39530616965008 + 106993205379072 * z
def callerGate0 (z : ℕ) : ℕ := rawCaller (paramGate0 z)
def helperGate0 (z : ℕ) : ℕ := rawHelper (paramGate0 z)

theorem callerGate0_chart (z : ℕ) :
    callerGate0 z = 93264426483076703026 + 252428641478023053312 * z := by
  unfold callerGate0 rawCaller paramGate0; ring

theorem helperGate0_chart (z : ℕ) :
    helperGate0 z = 8299532093037465394 + 22463437455746924544 * z := by
  unfold helperGate0 rawHelper paramGate0; ring

theorem helperGate0_direct (z : ℕ) : Row314DirectSupport.Donors (helperGate0 z) := by
  have heq : helperGate0 z = 31129325362 + 19327352832 * (429418976 + 1162261467 * z) := by
    rw [helperGate0_chart]; ring
  rw [heq]
  exact Row314DirectSupport.Donors.gate0 _

theorem gate0_paid_raise (E : ℕ → Prop) (L z : ℕ) :
    let h := 4127 + 8192 * paramGate0 z
    callerGate0 z = 82 + 288 * h ∧
    Floor LowDonors (callerGate0 z) ∧
    Row314MiddleFootprints.Explicit h ∧
    Live (helperGate0 z) ∧
    ((helperGate0 z - 82) / 288) % 32768 ≠ 20871 ∧
    Row314MiddleRaise.weight E L (helperGate0 z) = helperGate0 z ∧
    Row314MiddleRaise.weight E L (helperGate0 z) < Row314MiddleRaise.weight E L (callerGate0 z) ∧
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h :=
  direct_rail_paid (s0 := 39530616965008) (sStep := 106993205379072)
    (aTag := 5492530) (aSeed := 3395378)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
    helperGate0_direct E L z

theorem gate0_paid_middle (L z : ℕ) :
    Row314CommonRank.Paid (Row314MiddleFootprints.weight L) (4127 + 8192 * paramGate0 z) :=
  (gate0_paid_raise Row314MiddleFootprints.Allowed L z).2.2.2.2.2.2.2

/-! ## Additional Direct Witnesses (`gate1`, `gate3`, `gate4`, `gate10`, `gate12`) & `gate5` Upgrade -/

def paramGate1 (z : ℕ) : ℕ := 67052509338544 + 106993205379072 * z
def paramGate3 (z : ℕ) : ℕ := 80091775653424 + 427972821516288 * z
def paramGate4 (z : ℕ) : ℕ := 345819962416048 + 855945643032576 * z
def paramGate10 (z : ℕ) : ℕ := 741402262772656 + 855945643032576 * z
def paramGate12 (z : ℕ) : ℕ := 146022159046192 + 427972821516288 * z

theorem gate1_paid_raise (E : ℕ → Prop) (L z : ℕ) :
    let h := 4127 + 8192 * paramGate1 z
    Row314MiddleFootprints.Explicit h ∧
    Row314MiddleRaise.weight E L (rawHelper (paramGate1 z)) = rawHelper (paramGate1 z) ∧
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h := by
  have hdir : ∀ w, Row314DirectSupport.Donors (rawHelper (paramGate1 w)) := fun w => by
    have heq : rawHelper (paramGate1 w) = 102956847922 + 57982058496 * (242795939 + 387420489 * w) := by
      unfold rawHelper paramGate1; ring
    rw [heq]; exact Row314DirectSupport.Donors.gate1 _
  have h := direct_rail_paid (s0 := 67052509338544) (sStep := 106993205379072)
    (aTag := 6607666) (aSeed := 3461938)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) hdir E L z
  exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem gate3_paid_raise (E : ℕ → Prop) (L z : ℕ) :
    let h := 4127 + 8192 * paramGate3 z
    Row314MiddleFootprints.Explicit h ∧
    Row314MiddleRaise.weight E L (rawHelper (paramGate3 z)) = rawHelper (paramGate3 z) ∧
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h := by
  have hdir : ∀ w, Row314DirectSupport.Donors (rawHelper (paramGate3 w)) := fun w => by
    have heq : rawHelper (paramGate3 w) = 132185465650 + 77309411328 * (217508167 + 1162261467 * w) := by
      unfold rawHelper paramGate3; ring
    rw [heq]; exact Row314DirectSupport.Donors.gate3 _
  have h := direct_rail_paid (s0 := 80091775653424) (sStep := 427972821516288)
    (aTag := 8266546) (aSeed := 1975090)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) hdir E L z
  exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem gate4_paid_raise (E : ℕ → Prop) (L z : ℕ) :
    let h := 4127 + 8192 * paramGate4 z
    Row314MiddleFootprints.Explicit h ∧
    Row314MiddleRaise.weight E L (rawHelper (paramGate4 z)) = rawHelper (paramGate4 z) ∧
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h := by
  have hdir : ∀ w, Row314DirectSupport.Donors (rawHelper (paramGate4 w)) := fun w => by
    have heq : rawHelper (paramGate4 w) = 810292663090 + 463856467968 * (156525988 + 387420489 * w) := by
      unfold rawHelper paramGate4; ring
    rw [heq]; exact Row314DirectSupport.Donors.gate4 _
  have h := direct_rail_paid (s0 := 345819962416048) (sStep := 855945643032576)
    (aTag := 6607666) (aSeed := 3461938)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) hdir E L z
  exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem gate5_paid_raise (E : ℕ → Prop) (L z : ℕ) :
    let h := 4127 + 8192 * Kept4127CurrentTransfer.parameter z
    Row314MiddleFootprints.Explicit h ∧
    Row314MiddleRaise.weight E L (Kept4127CurrentTransfer.helper z) = Kept4127CurrentTransfer.helper z ∧
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h := by
  have hdir : ∀ w, Row314DirectSupport.Donors (rawHelper (Kept4127CurrentTransfer.parameter w)) := fun w => by
    have heq : rawHelper (Kept4127CurrentTransfer.parameter w) =
        14296163122 + 9663676416 * (1118073860 + 1162261467 * w) := by
      unfold rawHelper Kept4127CurrentTransfer.parameter; ring
    rw [heq]; exact Row314DirectSupport.Donors.gate5 _
  have h := direct_rail_paid (s0 := 51462734370352) (sStep := 53496602689536)
    (aTag := 8266546) (aSeed := 1975090)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) hdir E L z
  exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem gate10_paid_raise (E : ℕ → Prop) (L z : ℕ) :
    let h := 4127 + 8192 * paramGate10 z
    Row314MiddleFootprints.Explicit h ∧
    Row314MiddleRaise.weight E L (rawHelper (paramGate10 z)) = rawHelper (paramGate10 z) ∧
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h := by
  have hdir : ∀ w, Row314DirectSupport.Donors (rawHelper (paramGate10 w)) := fun w => by
    have heq : rawHelper (paramGate10 w) = 833508135730 + 463856467968 * (335575545 + 387420489 * w) := by
      unfold rawHelper paramGate10; ring
    rw [heq]; exact Row314DirectSupport.Donors.gate10 _
  have h := direct_rail_paid (s0 := 741402262772656) (sStep := 855945643032576)
    (aTag := 6607666) (aSeed := 3461938)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) hdir E L z
  exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem gate12_paid_raise (E : ℕ → Prop) (L z : ℕ) :
    let h := 4127 + 8192 * paramGate12 z
    Row314MiddleFootprints.Explicit h ∧
    Row314MiddleRaise.weight E L (rawHelper (paramGate12 z)) = rawHelper (paramGate12 z) ∧
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h := by
  have hdir : ∀ w, Row314DirectSupport.Donors (rawHelper (paramGate12 w)) := fun w => by
    have heq : rawHelper (paramGate12 w) = 136054711090 + 77309411328 * (396557724 + 1162261467 * w) := by
      unfold rawHelper paramGate12; ring
    rw [heq]; exact Row314DirectSupport.Donors.gate12 _
  have h := direct_rail_paid (s0 := 146022159046192) (sStep := 427972821516288)
    (aTag := 8266546) (aSeed := 4072242)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) hdir E L z
  exact ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

#print axioms direct_rail_paid
#print axioms callerGate0_chart
#print axioms helperGate0_chart
#print axioms helperGate0_direct
#print axioms gate0_paid_raise
#print axioms gate0_paid_middle
#print axioms gate1_paid_raise
#print axioms gate3_paid_raise
#print axioms gate4_paid_raise
#print axioms gate5_paid_raise
#print axioms gate10_paid_raise
#print axioms gate12_paid_raise

end CollatzConjecture.Kept4127CurrentTransferDirectRails
