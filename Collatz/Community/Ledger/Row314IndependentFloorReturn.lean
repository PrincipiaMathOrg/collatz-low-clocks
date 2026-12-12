import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314IndependentFloorReturn

open Row314CommonRank (parent Guard Paid)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000

private noncomputable abbrev fee := Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade

def hB (v : ℕ) := 183660595287795575 + 346266997912240128*v
def hC (v : ℕ) := 646410852143111 + 1218719480020992*v
def B : Form := ⟨52894251442885125682,99724895398725156864⟩
def C : Form := ⟨186166325417216050,350991210246045696⟩

private theorem B_address (v : ℕ) : value B v = parent (hB v) := by
  simp only [B, value, parent, hB]
  omega

private theorem C_address (v : ℕ) : value C v = parent (hC v) := by
  simp only [C, value, parent, hC]
  omega

private theorem source_donor (v : ℕ) : LowDonors (value B v) := by
  let r : Row314FootInterior.Receipt := ⟨⟨⟨252655199794,92876046336⟩,19,false⟩,none⟩
  refine Or.inr (Or.inl ⟨_, Row314JointInterior.PathData.b41472_29874Path, r,
    by simp [Row314JointInterior.b41472_29874, r], ?_⟩)
  simp only [B, value, r]
  omega

private theorem receiver_donor (v : ℕ) : LowDonors (value C v) := by
  let r : Row314FootInterior.Receipt := ⟨⟨⟨463603762,301989888⟩,25,false⟩,none⟩
  refine Or.inr (Or.inl ⟨_, Row314JointInterior.PathData.b41472_22194Path, r,
    by simp [Row314JointInterior.b41472_22194, r], ?_⟩)
  simp only [C, value, r]
  omega

private theorem fee_of_floor {b : ℕ} (five : b % 2304 = 2098)
    (ordinary : b % 9437184 ≠ 6010930) (hit : LowDonors b) :
    fee b = 1 := by
  have good : ¬Row314OwnThreeFourFive.Raised b := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade b = 1
  rw [Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]
  exact Row314StratifiedPrice.of_A grade five good hit

theorem source_fee (v : ℕ) : fee (value B v) = 1 :=
  fee_of_floor (by simp only [B, value]; omega) (by simp only [B, value]; omega) (source_donor v)

theorem receiver_fee (v : ℕ) : fee (value C v) = 1 :=
  fee_of_floor (by simp only [C, value]; omega) (by simp only [C, value]; omega) (receiver_donor v)

private theorem live {h : ℕ} (phase : h % 16 = 7) : Live (parent h) := by
  refine ⟨Or.inr (Or.inr ⟨h, rfl, ?_⟩), Or.inr (by unfold parent; omega)⟩
  change Guard h
  rintro (own | comp | ⟨g,w,eq,_⟩)
  · change (64 : ℕ) ∣ 46+162*h at own
    omega
  · change (128 : ℕ) ∣ 56+216*h at comp
    omega
  · obtain ⟨k,hk⟩ : (4 : ℕ)^4 ∣ 4^(g+11) := pow_dvd_pow 4 (by omega)
    change 4^(g+11) = 256*k at hk
    rw [hk, Nat.mul_assoc] at eq
    unfold Row314SeedContraction.parent at eq
    omega

theorem returns (v : ℕ) :
    shortcutStep^[24] (value B v) = value C v ∧
    shortcutStep^[24] (9*value B v-1) = 9*value C v-1 := by
  constructor
  · have eq : endpoint B 24 = C := by decide +kernel
    rw [endpoint_value B 24 v (by decide +kernel), eq]
  · have eq : endpoint (upper B) 24 = upper C := by decide +kernel
    rw [← upper_value B v (by decide +kernel), ← upper_value C v (by decide +kernel),
      endpoint_value (upper B) 24 v (by decide +kernel), eq]

theorem paid {L : ℕ} (v : ℕ) : Paid (Row314TwoFamilyIndependentFootprints.weight L) (hB v) := by
  have cLive : Live (value C v) := by
    rw [C_address]
    exact live (by unfold hC; omega)
  have bLive : Live (value B v) := by
    rw [B_address]
    exact live (by unfold hB; omega)
  have smaller : Row314TwoFamilyIndependentFootprints.weight L (value C v) < Row314TwoFamilyIndependentFootprints.weight L (value B v) := by
    change ThreeRow314Price.weight L fee _ (value C v) <
      ThreeRow314Price.weight L fee _ (value B v)
    rw [ThreeRow314Price.at_open314 cLive (by simp only [C, value]; omega),
      ThreeRow314Price.at_open314 bLive (by simp only [B, value]; omega),
      source_fee, receiver_fee]
    simp only [B, C, value]
    omega
  refine Or.inr (Or.inr (Or.inl ⟨value C v,
    by simp only [C, value]; omega, by simp only [C, value]; omega, ?_, ?_, ?_⟩))
  · rw [← B_address]
    exact smaller
  · rw [← B_address]
    exact ⟨24,0,(returns v).1⟩
  · rw [← B_address]
    exact ⟨24,0,(returns v).2⟩

set_option maxHeartbeats 0 in
private theorem caller_unchecked (v : ℕ) : ¬Checked (hB v) := by
  intro hit
  rcases hit with ⟨t,e⟩ | ⟨t,e⟩ | middle | ⟨t,e,(direct | more) | virtual⟩
  · unfold hB at e
    repeat' first | cases e | omega
  · unfold hB at e
    repeat' first | cases e | omega
  · rcases middle with a|a|a
    · unfold Row314JointInterior.Part0 hB at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part1 hB at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part2 hB at a
      omega
  · cases direct <;> unfold hB at e <;> omega
  · cases more <;> unfold hB at e <;> omega
  · cases virtual <;> unfold hB at e <;> omega

theorem caller_explicit (v : ℕ) : Row314TwoFamilyIndependentFootprints.Explicit (hB v) := by
  refine ⟨Or.inr ⟨by unfold hB; omega, ?_⟩,
    by unfold hB; omega, ?_, caller_unchecked v⟩
  · change Row314StratifiedPrice.Keep LowDonors Donors (parent (hB v))
    rw [← B_address]
    exact (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr
      (Or.inl (Or.inl (source_donor v)))
  · rintro ⟨t,e⟩
    unfold hB at e
    rcases e with e|e|e|e|e|e <;> omega

theorem out_of_residual {L : ℕ} (v : ℕ) :
    ¬(Row314TwoFamilyIndependentFootprints.Explicit (hB v) ∧ ¬Paid (Row314TwoFamilyIndependentFootprints.weight L) (hB v)) :=
  fun hit => hit.2 (paid v)

#print axioms paid
#print axioms caller_explicit
#print axioms out_of_residual
end CollatzConjecture.Row314IndependentFloorReturn
