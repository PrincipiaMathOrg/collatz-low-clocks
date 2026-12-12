import Collatz.Community.Ledger.Row314MiddleFull19

/-! Own-one helper certificates for the Middle-Kept classes of crossed cells 32 (classes A, B, C, D) and 15 (classes B, D); one namespace per class, generated from exact search output and replayed independently. -/


namespace CollatzConjecture.Row314MiddleFull32B
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314MiddleFull19 (live_one wlt joint_helper_fee joint_caller_fee buyX buyP)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The cell-32 caller on its Middle-Kept class `q = 1704207603 + 3486784401 k`. -/
def b (k : ℕ) : ℕ := 269826635010338242509106 + 552061438912436417593344*k

theorem b_eq (k : ℕ) : b k = Original54Crossed.B 32 (1704207603 + 3486784401*k) := by
  show _ = 117780056455474 + 158329674399744*(1704207603 + 3486784401*k)
  unfold b; ring

theorem five (k : ℕ) : b k % 2304 = 2098 := by unfold b; omega

theorem not_raised (k : ℕ) : ¬Row314OwnThreeFourFive.Raised (b k) := by
  rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [← b_eq]; exact five k)

theorem live_b (k : ℕ) : ThreeRow224Price.Live (b k) := by
  have : b k = 2098 + 2304*(b k/2304) := by have := five k; omega
  rw [this]; exact Original54CrossedRank.h2live _

/-- Both weights: a Shield own-one helper with the size test is strictly cheaper than the caller. -/
theorem cheaper (L k : ℕ) {d : ℕ} (one : d%576=82) (sh : Shield d)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k))
    (size : 1073741824 * d < 36893488147419103232 * b k) :
    Row314MiddleFootprints.weight L d < Row314MiddleFootprints.weight L (b k) ∧
    Row314ShieldFloor.joint L d < Row314ShieldFloor.joint L (b k) := by
  have fv := five k
  constructor
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sh)
      (Row314MiddleCrossed2533.caller_fee fv (not_raised k) nf) size
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (joint_helper_fee one sh) (joint_caller_fee fv (not_raised k) nf) size

namespace H0
/-- Helper on the class `k = 0 + 1 n`. -/
def d (n : ℕ) : ℕ := 1568310359660913725025746015890 + 3208740581827705672538529988608*n
theorem b_form (n : ℕ) : b (0 + 1*n) = 269826635010338242509106 + 552061438912436417593344*n := by unfold b; ring
private theorem pairs :
    pair 21 72 (9*269826635010338242509106-1) 1568310359660913725025746015890 (9*552061438912436417593344) 3208740581827705672538529988608 ∧
    pair 44 95 269826635010338242509106 (9*1568310359660913725025746015890-1) 552061438912436417593344 (9*3208740581827705672538529988608) := by decide +kernel
theorem contacts (n : ℕ) :
    shortcutStep^[21] (9*b (0 + 1*n)-1) = shortcutStep^[72] (d n) ∧
    shortcutStep^[44] (b (0 + 1*n)) = shortcutStep^[95] (9*d n-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*n)-1=(9*a-1)+(9*c)*n := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  rw [b_form]; unfold d
  rw [e 269826635010338242509106 552061438912436417593344 (by norm_num), e 1568310359660913725025746015890 3208740581827705672538529988608 (by norm_num)]
  exact ⟨lift pairs.1 n, lift pairs.2 n⟩
theorem one (n : ℕ) : d n % 576 = 82 := by unfold d; omega
theorem size (n : ℕ) : 1073741824 * d n < 36893488147419103232 * b (0 + 1*n) := by rw [b_form]; unfold d; omega

section s0
def srcs0 (u : ℕ) : ℕ := 372167399802345737481695587762 + 761449181039191873463733190656*u
private theorem gate_mems0 : (Row314FootRank.b2187_492[17]'(by decide)) ∈ Row314FootRank.b2187_492 := List.getElem_mem _
private theorem gate_forms0 : (Row314FootRank.b2187_492[17]'(by decide)).form = ⟨52024978,42467328⟩ := by decide +kernel
private theorem ticket_mems0 : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 := List.getElem_mem _
private theorem ticket_forms0 : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by decide +kernel
theorem src_cheaps0 (u : ℕ) : CheapSix (srcs0 u) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcs0; omega, _, .breplace243_119, _, ticket_mems0, 280435745655461619798971 + 573767527668661893464064*u, ?_⟩
  rw [ticket_forms0]; unfold srcs0 value; ring
theorem edges0 (u : ℕ) : Row314CarrySix.Edge (srcs0 u) (d (0 + 1*u)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨12345778,10077696⟩, _, .b2187_492, _, gate_mems0, 36929810127468196845954 + 75557863725914323419136*u, ?_, ?_⟩
  · unfold srcs0 value; ring
  · rw [gate_forms0]; unfold d value; ring
theorem legacys0 (u : ℕ) : Row314RebookCompSix.LegacyH1 (d (0 + 1*u)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of2187_492, by decide +kernel, _, gate_mems0, ?_⟩
  rw [gate_forms0]; unfold d; dsimp only; omega
theorem shields0 (u : ℕ) : Shield (d (0 + 1*u)) :=
  .seed (.seed (Or.inl (legacys0 u))) (Or.inr ⟨srcs0 u, src_cheaps0 u, edges0 u⟩)
end s0

theorem paids0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (0 + 1*u))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (0 + 1*u)) → Q P (b (0 + 1*u))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (0 + 1*u)) → Q P (b (0 + 1*u))) := by
  have ek : (0 + 1*u) = 0 + 1*(0 + 1*u) := by ring
  rw [ek] at nf ⊢
  obtain ⟨cm, cj⟩ := cheaper L _ (one _) (shields0 u) nf (size _)
  obtain ⟨up, low⟩ := contacts (0 + 1*u)
  have dp : 0 < d (0 + 1*u) := by unfold d; omega
  have dr : d (0 + 1*u) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyX inv dp dr cm up low below, fun below => buyX inv dp dr cj up low below⟩
end H0

/-- The covered classes of `k`. -/
def Covered (k : ℕ) : Prop := k % 1 = 0

theorem paid_cov {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ) (hk : Covered k)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k)) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b k) → Q P (b k)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b k) → Q P (b k)) := by
  unfold Covered at hk
  have h := hk
  · obtain ⟨u, rfl⟩ : ∃ u, k = 0 + 1*u := ⟨k/1, by omega⟩
    exact H0.paids0 inv L u nf

#print axioms paid_cov
end CollatzConjecture.Row314MiddleFull32B


namespace CollatzConjecture.Row314MiddleFull32C
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314MiddleFull19 (live_one wlt joint_helper_fee joint_caller_fee buyX buyP)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The cell-32 caller on its Middle-Kept class `q = 2091628092 + 3486784401 k`. -/
def b (k : ℕ) : ℕ := 331166794889497844463922 + 552061438912436417593344*k

theorem b_eq (k : ℕ) : b k = Original54Crossed.B 32 (2091628092 + 3486784401*k) := by
  show _ = 117780056455474 + 158329674399744*(2091628092 + 3486784401*k)
  unfold b; ring

theorem five (k : ℕ) : b k % 2304 = 2098 := by unfold b; omega

theorem not_raised (k : ℕ) : ¬Row314OwnThreeFourFive.Raised (b k) := by
  rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [← b_eq]; exact five k)

theorem live_b (k : ℕ) : ThreeRow224Price.Live (b k) := by
  have : b k = 2098 + 2304*(b k/2304) := by have := five k; omega
  rw [this]; exact Original54CrossedRank.h2live _

/-- Both weights: a Shield own-one helper with the size test is strictly cheaper than the caller. -/
theorem cheaper (L k : ℕ) {d : ℕ} (one : d%576=82) (sh : Shield d)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k))
    (size : 1073741824 * d < 36893488147419103232 * b k) :
    Row314MiddleFootprints.weight L d < Row314MiddleFootprints.weight L (b k) ∧
    Row314ShieldFloor.joint L d < Row314ShieldFloor.joint L (b k) := by
  have fv := five k
  constructor
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sh)
      (Row314MiddleCrossed2533.caller_fee fv (not_raised k) nf) size
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (joint_helper_fee one sh) (joint_caller_fee fv (not_raised k) nf) size

namespace H0
/-- Helper on the class `k = 0 + 1 n`. -/
def d (n : ℕ) : ℕ := 4186602444035133243590482 + 6979147079584381377970176*n
theorem b_form (n : ℕ) : b (0 + 1*n) = 331166794889497844463922 + 552061438912436417593344*n := by unfold b; ring
private theorem pairs :
    pair 44 54 331166794889497844463922 4186602444035133243590482 552061438912436417593344 6979147079584381377970176 ∧
    pair 38 48 (9*331166794889497844463922-1) (9*4186602444035133243590482-1) (9*552061438912436417593344) (9*6979147079584381377970176) := by decide +kernel
theorem contacts (n : ℕ) :
    shortcutStep^[44] (b (0 + 1*n)) = shortcutStep^[54] (d n) ∧
    shortcutStep^[38] (9*b (0 + 1*n)-1) = shortcutStep^[48] (9*d n-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*n)-1=(9*a-1)+(9*c)*n := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  rw [b_form]
  refine ⟨lift pairs.1 n, ?_⟩
  unfold d
  rw [e 331166794889497844463922 552061438912436417593344 (by norm_num), e 4186602444035133243590482 6979147079584381377970176 (by norm_num)]
  exact lift pairs.2 n
theorem one (n : ℕ) : d n % 576 = 82 := by unfold d; omega
theorem size (n : ℕ) : 1073741824 * d n < 36893488147419103232 * b (0 + 1*n) := by rw [b_form]; unfold d; omega

section s0
def srcs0 (u : ℕ) : ℕ := 2804169375345034162 + 4674604471815241728*u
private theorem gate_mems0 : (Row314FootRank.b59049_52017[10]'(by decide)) ∈ Row314FootRank.b59049_52017 := List.getElem_mem _
private theorem gate_forms0 : (Row314FootRank.b59049_52017[10]'(by decide)).form = ⟨1170342791808850,406239826673664⟩ := by decide +kernel
private theorem ticket_mems0 : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 := List.getElem_mem _
private theorem ticket_forms0 : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by decide +kernel
theorem src_cheaps0 (u : ℕ) : CheapSix (srcs0 u) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcs0; omega, _, .breplace729_547, _, ticket_mems0, 1584749221996 + 2641807540224*u, ?_⟩
  rw [ticket_forms0]; unfold srcs0 value; ring
theorem edges0 (u : ℕ) : Row314CarrySix.Edge (srcs0 u) (d (0 + 1*u)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨783890866,272097792⟩, _, .b59049_52017, _, gate_mems0, 10305741013 + 17179869184*u, ?_, ?_⟩
  · unfold srcs0 value; ring
  · rw [gate_forms0]; unfold d value; ring
theorem legacys0 (u : ℕ) : Row314RebookCompSix.LegacyH1 (d (0 + 1*u)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of59049_52017, by decide +kernel, _, gate_mems0, ?_⟩
  rw [gate_forms0]; unfold d; dsimp only; omega
theorem shields0 (u : ℕ) : Shield (d (0 + 1*u)) :=
  .seed (.seed (Or.inl (legacys0 u))) (Or.inr ⟨srcs0 u, src_cheaps0 u, edges0 u⟩)
end s0

theorem paids0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (0 + 1*u))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (0 + 1*u)) → Q P (b (0 + 1*u))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (0 + 1*u)) → Q P (b (0 + 1*u))) := by
  have ek : (0 + 1*u) = 0 + 1*(0 + 1*u) := by ring
  rw [ek] at nf ⊢
  obtain ⟨cm, cj⟩ := cheaper L _ (one _) (shields0 u) nf (size _)
  obtain ⟨up, low⟩ := contacts (0 + 1*u)
  have dp : 0 < d (0 + 1*u) := by unfold d; omega
  have dr : d (0 + 1*u) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyP inv dp dr cm up low below, fun below => buyP inv dp dr cj up low below⟩
end H0

/-- The covered classes of `k`. -/
def Covered (k : ℕ) : Prop := k % 1 = 0

theorem paid_cov {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ) (hk : Covered k)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k)) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b k) → Q P (b k)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b k) → Q P (b k)) := by
  unfold Covered at hk
  have h := hk
  · obtain ⟨u, rfl⟩ : ∃ u, k = 0 + 1*u := ⟨k/1, by omega⟩
    exact H0.paids0 inv L u nf

#print axioms paid_cov
end CollatzConjecture.Row314MiddleFull32C


namespace CollatzConjecture.Row314MiddleFull32D
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314MiddleFull19 (live_one wlt joint_helper_fee joint_caller_fee buyX buyP)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The cell-32 caller on its Middle-Kept class `q = 2866469070 + 3486784401 k`. -/
def b (k : ℕ) : ℕ := 453847114647817048373554 + 552061438912436417593344*k

theorem b_eq (k : ℕ) : b k = Original54Crossed.B 32 (2866469070 + 3486784401*k) := by
  show _ = 117780056455474 + 158329674399744*(2866469070 + 3486784401*k)
  unfold b; ring

theorem five (k : ℕ) : b k % 2304 = 2098 := by unfold b; omega

theorem not_raised (k : ℕ) : ¬Row314OwnThreeFourFive.Raised (b k) := by
  rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [← b_eq]; exact five k)

theorem live_b (k : ℕ) : ThreeRow224Price.Live (b k) := by
  have : b k = 2098 + 2304*(b k/2304) := by have := five k; omega
  rw [this]; exact Original54CrossedRank.h2live _

/-- Both weights: a Shield own-one helper with the size test is strictly cheaper than the caller. -/
theorem cheaper (L k : ℕ) {d : ℕ} (one : d%576=82) (sh : Shield d)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k))
    (size : 1073741824 * d < 36893488147419103232 * b k) :
    Row314MiddleFootprints.weight L d < Row314MiddleFootprints.weight L (b k) ∧
    Row314ShieldFloor.joint L d < Row314ShieldFloor.joint L (b k) := by
  have fv := five k
  constructor
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sh)
      (Row314MiddleCrossed2533.caller_fee fv (not_raised k) nf) size
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (joint_helper_fee one sh) (joint_caller_fee fv (not_raised k) nf) size

namespace H0
/-- Helper on the class `k = 0 + 1 n`. -/
def d (n : ℕ) : ℕ := 5737524017276106883139410 + 6979147079584381377970176*n
theorem b_form (n : ℕ) : b (0 + 1*n) = 453847114647817048373554 + 552061438912436417593344*n := by unfold b; ring
private theorem pairs :
    pair 44 54 453847114647817048373554 5737524017276106883139410 552061438912436417593344 6979147079584381377970176 ∧
    pair 38 48 (9*453847114647817048373554-1) (9*5737524017276106883139410-1) (9*552061438912436417593344) (9*6979147079584381377970176) := by decide +kernel
theorem contacts (n : ℕ) :
    shortcutStep^[44] (b (0 + 1*n)) = shortcutStep^[54] (d n) ∧
    shortcutStep^[38] (9*b (0 + 1*n)-1) = shortcutStep^[48] (9*d n-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*n)-1=(9*a-1)+(9*c)*n := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  rw [b_form]
  refine ⟨lift pairs.1 n, ?_⟩
  unfold d
  rw [e 453847114647817048373554 552061438912436417593344 (by norm_num), e 5737524017276106883139410 6979147079584381377970176 (by norm_num)]
  exact lift pairs.2 n
theorem one (n : ℕ) : d n % 576 = 82 := by unfold d; omega
theorem size (n : ℕ) : 1073741824 * d n < 36893488147419103232 * b (0 + 1*n) := by rw [b_form]; unfold d; omega

section s0
def srcs0 (u : ℕ) : ℕ := 3842970369081754546 + 4674604471815241728*u
private theorem gate_mems0 : (Row314FootRank.b59049_25773[10]'(by decide)) ∈ Row314FootRank.b59049_25773 := List.getElem_mem _
private theorem gate_forms0 : (Row314FootRank.b59049_25773[10]'(by decide)).form = ⟨989791757731666,406239826673664⟩ := by decide +kernel
private theorem ticket_mems0 : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 := List.getElem_mem _
private theorem ticket_forms0 : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by decide +kernel
theorem src_cheaps0 (u : ℕ) : CheapSix (srcs0 u) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcs0; omega, _, .breplace729_547, _, ticket_mems0, 2171817564268 + 2641807540224*u, ?_⟩
  rw [ticket_forms0]; unfold srcs0 value; ring
theorem edges0 (u : ℕ) : Row314CarrySix.Edge (srcs0 u) (d (0 + 1*u)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨662958514,272097792⟩, _, .b59049_25773, _, gate_mems0, 14123489721 + 17179869184*u, ?_, ?_⟩
  · unfold srcs0 value; ring
  · rw [gate_forms0]; unfold d value; ring
theorem legacys0 (u : ℕ) : Row314RebookCompSix.LegacyH1 (d (0 + 1*u)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of59049_25773, by decide +kernel, _, gate_mems0, ?_⟩
  rw [gate_forms0]; unfold d; dsimp only; omega
theorem shields0 (u : ℕ) : Shield (d (0 + 1*u)) :=
  .seed (.seed (Or.inl (legacys0 u))) (Or.inr ⟨srcs0 u, src_cheaps0 u, edges0 u⟩)
end s0

theorem paids0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (0 + 1*u))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (0 + 1*u)) → Q P (b (0 + 1*u))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (0 + 1*u)) → Q P (b (0 + 1*u))) := by
  have ek : (0 + 1*u) = 0 + 1*(0 + 1*u) := by ring
  rw [ek] at nf ⊢
  obtain ⟨cm, cj⟩ := cheaper L _ (one _) (shields0 u) nf (size _)
  obtain ⟨up, low⟩ := contacts (0 + 1*u)
  have dp : 0 < d (0 + 1*u) := by unfold d; omega
  have dr : d (0 + 1*u) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyP inv dp dr cm up low below, fun below => buyP inv dp dr cj up low below⟩
end H0

/-- The covered classes of `k`. -/
def Covered (k : ℕ) : Prop := k % 1 = 0

theorem paid_cov {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ) (hk : Covered k)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k)) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b k) → Q P (b k)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b k) → Q P (b k)) := by
  unfold Covered at hk
  have h := hk
  · obtain ⟨u, rfl⟩ : ∃ u, k = 0 + 1*u := ⟨k/1, by omega⟩
    exact H0.paids0 inv L u nf

#print axioms paid_cov
end CollatzConjecture.Row314MiddleFull32D


namespace CollatzConjecture.Row314MiddleFull15D
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314MiddleFull19 (live_one wlt joint_helper_fee joint_caller_fee buyX buyP)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The cell-15 caller on its Middle-Kept class `q = 818507403149 + 892616806656 k`. -/
def b (k : ℕ) : ℕ := 30897619875544324402 + 33695156183620386816*k

theorem b_eq (k : ℕ) : b k = Original54Crossed.B 15 (818507403149 + 892616806656*k) := by
  show _ = 27154738 + 37748736*(818507403149 + 892616806656*k)
  unfold b; ring

theorem five (k : ℕ) : b k % 2304 = 2098 := by unfold b; omega

theorem not_raised (k : ℕ) : ¬Row314OwnThreeFourFive.Raised (b k) := by
  rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [← b_eq]; exact five k)

theorem live_b (k : ℕ) : ThreeRow224Price.Live (b k) := by
  have : b k = 2098 + 2304*(b k/2304) := by have := five k; omega
  rw [this]; exact Original54CrossedRank.h2live _

/-- Both weights: a Shield own-one helper with the size test is strictly cheaper than the caller. -/
theorem cheaper (L k : ℕ) {d : ℕ} (one : d%576=82) (sh : Shield d)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k))
    (size : 1073741824 * d < 36893488147419103232 * b k) :
    Row314MiddleFootprints.weight L d < Row314MiddleFootprints.weight L (b k) ∧
    Row314ShieldFloor.joint L d < Row314ShieldFloor.joint L (b k) := by
  have fv := five k
  constructor
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sh)
      (Row314MiddleCrossed2533.caller_fee fv (not_raised k) nf) size
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (joint_helper_fee one sh) (joint_caller_fee fv (not_raised k) nf) size

namespace H0
/-- Helper on the class `k = 0 + 1 n`. -/
def d (n : ℕ) : ℕ := 159631905337454961697492882 + 174085318024506601157689344*n
theorem b_form (n : ℕ) : b (0 + 1*n) = 30897619875544324402 + 33695156183620386816*n := by unfold b; ring
private theorem pairs :
    pair 0 54 30897619875544324402 159631905337454961697492882 33695156183620386816 174085318024506601157689344 ∧
    pair 0 54 (9*30897619875544324402-1) (9*159631905337454961697492882-1) (9*33695156183620386816) (9*174085318024506601157689344) := by decide +kernel
theorem contacts (n : ℕ) :
    shortcutStep^[0] (b (0 + 1*n)) = shortcutStep^[54] (d n) ∧
    shortcutStep^[0] (9*b (0 + 1*n)-1) = shortcutStep^[54] (9*d n-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*n)-1=(9*a-1)+(9*c)*n := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  rw [b_form]
  refine ⟨lift pairs.1 n, ?_⟩
  unfold d
  rw [e 30897619875544324402 33695156183620386816 (by norm_num), e 159631905337454961697492882 174085318024506601157689344 (by norm_num)]
  exact lift pairs.2 n
theorem one (n : ℕ) : d n % 576 = 82 := by unfold d; omega
theorem size (n : ℕ) : 1073741824 * d n < 36893488147419103232 * b (0 + 1*n) := by rw [b_form]; unfold d; omega

section s0
def srcs0 (u : ℕ) : ℕ := 37881399411134331730948018 + 41311261992143656329412608*u
private theorem gate_mems0 : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 := List.getElem_mem _
private theorem gate_forms0 : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by decide +kernel
private theorem ticket_mems0 : (Row314IndependentOwnOne.replace729_578[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_578 := List.getElem_mem _
private theorem ticket_forms0 : (Row314IndependentOwnOne.replace729_578[0]'(by decide)).gate.form = ⟨541487026,301989888⟩ := by decide +kernel
theorem src_cheaps0 (u : ℕ) : CheapSix (srcs0 u) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcs0; omega, _, .breplace729_578, _, ticket_mems0, 125439297527519634 + 136796838681378816*u, ?_⟩
  rw [ticket_forms0]; unfold srcs0 value; ring
theorem edges0 (u : ℕ) : Row314CarrySix.Edge (srcs0 u) (d (0 + 1*u)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate_mems0, 33830410710961015848 + 36893488147419103232*u, ?_, ?_⟩
  · unfold srcs0 value; ring
  · rw [gate_forms0]; unfold d value; ring
theorem legacys0 (u : ℕ) : Row314RebookCompSix.LegacyH1 (d (0 + 1*u)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_27, by decide +kernel, _, gate_mems0, ?_⟩
  rw [gate_forms0]; unfold d; dsimp only; omega
theorem shields0 (u : ℕ) : Shield (d (0 + 1*u)) :=
  .seed (.seed (Or.inl (legacys0 u))) (Or.inr ⟨srcs0 u, src_cheaps0 u, edges0 u⟩)
end s0

theorem paids0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (0 + 1*u))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (0 + 1*u)) → Q P (b (0 + 1*u))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (0 + 1*u)) → Q P (b (0 + 1*u))) := by
  have ek : (0 + 1*u) = 0 + 1*(0 + 1*u) := by ring
  rw [ek] at nf ⊢
  obtain ⟨cm, cj⟩ := cheaper L _ (one _) (shields0 u) nf (size _)
  obtain ⟨up, low⟩ := contacts (0 + 1*u)
  have dp : 0 < d (0 + 1*u) := by unfold d; omega
  have dr : d (0 + 1*u) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyP inv dp dr cm up low below, fun below => buyP inv dp dr cj up low below⟩
end H0

/-- The covered classes of `k`. -/
def Covered (k : ℕ) : Prop := k % 1 = 0

theorem paid_cov {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ) (hk : Covered k)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k)) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b k) → Q P (b k)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b k) → Q P (b k)) := by
  unfold Covered at hk
  have h := hk
  · obtain ⟨u, rfl⟩ : ∃ u, k = 0 + 1*u := ⟨k/1, by omega⟩
    exact H0.paids0 inv L u nf

#print axioms paid_cov
end CollatzConjecture.Row314MiddleFull15D


namespace CollatzConjecture.Row314MiddleFull15B
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314MiddleFull19 (live_one wlt joint_helper_fee joint_caller_fee buyX buyP)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The cell-15 caller on its Middle-Kept class `q = 223429532045 + 892616806656 k`. -/
def b (k : ℕ) : ℕ := 8434182419797399858 + 33695156183620386816*k

theorem b_eq (k : ℕ) : b k = Original54Crossed.B 15 (223429532045 + 892616806656*k) := by
  show _ = 27154738 + 37748736*(223429532045 + 892616806656*k)
  unfold b; ring

theorem five (k : ℕ) : b k % 2304 = 2098 := by unfold b; omega

theorem not_raised (k : ℕ) : ¬Row314OwnThreeFourFive.Raised (b k) := by
  rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [← b_eq]; exact five k)

theorem live_b (k : ℕ) : ThreeRow224Price.Live (b k) := by
  have : b k = 2098 + 2304*(b k/2304) := by have := five k; omega
  rw [this]; exact Original54CrossedRank.h2live _

/-- Both weights: a Shield own-one helper with the size test is strictly cheaper than the caller. -/
theorem cheaper (L k : ℕ) {d : ℕ} (one : d%576=82) (sh : Shield d)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k))
    (size : 1073741824 * d < 36893488147419103232 * b k) :
    Row314MiddleFootprints.weight L d < Row314MiddleFootprints.weight L (b k) ∧
    Row314ShieldFloor.joint L d < Row314ShieldFloor.joint L (b k) := by
  have fv := five k
  constructor
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sh)
      (Row314MiddleCrossed2533.caller_fee fv (not_raised k) nf) size
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (joint_helper_fee one sh) (joint_caller_fee fv (not_raised k) nf) size

namespace H0
/-- Helper on the class `k = 0 + 3 n`. -/
def d (n : ℕ) : ℕ := 7262504442408426820445458 + 87042659012253300578844672*n
theorem b_form (n : ℕ) : b (0 + 3*n) = 8434182419797399858 + 101085468550861160448*n := by unfold b; ring
private theorem pairs :
    pair 10 63 (9*8434182419797399858-1) 7262504442408426820445458 (9*101085468550861160448) 87042659012253300578844672 ∧
    pair 7 60 8434182419797399858 (9*7262504442408426820445458-1) 101085468550861160448 (9*87042659012253300578844672) := by decide +kernel
theorem contacts (n : ℕ) :
    shortcutStep^[10] (9*b (0 + 3*n)-1) = shortcutStep^[63] (d n) ∧
    shortcutStep^[7] (b (0 + 3*n)) = shortcutStep^[60] (9*d n-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*n)-1=(9*a-1)+(9*c)*n := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  rw [b_form]; unfold d
  rw [e 8434182419797399858 101085468550861160448 (by norm_num), e 7262504442408426820445458 87042659012253300578844672 (by norm_num)]
  exact ⟨lift pairs.1 n, lift pairs.2 n⟩
theorem one (n : ℕ) : d n % 576 = 82 := by unfold d; omega
theorem size (n : ℕ) : 1073741824 * d n < 36893488147419103232 * b (0 + 3*n) := by rw [b_form]; unfold d; omega

section s0
def srcs0 (u : ℕ) : ℕ := 6893705388692373895969714 + 82622523984287312658825216*u
private theorem gate_mems0 : (Row314FootRank.b243_22[0]'(by decide)) ∈ Row314FootRank.b243_22 := List.getElem_mem _
private theorem gate_forms0 : (Row314FootRank.b243_22[0]'(by decide)).form = ⟨1287442,1179648⟩ := by decide +kernel
private theorem ticket_mems0 : (Row314IndependentOwnOne.replace2187_2059[20]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2059 := List.getElem_mem _
private theorem ticket_forms0 : (Row314IndependentOwnOne.replace2187_2059[20]'(by decide)).gate.form = ⟨42639096754,14495514624⟩ := by decide +kernel
theorem src_cheaps0 (u : ℕ) : CheapSix (srcs0 u) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcs0; omega, _, .breplace2187_2059, _, ticket_mems0, 475575070462040 + 5699868278390784*u, ?_⟩
  rw [ticket_forms0]; unfold srcs0 value; ring
theorem edges0 (u : ℕ) : Row314CarrySix.Edge (srcs0 u) (d (0 + 1*u)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate_mems0, 6156501297343298017 + 73786976294838206464*u, ?_, ?_⟩
  · unfold srcs0 value; ring
  · rw [gate_forms0]; unfold d value; ring
theorem legacys0 (u : ℕ) : Row314RebookCompSix.LegacyH1 (d (0 + 1*u)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_22, by decide +kernel, _, gate_mems0, ?_⟩
  rw [gate_forms0]; unfold d; dsimp only; omega
theorem shields0 (u : ℕ) : Shield (d (0 + 1*u)) :=
  .seed (.seed (Or.inl (legacys0 u))) (Or.inr ⟨srcs0 u, src_cheaps0 u, edges0 u⟩)
end s0

theorem paids0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (0 + 3*u))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (0 + 3*u)) → Q P (b (0 + 3*u))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (0 + 3*u)) → Q P (b (0 + 3*u))) := by
  have ek : (0 + 3*u) = 0 + 3*(0 + 1*u) := by ring
  rw [ek] at nf ⊢
  obtain ⟨cm, cj⟩ := cheaper L _ (one _) (shields0 u) nf (size _)
  obtain ⟨up, low⟩ := contacts (0 + 1*u)
  have dp : 0 < d (0 + 1*u) := by unfold d; omega
  have dr : d (0 + 1*u) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyX inv dp dr cm up low below, fun below => buyX inv dp dr cj up low below⟩
end H0

namespace H1
/-- Helper on the class `k = 0 + 1 n`. -/
def d (n : ℕ) : ℕ := 49021904986256881294526098 + 195845982777569926302400512*n
theorem b_form (n : ℕ) : b (0 + 1*n) = 8434182419797399858 + 33695156183620386816*n := by unfold b; ring
private theorem pairs :
    pair 22 73 (9*8434182419797399858-1) 49021904986256881294526098 (9*33695156183620386816) 195845982777569926302400512 ∧
    pair 24 75 8434182419797399858 (9*49021904986256881294526098-1) 33695156183620386816 (9*195845982777569926302400512) := by decide +kernel
theorem contacts (n : ℕ) :
    shortcutStep^[22] (9*b (0 + 1*n)-1) = shortcutStep^[73] (d n) ∧
    shortcutStep^[24] (b (0 + 1*n)) = shortcutStep^[75] (9*d n-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*n)-1=(9*a-1)+(9*c)*n := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  rw [b_form]; unfold d
  rw [e 8434182419797399858 33695156183620386816 (by norm_num), e 49021904986256881294526098 195845982777569926302400512 (by norm_num)]
  exact ⟨lift pairs.1 n, lift pairs.2 n⟩
theorem one (n : ℕ) : d n % 576 = 82 := by unfold d; omega
theorem size (n : ℕ) : 1073741824 * d n < 36893488147419103232 * b (0 + 1*n) := by rw [b_form]; unfold d; omega

section s0
def srcs0 (u : ℕ) : ℕ := 247901552179535662818371506 + 330490095937149250635300864*u
private theorem gate_mems0 : (Row314FootRank.b243_217[0]'(by decide)) ∈ Row314FootRank.b243_217 := List.getElem_mem _
private theorem gate_forms0 : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002,1990656⟩ := by decide +kernel
private theorem ticket_mems0 : (Row314JointOwnOne.tickets729_123[1]'(by decide)) ∈ Row314JointOwnOne.tickets729_123 := List.getElem_mem _
private theorem ticket_forms0 : (Row314JointOwnOne.tickets729_123[1]'(by decide)).gate.form = ⟨5361215410,4586471424⟩ := by decide +kernel
theorem src_cheaps0 (u : ℕ) : CheapSix (srcs0 u) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcs0; omega, _, .btickets729_123, _, ticket_mems0, 54050604323472104 + 72057594037927936*u, ?_⟩
  rw [ticket_forms0]; unfold srcs0 value; ring
theorem edges0 (u : ℕ) : Row314CarrySix.Edge (srcs0 u) (d (2 + 3*u)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨2120626,1119744⟩, _, .b243_217, _, gate_mems0, 221391275308941742770 + 295147905179352825856*u, ?_, ?_⟩
  · unfold srcs0 value; ring
  · rw [gate_forms0]; unfold d value; ring
theorem legacys0 (u : ℕ) : Row314RebookCompSix.LegacyH1 (d (2 + 3*u)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_217, by decide +kernel, _, gate_mems0, ?_⟩
  rw [gate_forms0]; unfold d; dsimp only; omega
theorem shields0 (u : ℕ) : Shield (d (2 + 3*u)) :=
  .seed (.seed (Or.inl (legacys0 u))) (Or.inr ⟨srcs0 u, src_cheaps0 u, edges0 u⟩)
end s0

theorem paids0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (2 + 3*u))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (2 + 3*u)) → Q P (b (2 + 3*u))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (2 + 3*u)) → Q P (b (2 + 3*u))) := by
  have ek : (2 + 3*u) = 0 + 1*(2 + 3*u) := by ring
  rw [ek] at nf ⊢
  obtain ⟨cm, cj⟩ := cheaper L _ (one _) (shields0 u) nf (size _)
  obtain ⟨up, low⟩ := contacts (2 + 3*u)
  have dp : 0 < d (2 + 3*u) := by unfold d; omega
  have dr : d (2 + 3*u) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyX inv dp dr cm up low below, fun below => buyX inv dp dr cj up low below⟩
end H1

/-- The covered classes of `k`. -/
def Covered (k : ℕ) : Prop := k % 3 = 0 ∨ k % 3 = 2

theorem paid_cov {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ) (hk : Covered k)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k)) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b k) → Q P (b k)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b k) → Q P (b k)) := by
  unfold Covered at hk
  rcases hk with h | hk
  · obtain ⟨u, rfl⟩ : ∃ u, k = 0 + 3*u := ⟨k/3, by omega⟩
    exact H0.paids0 inv L u nf
  have h := hk
  · obtain ⟨u, rfl⟩ : ∃ u, k = 2 + 3*u := ⟨k/3, by omega⟩
    exact H1.paids0 inv L u nf

#print axioms paid_cov
end CollatzConjecture.Row314MiddleFull15B


namespace CollatzConjecture.Row314MiddleFull32A
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314MiddleFull19 (live_one wlt joint_helper_fee joint_caller_fee buyX buyP)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The cell-32 caller on its Middle-Kept class `q = 48768888 + 129140163 k`. -/
def b (k : ℕ) : ℕ := 7721562275657638820146 + 20446719959719867318272*k

theorem b_eq (k : ℕ) : b k = Original54Crossed.B 32 (48768888 + 129140163*k) := by
  show _ = 117780056455474 + 158329674399744*(48768888 + 129140163*k)
  unfold b; ring

theorem five (k : ℕ) : b k % 2304 = 2098 := by unfold b; omega

theorem not_raised (k : ℕ) : ¬Row314OwnThreeFourFive.Raised (b k) := by
  rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [← b_eq]; exact five k)

theorem live_b (k : ℕ) : ThreeRow224Price.Live (b k) := by
  have : b k = 2098 + 2304*(b k/2304) := by have := five k; omega
  rw [this]; exact Original54CrossedRank.h2live _

/-- Both weights: a Shield own-one helper with the size test is strictly cheaper than the caller. -/
theorem cheaper (L k : ℕ) {d : ℕ} (one : d%576=82) (sh : Shield d)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k))
    (size : 1073741824 * d < 36893488147419103232 * b k) :
    Row314MiddleFootprints.weight L d < Row314MiddleFootprints.weight L (b k) ∧
    Row314ShieldFloor.joint L d < Row314ShieldFloor.joint L (b k) := by
  have fv := five k
  constructor
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sh)
      (Row314MiddleCrossed2533.caller_fee fv (not_raised k) nf) size
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (b k)
    exact wlt (live_b k) (by omega) (live_one one) (by omega)
      (joint_helper_fee one sh) (joint_caller_fee fv (not_raised k) nf) size

namespace H0
/-- Helper on the class `k = 0 + 1 n`. -/
def d (n : ℕ) : ℕ := 788905385539779931673017042 + 2089023816294079213892272128*n
theorem b_form (n : ℕ) : b (0 + 1*n) = 7721562275657638820146 + 20446719959719867318272*n := by unfold b; ring
private theorem pairs :
    pair 28 70 (9*7721562275657638820146-1) 788905385539779931673017042 (9*20446719959719867318272) 2089023816294079213892272128 ∧
    pair 44 86 7721562275657638820146 (9*788905385539779931673017042-1) 20446719959719867318272 (9*2089023816294079213892272128) := by decide +kernel
theorem contacts (n : ℕ) :
    shortcutStep^[28] (9*b (0 + 1*n)-1) = shortcutStep^[70] (d n) ∧
    shortcutStep^[44] (b (0 + 1*n)) = shortcutStep^[86] (9*d n-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*n)-1=(9*a-1)+(9*c)*n := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  rw [b_form]; unfold d
  rw [e 7721562275657638820146 20446719959719867318272 (by norm_num), e 788905385539779931673017042 2089023816294079213892272128 (by norm_num)]
  exact ⟨lift pairs.1 n, lift pairs.2 n⟩
theorem one (n : ℕ) : d n % 576 = 82 := by unfold d; omega
theorem size (n : ℕ) : 1073741824 * d n < 36893488147419103232 * b (0 + 1*n) := by rw [b_form]; unfold d; omega

section s0
def srcs0 (u : ℕ) : ℕ := 9429449870352257979282714034 + 11897643453737373022870831104*u
private theorem gate_mems0 : (Row314FootRank.b2187_492[15]'(by decide)) ∈ Row314FootRank.b2187_492 := List.getElem_mem _
private theorem gate_forms0 : (Row314FootRank.b2187_492[15]'(by decide)).form = ⟨6503122,5308416⟩ := by decide +kernel
private theorem ticket_mems0 : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 := List.getElem_mem _
private theorem ticket_forms0 : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by decide +kernel
theorem src_cheaps0 (u : ℕ) : CheapSix (srcs0 u) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold srcs0; omega, _, .breplace243_119, _, ticket_mems0, 7105283286277682818589 + 8965117619822842085376*u, ?_⟩
  rw [ticket_forms0]; unfold srcs0 value; ring
theorem edges0 (u : ℕ) : Row314CarrySix.Edge (srcs0 u) (d (2 + 3*u)) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨12345778,10077696⟩, _, .b2187_492, _, gate_mems0, 935675165271135185986 + 1180591620717411303424*u, ?_, ?_⟩
  · unfold srcs0 value; ring
  · rw [gate_forms0]; unfold d value; ring
theorem legacys0 (u : ℕ) : Row314RebookCompSix.LegacyH1 (d (2 + 3*u)) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of2187_492, by decide +kernel, _, gate_mems0, ?_⟩
  rw [gate_forms0]; unfold d; dsimp only; omega
theorem shields0 (u : ℕ) : Shield (d (2 + 3*u)) :=
  .seed (.seed (Or.inl (legacys0 u))) (Or.inr ⟨srcs0 u, src_cheaps0 u, edges0 u⟩)
end s0

theorem paids0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b (2 + 3*u))) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (2 + 3*u)) → Q P (b (2 + 3*u))) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b (2 + 3*u)) → Q P (b (2 + 3*u))) := by
  have ek : (2 + 3*u) = 0 + 1*(2 + 3*u) := by ring
  rw [ek] at nf ⊢
  obtain ⟨cm, cj⟩ := cheaper L _ (one _) (shields0 u) nf (size _)
  obtain ⟨up, low⟩ := contacts (2 + 3*u)
  have dp : 0 < d (2 + 3*u) := by unfold d; omega
  have dr : d (2 + 3*u) % 9 = 1 := by unfold d; omega
  exact ⟨fun below => buyX inv dp dr cm up low below, fun below => buyX inv dp dr cj up low below⟩
end H0

/-- The covered classes of `k`. -/
def Covered (k : ℕ) : Prop := k % 3 = 2

theorem paid_cov {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ) (hk : Covered k)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (b k)) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b k) → Q P (b k)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b k) → Q P (b k)) := by
  unfold Covered at hk
  have h := hk
  · obtain ⟨u, rfl⟩ : ∃ u, k = 2 + 3*u := ⟨k/3, by omega⟩
    exact H0.paids0 inv L u nf

#print axioms paid_cov
end CollatzConjecture.Row314MiddleFull32A
