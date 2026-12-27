import Collatz.Community.Ledger.ThreeRow314OwnHeightTwoLeavesB

/-! # Row 314 own height 2: a one-step K-lift rank paying all of it

`ThreeRow314OwnHeightTwoRank.W` K-lifts `ThreeRow314OwnHeightThreeRank.W` on `H314own2` (exact own
height 2 on row 314, `B = 946 + 1152 * t`). Every such cofactor is paid by the 330 leaves of
`ThreeRow314OwnHeightTwoLeavesA` / `ThreeRow314OwnHeightTwoLeavesB`. `residue_agreement_iff_remaining`
lowers the row 314 own clause from `2^3` to `2^2`; the row 224 and row 303 callbacks are as in
`ThreeRow314OwnHeightThreeRank`.
-/

namespace CollatzConjecture.ThreeRow314OwnHeightTwoRank
open TriplingNineStackedThree
open ThreeHeightFourNineRank (Nine)
open ThreeCompanionSevenRank (Cheap7 K)
open ThreeHeightSixGateCertificates (Height6 value)
open ThreeRow224HeightSixCertificates (H224six)
open ThreeRow314OwnHeightFiveCertificates (H314own5)
open ThreeRow314OwnHeightFourCertificates (H314own4)
open ThreeRow314OwnHeightThreeCertificates (H314own3)
open ThreeRow314OwnHeightTwoCertificates (H314own2 leaves covers covers_all leaf_valid)
open private full prior_below cheap7_imp_cheap w_cheap7_le
  from Collatz.Community.Ledger.ThreeCompanionSevenRank
open private earlier_floor from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private cap_bound3 off_price3 own4_ge_comp from Collatz.Community.Ledger.ThreeRow314OwnHeightThreeRank
open private full_mark full_nine full314_of_ns nine_full_mark nine_full314 nine_prior_below
  from Collatz.Community.Ledger.ThreeAllRowsDropRank
open private all_prior_below nc_mark nc_nine nc_seed from Collatz.Community.Ledger.ThreeDeepDropRank
open private nine_paid from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 original_below selected_paid from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private seed_paid from Collatz.Community.Ledger.ThreeSharedEndpointRank

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

private instance height6Decidable5 (b : ℕ) : Decidable (Height6 b) := by
  unfold Height6
  infer_instance

private instance h224sixDecidable5 (b : ℕ) : Decidable (H224six b) := by
  unfold H224six
  infer_instance

private instance h314own5Decidable (b : ℕ) : Decidable (H314own5 b) := by
  unfold H314own5
  infer_instance

private instance h314own4Decidable (b : ℕ) : Decidable (H314own4 b) := by
  unfold H314own4
  infer_instance

private instance h314own3Decidable (b : ℕ) : Decidable (H314own3 b) := by
  unfold H314own3
  infer_instance

private instance h314own2Decidable (b : ℕ) : Decidable (H314own2 b) := by
  unfold H314own2
  infer_instance

/-- One-step K-lift of `ThreeRow314OwnHeightThreeRank.W` on `H314own2` (row 314 own height 2). -/
def W (b : ℕ) : ℕ :=
  if Cheap7 b ∧ ¬ Height6 b ∧ ¬ H224six b ∧ ¬ H314own5 b ∧ ¬ H314own4 b ∧ ¬ H314own3 b ∧
      ¬ H314own2 b then
    ThreeRow314OwnHeightThreeRank.W b
  else K * ThreeRow314OwnHeightThreeRank.W b

private theorem raised {b : ℕ}
    (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b ∨ H314own5 b ∨ H314own4 b ∨ H314own3 b ∨
      H314own2 b) :
    W b = K * ThreeRow314OwnHeightThreeRank.W b := by
  apply ite_eq_right
  intro stay
  rcases scope with bad | yes | yes | yes | yes | yes | yes
  · exact bad stay.1
  · exact stay.2.1 yes
  · exact stay.2.2.1 yes
  · exact stay.2.2.2.1 yes
  · exact stay.2.2.2.2.1 yes
  · exact stay.2.2.2.2.2.1 yes
  · exact stay.2.2.2.2.2.2 yes

private theorem bound (b : ℕ) : W b ≤ K * ThreeRow314OwnHeightThreeRank.W b := by
  unfold W
  split
  · exact Nat.le_mul_of_pos_left _ (by decide)
  · exact le_rfl

theorem earlier_below {P : ℕ → Prop} {b : ℕ}
    (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b ∨ H314own5 b ∨ H314own4 b ∨ H314own3 b ∨
      H314own2 b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeRow314OwnHeightThreeRank.W P b := by
  intro c pos unit lt
  apply below c pos unit
  rw [raised scope]
  exact (bound c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < K))

/-- From `W` down to `ThreeCompanionSevenRank.W`, for a cofactor outside `Cheap7`. -/
private theorem outside_below {P : ℕ → Prop} {b : ℕ} (outside : ¬ Cheap7 b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeCompanionSevenRank.W P b :=
  ThreeHeightSixRank.earlier_below (Or.inl outside)
    (ThreeRow224HeightSixRank.earlier_below (Or.inl outside)
      (ThreeRow314OwnHeightFiveRank.earlier_below (Or.inl outside)
        (ThreeRow314OwnHeightFourRank.earlier_below (Or.inl outside)
          (ThreeRow314OwnHeightThreeRank.earlier_below (Or.inl outside)
            (earlier_below (Or.inl outside) below)))))

/-- From `W` down to `ThreeRow314OwnHeightThreeRank.W`, on a scope shared by both lifts. -/
private theorem to_three {P : ℕ → Prop} {b : ℕ}
    (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b ∨ H314own5 b ∨ H314own4 b ∨ H314own3 b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeRow314OwnHeightThreeRank.W P b :=
  earlier_below (scope.imp_right (·.imp_right (·.imp_right (·.imp_right (·.imp_right Or.inl)))))
    below

/-- From `W` down to `ThreeRow314OwnHeightFourRank.W`. -/
private theorem to_four {P : ℕ → Prop} {b : ℕ}
    (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b ∨ H314own5 b ∨ H314own4 b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeRow314OwnHeightFourRank.W P b :=
  ThreeRow314OwnHeightThreeRank.earlier_below
    (scope.imp_right (·.imp_right (·.imp_right (·.imp_right Or.inl))))
    (to_three (scope.imp_right (·.imp_right (·.imp_right (·.imp_right Or.inl)))) below)

/-- From `W` down to `ThreeRow314OwnHeightFiveRank.W`. -/
private theorem to_five {P : ℕ → Prop} {b : ℕ}
    (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b ∨ H314own5 b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeRow314OwnHeightFiveRank.W P b :=
  ThreeRow314OwnHeightFourRank.earlier_below
    (scope.imp_right (·.imp_right (·.imp_right Or.inl)))
    (to_four (scope.imp_right (·.imp_right (·.imp_right Or.inl))) below)

/-- From `W` down to `ThreeRow224HeightSixRank.W`. -/
private theorem to_224 {P : ℕ → Prop} {b : ℕ}
    (scope : ¬ Cheap7 b ∨ Height6 b ∨ H224six b)
    (below : TriplingAgreementBelowWith W P b) :
    TriplingAgreementBelowWith ThreeRow224HeightSixRank.W P b :=
  ThreeRow314OwnHeightFiveRank.earlier_below
    (scope.imp_right (·.imp_right Or.inl))
    (to_five (scope.imp_right (·.imp_right Or.inl)) below)

private abbrev cap2 : ℕ :=
  K * (K * (K * (K * (K * (K * 221464253713733114084818657377881155357234379651943905422706614710235088513393768792064)))))

private theorem cap_bound2 (b : ℕ) : W b ≤ cap2 * rank b := by
  exact (bound b).trans ((Nat.mul_le_mul_left K (cap_bound3 b)).trans_eq (Nat.mul_assoc ..).symm)

private theorem off_price2 (b : ℕ) (off : ¬ Bottom b) : W b = cap2 * rank b := by
  have no : ¬ Cheap7 b := by
    rintro (⟨row, _⟩ | ⟨row, _, _, _⟩ | ⟨row, _, _, _⟩)
    · exact off (Or.inl row)
    · exact off (Or.inr (Or.inl row))
    · exact off (Or.inr (Or.inr row))
  rw [raised (Or.inl no), off_price3 b off]
  exact (Nat.mul_assoc ..).symm

private theorem own3_ge_comp (b : ℕ) :
    ThreeCompanionSevenRank.W b ≤ ThreeRow314OwnHeightThreeRank.W b := by
  refine (own4_ge_comp b).trans ?_
  unfold ThreeRow314OwnHeightThreeRank.W
  split
  · exact le_rfl
  · exact Nat.le_mul_of_pos_left _ (by decide)

private theorem new_receipt {b c : ℕ} (hb : Bottom b) (pos : 0 < b) (height : H314own2 b)
    (cheap : Cheap7 c) (no6 : ¬ Height6 c) (no224 : ¬ H224six c) (no5 : ¬ H314own5 c)
    (no4 : ¬ H314own4 c) (no3 : ¬ H314own3 c) (no2 : ¬ H314own2 c) (size : c ≤ 2 ^ 34 * b) : W c < W b := by
  have fixed : W c = ThreeCompanionSevenRank.W c := by
    unfold W
    rw [ite_eq_left ⟨cheap, no6, no224, no5, no4, no3, no2⟩]
    unfold ThreeRow314OwnHeightThreeRank.W
    rw [ite_eq_left ⟨cheap, no6, no224, no5, no4, no3⟩]
    unfold ThreeRow314OwnHeightFourRank.W
    rw [ite_eq_left ⟨cheap, no6, no224, no5, no4⟩]
    unfold ThreeRow314OwnHeightFiveRank.W
    rw [ite_eq_left ⟨cheap, no6, no224, no5⟩]
    unfold ThreeRow224HeightSixRank.W
    rw [ite_eq_left ⟨cheap, no6, no224⟩]
    unfold ThreeHeightSixRank.W
    exact ite_eq_left ⟨cheap, no6⟩
  have big : 81 * K * b ≤ W b := by
    rw [raised (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr height)))))),
      show 81 * K * b = K * (81 * b) by ring]
    exact Nat.mul_le_mul_left _ ((earlier_floor b hb).trans (own3_ge_comp b))
  have factor : (2102928824402888884224 : ℕ) * 2 ^ 34 < 81 * K := by decide +kernel
  calc
    W c = ThreeCompanionSevenRank.W c := fixed
    _ ≤ 2102928824402888884224 * c := w_cheap7_le c cheap
    _ ≤ 2102928824402888884224 * (2 ^ 34 * b) := Nat.mul_le_mul_left _ size
    _ = (2102928824402888884224 * 2 ^ 34) * b := (Nat.mul_assoc ..).symm
    _ < 81 * K * b := Nat.mul_lt_mul_of_pos_right factor pos
    _ ≤ W b := big

/-- Every cofactor of row 314 own height 2 (`B = 946 + 1152 * t`) is paid at `W`. -/
theorem h314own2_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (946 + 1152 * t)) :
    P (946 + 1152 * t) ↔ P (9 * (946 + 1152 * t) - 1) := by
  obtain ⟨l, mem, hmod⟩ := List.any_eq_true.mp (covers_all t)
  have eqMod : t % l.period = l.seed := of_decide_eq_true hmod
  have tEq : t = l.seed + l.period * (t / l.period) := by
    have hdiv := Nat.mod_add_div t l.period
    rw [eqMod] at hdiv
    exact hdiv.symm
  have bEq : 946 + 1152 * t =
      value (ThreeRow314OwnHeightTwoCertificates.Leaf.source2 l) (t / l.period) := by
    unfold value ThreeRow314OwnHeightTwoCertificates.Leaf.source2; dsimp only
    conv_lhs => rw [tEq]
    ring
  have hH : H314own2 (946 + 1152 * t) := by
    have hquot : (946 + 1152 * t) / 288 = 3 + 4 * t := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hquot]
      refine ⟨133 + 162 * t, ?_⟩
      change 46 + 162 * (3 + 4 * t) = 4 * (133 + 162 * t)
      omega
    · rw [hquot]
      rintro ⟨u, hu⟩
      change 46 + 162 * (3 + 4 * t) = 8 * u at hu
      omega
  have hbot : Bottom (946 + 1152 * t) := Or.inr (Or.inr (by omega))
  rw [bEq] at below ⊢
  apply ThreeRow314OwnHeightTwoCertificates.Leaf.sound2 inv (leaf_valid mem).1 (t / l.period)
  intro n cheap no224 no6 no5 no4 no3 no2 npos n9 nle
  apply below n npos n9
  rw [← bEq] at nle ⊢
  exact new_receipt hbot (by omega) hH cheap no6 no224 no5 no4 no3 no2 nle

/-- Global residue agreement at `W` reduces to three remaining callbacks: row 224 without exact
height 6 (all of it paid by `ThreeRow224HeightSixFullRank`), row 303 unchanged, and row 314 with
the own clause lowered from `2^3` to `2^2`. -/
theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2 ^ 8 ∣ 56 + 72 * k →
        ¬ (2 ^ 6 ∣ 56 + 72 * k ∧ ¬ 2 ^ 7 ∣ 56 + 72 * k) →
        TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2 ^ 6 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ Nine (91 + 144 * i) →
        TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ, ¬ ((2 ^ 2 ∣ 46 + 162 * h) ∨ (2 ^ 7 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
        TriplingAgreementBelowWith W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ _ => all _ (by omega) (by omega),
      fun i _ _ _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨row224, row303, row314⟩ n positive unit
  apply agreement_of_rank_change inv (W := W) (M := cap2) (by decide +kernel)
    (fun c _ _ => cap_bound2 c) (fun b _ _ off => off_price2 b off) ?_ positive unit
  intro b _ _ _ bottom below
  rcases bottom with row | row | row
  · obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
    by_cases high : 2 ^ 8 ∣ 56 + 72 * k
    · have outside : ¬ Cheap7 (244 + 288 * k) := by
        rintro (⟨_, lo⟩ | ⟨bad, _, _, _⟩ | ⟨bad, _, _, _⟩)
        · apply lo
          simpa only [show (244 + 288 * k) / 288 = k by omega] using high
        · omega
        · omega
      obtain ⟨m, e⟩ := high
      exact ThreeDeepDropRank.q224_from8 inv k 8 m le_rfl e
        (prior_below (full _ outside) (outside_below outside below))
    · by_cases h6 : 2 ^ 6 ∣ 56 + 72 * k ∧ ¬ 2 ^ 7 ∣ 56 + 72 * k
      · obtain ⟨⟨u, hu⟩, h7⟩ := h6
        change 56 + 72 * k = 64 * u at hu
        have not128 : ¬ (56 + 72 * k) % 128 = 0 := fun z => h7 (Nat.dvd_of_mod_eq_zero z)
        obtain ⟨t, ht⟩ : ∃ t, k = 9 + 16 * t := ⟨k / 16, by omega⟩
        have hH : H224six (244 + 288 * k) := by
          have hquot : (244 + 288 * k) / 288 = k := by omega
          refine ⟨by omega, ?_, ?_⟩
          · rw [hquot]; exact ⟨u, hu⟩
          · rw [hquot]; exact h7
        have lower := to_224 (Or.inr (Or.inr hH)) below
        have hb : 244 + 288 * k = 2836 + 4608 * t := by rw [ht]; ring
        rw [hb] at lower ⊢
        exact ThreeRow224HeightSixFullRank.h224six_all_paid inv t lower
      · exact row224 k high h6 below
  · obtain ⟨i, rfl⟩ : ∃ i, b = 91 + 144 * i := ⟨b / 144, by omega⟩
    by_cases top : 2 ^ 7 ∣ 272 + 432 * i
    · have outside : ¬ Cheap7 (91 + 144 * i) := by
        rintro (⟨bad, _⟩ | ⟨_, lo, _, _⟩ | ⟨bad, _, _, _⟩)
        · omega
        · apply lo
          simpa only [show 3 * (91 + 144 * i) - 1 = 272 + 432 * i by omega] using top
        · omega
      obtain ⟨m, e⟩ := top
      exact ThreeDeepShiftRank.q303_from7 inv i 7 m le_rfl e
        (prior_below (full _ outside) (outside_below outside below))
    · by_cases mid : 2 ^ 6 ∣ 272 + 432 * i
      · have shape : 3 * (91 + 144 * i) - 1 = 272 + 432 * i := by omega
        have h6 : Height6 (91 + 144 * i) := ⟨by omega, by rwa [shape], by rwa [shape]⟩
        exact ThreeHeightSixRank.height6_paid inv h6
          (ThreeRow224HeightSixRank.earlier_below (Or.inr (Or.inl h6))
            (to_224 (Or.inr (Or.inl h6)) below))
      · by_cases mark : i % 576 = 76
        · have outside := fun hc => nc_mark i mark (cheap7_imp_cheap _ hc)
          have bd := prior_below (full _ outside) (outside_below outside below)
          have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_mark i mark)) bd
          have b9 := all_prior_below (full_mark i mark) ba
          have bt := nine_prior_below (nine_full_mark i mark) b9
          obtain ⟨u, hu⟩ : ∃ u, i = 76 + 576 * u := ⟨i / 576, by omega⟩
          have hb : 91 + 144 * i = 11035 + 82944 * u := by omega
          rw [hb] at bt ⊢
          exact selected_paid inv u bt
        · by_cases nine : Nine (91 + 144 * i)
          · have outside := fun hc => nc_nine i nine (cheap7_imp_cheap _ hc)
            have bd := prior_below (full _ outside) (outside_below outside below)
            have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_nine i nine)) bd
            have b9 := all_prior_below (full_nine i nine) ba
            exact nine_paid inv _ nine b9
          · exact row303 i mid mark nine below
  · obtain ⟨h, rfl⟩ : ∃ h, b = 82 + 288 * h := ⟨b / 288, by omega⟩
    have cursor : (82 + 288 * h) / 288 = h := by omega
    by_cases own : 2 ^ 6 ∣ 46 + 162 * h
    · have outside : ¬ Cheap7 (82 + 288 * h) := by
        rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, lo, _, _⟩)
        · omega
        · omega
        · exact lo (by rwa [cursor])
      obtain ⟨m, e⟩ := own
      exact ThreeDeepShiftRank.q314_from6 inv h 6 m le_rfl e
        (prior_below (full _ outside) (outside_below outside below))
    · have not64 : ¬ (46 + 162 * h) % 64 = 0 := fun z => own (Nat.dvd_of_mod_eq_zero z)
      by_cases own5 : 2 ^ 5 ∣ 46 + 162 * h
      · obtain ⟨u, hu⟩ := own5
        have hmod : h % 32 = 9 := by
          change 46 + 162 * h = 32 * u at hu
          omega
        obtain ⟨t, ht⟩ : ∃ t, h = 9 + 32 * t := ⟨h / 32, by omega⟩
        have hb : 82 + 288 * h = 2674 + 9216 * t := by rw [ht]; ring
        have hH : H314own5 (2674 + 9216 * t) := by
          have hquot : (2674 + 9216 * t) / 288 = 9 + 32 * t := by omega
          refine ⟨by omega, ?_, ?_⟩
          · rw [hquot]
            refine ⟨47 + 162 * t, ?_⟩
            change 46 + 162 * (9 + 32 * t) = 32 * (47 + 162 * t)
            omega
          · rw [hquot]
            rintro ⟨v, hv⟩
            change 46 + 162 * (9 + 32 * t) = 64 * v at hv
            omega
        rw [hb] at below ⊢
        exact ThreeRow314OwnHeightFiveRank.h314own5_paid inv t
          (to_five (Or.inr (Or.inr (Or.inr hH))) below)
      · by_cases own4 : 2 ^ 4 ∣ 46 + 162 * h
        · obtain ⟨u, hu⟩ := own4
          have not32 : ¬ (46 + 162 * h) % 32 = 0 := fun z => own5 (Nat.dvd_of_mod_eq_zero z)
          have hmod : h % 16 = 1 := by
            change 46 + 162 * h = 16 * u at hu
            omega
          obtain ⟨t, ht⟩ : ∃ t, h = 1 + 16 * t := ⟨h / 16, by omega⟩
          have hb : 82 + 288 * h = 370 + 4608 * t := by rw [ht]; ring
          have hH : H314own4 (370 + 4608 * t) := by
            have hquot : (370 + 4608 * t) / 288 = 1 + 16 * t := by omega
            refine ⟨by omega, ?_, ?_⟩
            · rw [hquot]
              refine ⟨13 + 162 * t, ?_⟩
              change 46 + 162 * (1 + 16 * t) = 16 * (13 + 162 * t)
              omega
            · rw [hquot]
              rintro ⟨v, hv⟩
              change 46 + 162 * (1 + 16 * t) = 32 * v at hv
              omega
          rw [hb] at below ⊢
          exact ThreeRow314OwnHeightFourRank.h314own4_paid inv t
            (to_four (Or.inr (Or.inr (Or.inr (Or.inr hH)))) below)
        · by_cases own3 : 2 ^ 3 ∣ 46 + 162 * h
          · obtain ⟨u, hu⟩ := own3
            have not16 : ¬ (46 + 162 * h) % 16 = 0 := fun z => own4 (Nat.dvd_of_mod_eq_zero z)
            have hmod : h % 8 = 5 := by
              change 46 + 162 * h = 8 * u at hu
              omega
            obtain ⟨t, ht⟩ : ∃ t, h = 5 + 8 * t := ⟨h / 8, by omega⟩
            have hb : 82 + 288 * h = 1522 + 2304 * t := by rw [ht]; ring
            have hH : H314own3 (1522 + 2304 * t) := by
              have hquot : (1522 + 2304 * t) / 288 = 5 + 8 * t := by omega
              refine ⟨by omega, ?_, ?_⟩
              · rw [hquot]
                refine ⟨107 + 162 * t, ?_⟩
                change 46 + 162 * (5 + 8 * t) = 8 * (107 + 162 * t)
                omega
              · rw [hquot]
                rintro ⟨v, hv⟩
                change 46 + 162 * (5 + 8 * t) = 16 * v at hv
                omega
            rw [hb] at below ⊢
            exact ThreeRow314OwnHeightThreeRank.h314own3_paid inv t
              (to_three (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hH))))) below)
          · by_cases own2 : 2 ^ 2 ∣ 46 + 162 * h
            · obtain ⟨u, hu⟩ := own2
              have not8 : ¬ (46 + 162 * h) % 8 = 0 := fun z => own3 (Nat.dvd_of_mod_eq_zero z)
              have hmod : h % 4 = 3 := by
                change 46 + 162 * h = 4 * u at hu
                omega
              obtain ⟨t, ht⟩ : ∃ t, h = 3 + 4 * t := ⟨h / 4, by omega⟩
              have hb : 82 + 288 * h = 946 + 1152 * t := by rw [ht]; ring
              rw [hb] at below ⊢
              exact h314own2_paid inv t below
            · by_cases comp : 2 ^ 7 ∣ 56 + 216 * h
              · have outside : ¬ Cheap7 (82 + 288 * h) := by
                  rintro (⟨bad, _⟩ | ⟨bad, _, _, _⟩ | ⟨_, _, lo, _⟩)
                  · omega
                  · omega
                  · exact lo (by rwa [cursor])
                obtain ⟨m, e⟩ := comp
                exact ThreeCompanionSevenRank.companion_from7 inv h 7 m le_rfl e
                  (outside_below outside below)
              · by_cases seed : ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧
                    (3 ^ (g + 8) * w) % 32 = 19
                · rcases seed with ⟨g, w, e, phase⟩
                  have notSeed : (82 + 288 * h) % 9437184 ≠ 6010930 := by
                    have div : 256 ∣ 4 ^ (g + 11) := by
                      have d := Nat.pow_dvd_pow (4 : ℕ) (by omega : 4 ≤ g + 11)
                      norm_num at d
                      exact d
                    obtain ⟨z, hz⟩ := div
                    rw [hz, Nat.mul_assoc] at e
                    omega
                  have outside := fun hc => nc_seed h g w e (cheap7_imp_cheap _ hc)
                  have bd := prior_below (full _ outside) (outside_below outside below)
                  have ba := ThreeDeepShiftRank.prior_below (ThreeDeepShiftRank.full _ (nc_seed h g w e)) bd
                  have b9 := all_prior_below (full314_of_ns h notSeed) ba
                  have bt := nine_prior_below (nine_full314 h notSeed) b9
                  have bs := original_below (scale314 h) bt
                  exact seed_paid inv h g w e phase bs
                · exact row314 h (fun bad => bad.elim own2 (fun rest => rest.elim comp seed)) below

#print axioms earlier_below
#print axioms h314own2_paid
#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeRow314OwnHeightTwoRank
