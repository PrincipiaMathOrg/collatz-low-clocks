import Collatz.Ledger.TriplingClockThirtyDeep
import Collatz.Ledger.TriplingClockTwentyNineAffine
import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 15000
set_option maxHeartbeats 2200000

def TriplingClockTwentyFiveReverseEntryProtected (c : ℕ) : Prop :=
  (c % 4 ≠ 1 ∨ (3 * c + 1) % 512 = 128) ∧
    c % 8192 ≠ 2031 ∧ c % 262144 ≠ 194543 ∧ c % 1099511627776 ≠ 0 ∧
    c % 1099511627776 ≠ 1099511627775 ∧ c % 1099511627776 ≠ 1099511627768 ∧
    c % 1099511627776 ≠ 1099511627759

private theorem clock25EvenAvoids {c m r : ℕ} (hc : c % 2 = 0) (hdiv : 2 ∣ m) (hr : r % 2 = 1) :
    c % m ≠ r := by
  intro he
  have h := Nat.mod_mod_of_dvd c hdiv
  rw [he, hc, hr] at h
  contradiction

theorem triplingClockTwentyFiveReverseEntry_protectedEven {c : ℕ} (hc : Even c)
    (hzero : c % 1099511627776 ≠ 0) (height : c % 1099511627776 ≠ 1099511627768) :
    TriplingClockTwentyFiveReverseEntryProtected c := by
  have h := Nat.even_iff.mp hc
  exact ⟨Or.inl (clock25EvenAvoids h (by decide) (by decide)),
    clock25EvenAvoids h (by decide) (by decide), clock25EvenAvoids h (by decide) (by decide),
    hzero, clock25EvenAvoids h (by decide) (by decide), height,
    clock25EvenAvoids h (by decide) (by decide)⟩

theorem triplingClockTwentyFiveReverseEntry_weight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (hc1 : c % 81 ≠ 1) (hc17 : c % 81 ≠ 64)
    (h : TriplingClockTwentyFiveReverseEntryProtected c) : W c = c := by
  obtain ⟨hFour, h13, h18, hzero, hOne, hEight, hSeventeen⟩ := h
  have h16 : c % 16 ≠ 1 := by
    intro h1
    rcases hFour with h4 | h512
    · have h := Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16)
      rw [h1] at h
      exact h4 h.symm
    · have h := Nat.mod_mod_of_dvd (3 * c + 1) (by decide : 16 ∣ 512)
      rw [h512, Nat.add_mod, Nat.mul_mod 3 c 16, h1] at h
      norm_num at h
  have ht1 : c % 4782969 ≠ 1 := by
    intro h1
    have he := Nat.mod_mod_of_dvd c (by decide : 81 ∣ 4782969)
    rw [h1] at he
    exact hc1 he.symm
  have ht17 : c % 4782969 ≠ 4782952 := by
    intro h17
    have he := Nat.mod_mod_of_dvd c (by decide : 81 ∣ 4782969)
    rw [h17] at he
    exact hc17 he.symm
  have hext : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h13, h16, ht1, ht17, hSeventeen, hEight, hOne, hzero,
      ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hext hFour h18) (by simpa only [hext] using hW.1 c)

private def clock25Phase42R3Budget : EarlySignedAffine := ⟨213050458165348934330, 2626055739156296621016⟩

private def clock25Phase42ReplayClock : List (ℕ × EarlySignedAffine) → ℕ
  | [] => 0
  | (k, _) :: rest => clock25Phase42ReplayClock rest + k

private def clock25Phase42ReplayEnd (a : EarlySignedAffine) : List (ℕ × EarlySignedAffine) → EarlySignedAffine
  | [] => a
  | (_, b) :: rest => clock25Phase42ReplayEnd b rest

private def clock25Phase42ReplayCheck (a : EarlySignedAffine) : List (ℕ × EarlySignedAffine) → Bool
  | [] => true
  | (k, b) :: rest => earlySignedCheck ⟨0, 0⟩ b 0 (k, 0) a [] && clock25Phase42ReplayCheck b rest

private theorem clock25Phase42ReplayIterate {a : EarlySignedAffine} {k : ℕ}
    (hs : 2 ^ k ∣ a.stride) (j : ℕ) :
    shortcutStep^[k] (a.value j) = shortcutStep^[k] a.seed + (shortcutSlope k a.seed * (a.stride / 2 ^ k)) * j := by
  obtain ⟨q, hq⟩ := hs
  rw [EarlySignedAffine.value, hq, mul_assoc, shortcutIterate_add_pow,
    Nat.mul_div_cancel_left _ (by positivity), mul_assoc]

private theorem clock25Phase42Replay (a : EarlySignedAffine) (path : List (ℕ × EarlySignedAffine))
    (h : clock25Phase42ReplayCheck a path = true) (j : ℕ) :
    shortcutStep^[clock25Phase42ReplayClock path] (a.value j) = (clock25Phase42ReplayEnd a path).value j := by
  induction path generalizing a with
  | nil => rfl
  | cons p path ih =>
    rcases p with ⟨k, b⟩
    simp only [clock25Phase42ReplayCheck, Bool.and_eq_true] at h
    obtain ⟨hd, _, hseed, hstride⟩ := of_decide_eq_true (show decide
      (2 ^ k ∣ a.stride ∧ 2 ^ 0 ∣ b.stride ∧ shortcutStep^[k] a.seed = shortcutStep^[0] b.seed ∧
        shortcutSlope k a.seed * (a.stride / 2 ^ k) = shortcutSlope 0 b.seed * (b.stride / 2 ^ 0)) = true from h.1)
    simp only [iterate_zero, id_eq] at hseed
    simp only [shortcutSlope, pow_zero, Nat.div_one, one_mul] at hstride
    have hstep : shortcutStep^[k] (a.value j) = b.value j := by
      rw [clock25Phase42ReplayIterate hd, hseed, hstride, EarlySignedAffine.value]
    simpa only [clock25Phase42ReplayClock, clock25Phase42ReplayEnd, iterate_add_apply, hstep] using ih b h.2

private theorem clock25Phase42ExactJoin (b x y : EarlySignedAffine) (l r : ℕ)
    (hl : 2 ^ l ∣ x.stride) (hr : 2 ^ r ∣ y.stride)
    (h : ∀ j, shortcutStep^[l] (x.value j) = shortcutStep^[r] (y.value j)) :
    earlySignedCheck b y 0 (l, r) x [] = true := by
  have hseed := h 0
  simp only [EarlySignedAffine.value, mul_zero, add_zero] at hseed
  have hstride := h 1
  rw [clock25Phase42ReplayIterate hl, clock25Phase42ReplayIterate hr, hseed, mul_one, mul_one] at hstride
  change decide (_ ∧ _ ∧ _ ∧ _) = true
  exact decide_eq_true ⟨hl, hr, hseed, Nat.add_left_cancel hstride⟩

private theorem clock25Phase42R3Middle (b : EarlySignedAffine) :
    earlySignedCheck b ⟨181833765743216295892, 2241279404955710521344⟩ 0 (9, 63)
      ⟨168336164476325083915, 2074908238345715848704⟩ [] = true := by
  refine clock25Phase42ExactJoin b _ _ 9 63 (by decide) (by decide) (fun j => ?_)
  exact (clock25Phase42Replay ⟨168336164476325083915, 2074908238345715848704⟩
    [(9, ⟨79893921812005850375, 984770902183611232881⟩)] (by decide) j).trans
    (clock25Phase42Replay ⟨181833765743216295892, 2241279404955710521344⟩
      [(16, ⟨163835175069750657023, 2019429131824184426496⟩),
       (16, ⟨107613633288783448371563, 1326443518324400147398656⟩),
       (16, ⟨3591171508828268456858, 44264709084708604772352⟩),
       (15, ⟨79893921812005850375, 984770902183611232881⟩)] (by decide) j).symm

private theorem clock25Phase42R3Last (b : EarlySignedAffine) :
    earlySignedCheck b ⟨133006352178824757674, 1639433669804022398976⟩ 0 (63, 15)
      ⟨1636503891688946663027, 20171514644601394692096⟩ [] = true := by
  refine clock25Phase42ExactJoin b _ _ 63 15 (by decide) (by decide) (fun j => ?_)
  exact (clock25Phase42Replay ⟨1636503891688946663027, 20171514644601394692096⟩
      [(16, ⟨54611725023250218995, 673143043941394808832⟩),
       (16, ⟨49206050886503634365, 606512811305166962688⟩),
       (16, ⟨44335450726274919221, 546477889934674132992⟩),
       (15, ⟨109593857080940810, 1350851717672992089⟩)] (by decide) j).trans
    (clock25Phase42Replay ⟨133006352178824757674, 1639433669804022398976⟩
      [(15, ⟨109593857080940810, 1350851717672992089⟩)] (by decide) j).symm

private theorem clock25Phase42R3RightChecked :
    triplingFundedAffineCheck clock25Phase42R3Budget ⟨22167725363137459612, 273238944967337066496⟩ (12, 11)
      ⟨426100916330697868661, 5252111478312593242032⟩
      [⟨⟨168336164476325083915, 2074908238345715848704⟩, true, false, 4, 9⟩,
       ⟨⟨181833765743216295892, 2241279404955710521344⟩, false, false, 9, 63⟩,
       ⟨⟨14778483575424973075, 182159296644891377664⟩, true, false, 63, 15⟩] = true := by
  dsimp only [triplingFundedAffineCheck]
  change (_ &&
    ((earlySignedCheck clock25Phase42R3Budget ⟨181833765743216295892, 2241279404955710521344⟩ 0 (9, 63)
      ⟨168336164476325083915, 2074908238345715848704⟩ [] && _) &&
      ((earlySignedCheck clock25Phase42R3Budget ⟨133006352178824757674, 1639433669804022398976⟩ 0 (63, 15)
        ⟨1636503891688946663027, 20171514644601394692096⟩ [] && _) && _))) = true
  rw [clock25Phase42R3Middle, clock25Phase42R3Last]
  decide

private theorem clock25Phase42R3LeftChecked :
    earlySignedCheck ⟨0, 0⟩ ⟨719045296308052653365, 8862938119652501095929⟩ 0 (4, 0)
      ⟨1278302748992093605981, 15756334434937779726096⟩ [] = true := by decide

private theorem clock25Phase42R3EntryChecked :
    earlySignedCheck ⟨0, 0⟩ ⟨426100916330697868661, 5252111478312593242032⟩ 0 (0, 4)
      ⟨79893921812005850374, 984770902183611232881⟩ [] = true := by decide

theorem triplingClockTwentyFivePhaseFortyTwoResidue {u v width seed : ℕ}
    (hshape : 3 ^ 42 * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ 39 * u) % 9 = 1)
    (hbin : Nat.ModEq (2 ^ width) v seed)
    (hseed : (1 + 2 ^ 25 * seed) % 3 ^ 44 = (3 ^ 42 * 8) % 3 ^ 44)
    (hlt : seed < 2 ^ width * 3 ^ 44) : v % (2 ^ width * 3 ^ 44) = seed := by
  have hmod9 : Nat.ModEq 9 (2 ^ 39 * u) (2 ^ 39 * 8) := hadm.trans (by decide)
  have hu : u % 9 = 8 := hmod9.cancel_left_of_coprime ((by decide : Nat.Coprime 9 2).pow_right 39)
  have huform : u = 8 + 9 * (u / 9) := by rw [← hu]; exact (Nat.mod_add_div _ _).symm
  have hscaled : 3 ^ 42 * u = 3 ^ 42 * 8 + 3 ^ 44 * (u / 9) := calc
    _ = 3 ^ 42 * (8 + 9 * (u / 9)) := congrArg _ huform
    _ = _ := by rw [mul_add, ← mul_assoc, show (3 : ℕ) ^ 42 * 9 = 3 ^ 44 by decide]
  have hbase : (1 + 2 ^ 25 * v) % 3 ^ 44 = (3 ^ 42 * 8) % 3 ^ 44 := by
    rw [← hshape, hscaled, Nat.add_mul_mod_self_left]
  have he : Nat.ModEq (3 ^ 44) (1 + 2 ^ 25 * v) (1 + 2 ^ 25 * seed) :=
    hbase.trans hseed.symm
  have htri := (Nat.ModEq.add_left_cancel' 1 he).cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left 44).pow_right 25)
  have hcop : Nat.Coprime (2 ^ width) (3 ^ 44) := ((by decide : Nat.Coprime 2 3).pow_left width).pow_right 44
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hbin, htri⟩
  calc
    _ = seed % (2 ^ width * 3 ^ 44) := hboth
    _ = seed := Nat.mod_eq_of_lt hlt

/-- The reverse entry at `c = (v + 3) / 16` uses two free contacts.
The retained protected suffix goes from the right contact to the rational landing. -/
theorem triplingAgreement_of_clockTwentyFivePhaseFortyTwoR3Cofactor
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 15756334434937779726096 = 1278302748992093605981)
    (hguard : TriplingClockTwentyFiveReverseEntryProtected ((v + 3) / 16)) (hraw : v ≤ 6 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  let j := v / 15756334434937779726096
  let c := (v + 3) / 16
  let Y := (v + 2) / 3
  have hv : v = 1278302748992093605981 + 15756334434937779726096 * j := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  have hc : c = 79893921812005850374 + 984770902183611232881 * j := by
    dsimp only [c]
    rw [show v + 3 = 16 * (79893921812005850374 + 984770902183611232881 * j) by rw [hv]; ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < (16 : ℕ))]
  have hY : Y = 426100916330697868661 + 5252111478312593242032 * j := by
    dsimp only [Y]
    rw [show v + 2 = 3 * (426100916330697868661 + 5252111478312593242032 * j) by rw [hv]; ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ))]
  have hc81 : c % 81 = 46 := by
    rw [hc, Nat.add_mod, Nat.mul_mod]
    norm_num
  have hc9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), hc81]
  have hpos : 0 < c := by rw [hc]; positivity
  have hunit : W c = c := triplingClockTwentyFiveReverseEntry_weight hW
    (by rw [hc81]; decide) (by rw [hc81]; decide) hguard
  have hmin : 13 ≤ v := by have := Nat.mod_le v 15756334434937779726096; omega
  have hcheap : c < b := by dsimp only [c]; omega
  have hprice : W c < W b := by
    rw [hunit]
    exact hcheap.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hpay := hbelow c hpos hc9 hprice
  have hzero : (⟨0, 0⟩ : EarlySignedAffine).value j ≤ b := by
    simpa only [EarlySignedAffine.value, zero_mul, zero_add] using Nat.zero_le b
  have hleft := earlySignedCheck_sound hp hW clock25Phase42R3LeftChecked j hzero hbelow
  change P (1278302748992093605981 + 15756334434937779726096 * j) ↔
    P (719045296308052653365 + 8862938119652501095929 * j) at hleft
  rw [← hv, show 719045296308052653365 + 8862938119652501095929 * j = 9 * c - 1 by rw [hc]; omega] at hleft
  have hentry := earlySignedCheck_sound hp hW clock25Phase42R3EntryChecked j hzero hbelow
  change P (79893921812005850374 + 984770902183611232881 * j) ↔
    P (426100916330697868661 + 5252111478312593242032 * j) at hentry
  rw [← hc, ← hY] at hentry
  have hbudget : 6 * clock25Phase42R3Budget.value j + 1 = v := by
    rw [hv]
    simp only [clock25Phase42R3Budget, EarlySignedAffine.value]
    ring
  have hfund : clock25Phase42R3Budget.value j ≤ b := by omega
  have hF : (104444 + 2 ^ 10 * v) / 3 ^ 10 = 22167725363137459612 + 273238944967337066496 * j := by
    rw [show 104444 + 2 ^ 10 * v = 3 ^ 10 * (22167725363137459612 + 273238944967337066496 * j) by
      rw [hv]; ring, Nat.mul_div_cancel_left _ (by decide : 0 < (3 : ℕ) ^ 10)]
  have hright := triplingAgreement_of_fundedAffineCheck hp hW clock25Phase42R3RightChecked hfund hbelow
  change P (426100916330697868661 + 5252111478312593242032 * j) ↔
    P (22167725363137459612 + 273238944967337066496 * j) at hright
  rw [← hY, ← hF] at hright
  exact (hleft.trans (hpay.symm.trans (hentry.trans hright))).symm

theorem triplingAgreement_of_clockTwentyFivePhaseFortyTwoR3Return
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (hshape : 3 ^ 42 * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ 39 * u) % 9 = 1)
    (hr : v % 16 = 13) (hguard : TriplingClockTwentyFiveReverseEntryProtected ((v + 3) / 16))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 39 * u)) :
    P (2 ^ 39 * u) ↔ P (9 * (2 ^ 39 * u) - 1) := by
  have hraw : v ≤ 6 * (2 ^ 39 * u) := by
    simpa only [one_mul] using (triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6)
      (d := 39) (D := 42) (g := 25) (by decide) (Or.inr rfl) hshape (by decide))
  have hres : v % 15756334434937779726096 = 1278302748992093605981 :=
    triplingClockTwentyFivePhaseFortyTwoResidue (width := 4) (seed := 1278302748992093605981)
      hshape hadm hr (by decide) (by decide)
  have h := triplingAgreement_of_clockTwentyFivePhaseFortyTwoR3Cofactor hp hW hres hguard hraw hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW (d := 39) (D := 42) (by decide)
    (by decide) (by decide) (by decide) hshape hadm h hbelow

#print axioms triplingClockTwentyFiveReverseEntry_protectedEven
#print axioms triplingClockTwentyFiveReverseEntry_weight
#print axioms triplingClockTwentyFivePhaseFortyTwoResidue
#print axioms triplingAgreement_of_clockTwentyFivePhaseFortyTwoR3Cofactor
#print axioms triplingAgreement_of_clockTwentyFivePhaseFortyTwoR3Return

end CollatzConjecture
