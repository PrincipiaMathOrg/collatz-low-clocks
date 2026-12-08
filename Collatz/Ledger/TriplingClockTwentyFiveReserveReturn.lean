import Collatz.Ledger.TriplingClockTwentyFiveCheapReturn
import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow

namespace CollatzConjecture

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem clock25ReserveChartPrice {b v seed stride j : ℕ}
    (hstride : 6 ∣ stride) (hv : v = seed + stride * j) (hraw : v ≤ 6 * b) :
    (⟨seed / 6, stride / 6⟩ : EarlySignedAffine).value j ≤ b := by
  have hs : 6 * (stride / 6) = stride := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hstride]
  change seed / 6 + (stride / 6) * j ≤ b
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
  rw [mul_add, ← mul_assoc, hs]
  have hseed := Nat.div_mul_le_self seed 6
  omega

private theorem clock25ReserveEntryChart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v seed stride : ℕ} {finish : ℕ × ℕ} {rows : List TriplingFundedAffineStep}
    (hstride : 6 ∣ stride)
    (hchart : triplingFundedAffineCheck ⟨seed / 6, stride / 6⟩ ⟨(seed + 2) / 3, stride / 3⟩
      finish ⟨seed, stride⟩ rows = true)
    (hres : v % stride = seed) (hraw : v ≤ 6 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((v + 2) / 3) := by
  let j := v / stride
  have hv : v = seed + stride * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hfund := clock25ReserveChartPrice hstride hv hraw
  obtain ⟨k, hk⟩ := hstride
  have hY : (v + 2) / 3 = (seed + 2) / 3 + (stride / 3) * j := by
    have hn : v + 2 = seed + 2 + 3 * (k * 2 * j) := by rw [hv, hk]; ring
    have hd : stride / 3 = k * 2 := by rw [hk, show 6 * k = (k * 2) * 3 by ring]; omega
    rw [hn, hd, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  have hpairs := triplingAgreement_of_fundedAffineCheck hp hW hchart hfund hbelow
  change P (seed + stride * j) ↔ P ((seed + 2) / 3 + (stride / 3) * j) at hpairs
  rwa [← hv, ← hY] at hpairs

private theorem clock25Entry947Checked :
    triplingFundedAffineCheck ⟨400883, 13436928⟩ ⟨801767, 26873856⟩
      (12, 12) ⟨2405299, 80621568⟩
      [⟨⟨316747, 10616832⟩, true, false, 12, 17⟩,
       ⟨⟨267256, 8957952⟩, false, false, 17, 12⟩] = true := by decide

private theorem clock25Entry89011Checked :
    triplingFundedAffineCheck ⟨14835, 65536⟩ ⟨29671, 131072⟩
      (8, 17) ⟨89011, 393216⟩
      [⟨⟨14086, 62208⟩, false, false, 17, 8⟩] = true := by decide

private theorem clock25Entry947DeepChecked :
    triplingFundedAffineCheck ⟨188517875, 362797056⟩ ⟨19615132, 37748736⟩
      (15, 22) ⟨1131107251, 2176782336⟩
      [⟨⟨148952395, 286654464⟩, true, false, 12, 17⟩,
       ⟨⟨14711347, 28311552⟩, true, false, 17, 20⟩,
       ⟨⟨12412702, 23887872⟩, false, false, 20, 15⟩] = true := by decide

private theorem clock25Entry89011DeepChecked :
    triplingFundedAffineCheck ⟨692402675, 1289945088⟩ ⟨72043932, 134217728⟩
      (17, 27) ⟨4154416051, 7739670528⟩
      [⟨⟨657241606, 1224440064⟩, false, false, 17, 8⟩,
       ⟨⟨461601784, 859963392⟩, true, false, 8, 17⟩,
       ⟨⟨76933630, 143327232⟩, false, false, 17, 16⟩,
       ⟨⟨51289075, 95551488⟩, false, false, 16, 17⟩] = true := by decide

private theorem clock25EntryThreeHalvingsChecked :
    triplingFundedAffineCheck ⟨148305506, 459165024⟩ ⟨15431068, 47775744⟩
      (4, 3) ⟨889833037, 2754990144⟩
      [⟨⟨109732024, 339738624⟩, true, false, 6, 22⟩,
       ⟨⟨10287379, 31850496⟩, true, false, 11, 6⟩] = true := by decide

def TriplingClockTwentyFiveEntryRepaired (v : ℕ) : Prop :=
  v % 4096 = 947 ∨ v % 131072 = 89011

/-- Alternate protected entries on two cylinders of the charged odd helper. -/
theorem triplingAgreement_of_clockTwentyFiveReserveEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hD : 9 ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v)
    (hguard : TriplingClockTwentyFiveEntryRepaired v) (hraw : v ≤ 6 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P ((v + 2) / 3) := by
  rcases hguard with h947 | h89011
  · have ht : v % (2 * 3 ^ 9) = 3973 :=
      triplingUpperCofactorResidue (m := 9) (r := 3973) hD (by decide) hshape hv (by decide)
    have ht9 : Nat.ModEq (3 ^ 9) v 2405299 := by
      unfold Nat.ModEq
      rw [← Nat.mod_mod_of_dvd v (by decide : 3 ^ 9 ∣ 2 * 3 ^ 9), ht]
      decide
    have hb12 : Nat.ModEq 4096 v 2405299 := h947
    have hr : v % 80621568 = 2405299 :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4096 (3 ^ 9))).mp ⟨hb12, ht9⟩
    exact clock25ReserveEntryChart hp hW (seed := 2405299) (stride := 80621568) (by decide)
      clock25Entry947Checked hr hraw hbelow
  · have ht : v % (2 * 3 ^ 1) = 1 :=
      triplingUpperCofactorResidue (m := 1) (r := 1) (by omega) (by decide) hshape hv (by decide)
    have ht1 : Nat.ModEq 3 v 89011 := by
      unfold Nat.ModEq
      rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 2 * 3 ^ 1), ht]
    have hb17 : Nat.ModEq 131072 v 89011 := h89011
    have hr : v % 393216 = 89011 :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 131072 3)).mp ⟨hb17, ht1⟩
    exact clock25ReserveEntryChart hp hW (seed := 89011) (stride := 393216) (by decide)
      clock25Entry89011Checked hr hraw hbelow

private theorem clock25ReserveLandingChart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b v seed stride fSeed fStride : ℕ} {finish : ℕ × ℕ} {rows : List TriplingFundedAffineStep}
    (hstride : 6 ∣ stride)
    (hchart : triplingFundedAffineCheck ⟨seed / 6, stride / 6⟩ ⟨fSeed, fStride⟩
      finish ⟨seed, stride⟩ rows = true)
    (hres : v % stride = seed) (hraw : v ≤ 6 * b)
    (hF : (104444 + 2 ^ 10 * v) / 3 ^ 10 = fSeed + fStride * (v / stride))
    (hbelow : TriplingAgreementBelowWith W P b) : P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  let j := v / stride
  have hv : v = seed + stride * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hfund := clock25ReserveChartPrice hstride hv hraw
  have hpair := triplingAgreement_of_fundedAffineCheck hp hW hchart hfund hbelow
  change P (seed + stride * j) ↔ P (fSeed + fStride * j) at hpair
  have hlanding : (104444 + 2 ^ 10 * v) / 3 ^ 10 = fSeed + fStride * j := hF
  rw [← hv, ← hlanding] at hpair
  exact hpair.symm

/-- Four protected comparisons join the complete 89011 reserve directly to the
rational landing. The largest helper fits even in the deepest raw budget. -/
theorem triplingAgreement_of_clockTwentyFiveReserve89011Cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hD : 10 ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v)
    (hguard : v % 131072 = 89011) (hraw : v ≤ 6 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  have ht : v % (2 * 3 ^ 10) = 82705 :=
    triplingUpperCofactorResidue (m := 10) (r := 82705) hD (by decide) hshape hv (by decide)
  have hterm : Nat.ModEq (3 ^ 10) v 4154416051 := by
    unfold Nat.ModEq
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ^ 10 ∣ 2 * 3 ^ 10), ht]
    decide
  have hbinary : Nat.ModEq 131072 v 4154416051 := hguard
  have hres : v % 7739670528 = 4154416051 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 131072 (3 ^ 10))).mp ⟨hbinary, hterm⟩
  let j := v / 7739670528
  have hvj : v = 4154416051 + 7739670528 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hF : (104444 + 2 ^ 10 * v) / 3 ^ 10 = 72043932 + 134217728 * j := by
    rw [hvj]
    norm_num
    omega
  exact clock25ReserveLandingChart hp hW (seed := 4154416051) (stride := 7739670528)
    (by decide) clock25Entry89011DeepChecked hres hraw hF hbelow

/-- Both reserve progressions join the rational landing at raw allowance v/6. -/
theorem triplingAgreement_of_clockTwentyFiveReserveCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hD : 12 ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v)
    (hguard : TriplingClockTwentyFiveEntryRepaired v) (hraw : v ≤ 6 * b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  rcases hguard with h947 | h89011
  · have ht : v % (2 * 3 ^ 12) = 200803 :=
      triplingUpperCofactorResidue (m := 12) (r := 200803) hD (by decide) hshape hv (by decide)
    have hterm : Nat.ModEq (3 ^ 12) v 1131107251 := by
      unfold Nat.ModEq
      rw [← Nat.mod_mod_of_dvd v (by decide : 3 ^ 12 ∣ 2 * 3 ^ 12), ht]
      decide
    have hbinary : Nat.ModEq 4096 v 1131107251 := h947
    have hres : v % 2176782336 = 1131107251 :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4096 (3 ^ 12))).mp ⟨hbinary, hterm⟩
    let j := v / 2176782336
    have hvj : v = 1131107251 + 2176782336 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
    have hF : (104444 + 2 ^ 10 * v) / 3 ^ 10 = 19615132 + 37748736 * j := by
      rw [hvj]
      norm_num
      omega
    exact clock25ReserveLandingChart hp hW (seed := 1131107251) (stride := 2176782336)
      (by decide) clock25Entry947DeepChecked hres hraw hF hbelow
  · exact triplingAgreement_of_clockTwentyFiveReserve89011Cofactor hp hW (by omega)
      hshape hv h89011 hraw hbelow

/-- When 3v+1 has three halvings and its odd part is five modulo eight, the
two dyadic comparisons reuse the same suffix after a different first replay. -/
theorem triplingAgreement_of_clockTwentyFiveThreeHalvingsCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b D u v : ℕ} (hD : 16 ≤ D) (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v)
    (hguard : v % 64 = 13) (hraw : v ≤ 6 * b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
  have ht : v % (2 * 3 ^ 16) = 28898617 :=
    triplingUpperCofactorResidue (m := 16) (r := 28898617) hD (by decide) hshape hv (by decide)
  have hterm : Nat.ModEq (3 ^ 16) v 889833037 := by
    unfold Nat.ModEq
    rw [← Nat.mod_mod_of_dvd v (by decide : 3 ^ 16 ∣ 2 * 3 ^ 16), ht]
    decide
  have hbinary : Nat.ModEq 64 v 889833037 := hguard
  have hres : v % 2754990144 = 889833037 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 64 (3 ^ 16))).mp ⟨hbinary, hterm⟩
  let j := v / 2754990144
  have hvj : v = 889833037 + 2754990144 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hF : (104444 + 2 ^ 10 * v) / 3 ^ 10 = 15431068 + 47775744 * j := by
    rw [hvj]
    norm_num
    omega
  exact clock25ReserveLandingChart hp hW (seed := 889833037) (stride := 2754990144)
    (by decide) clock25EntryThreeHalvingsChecked hres hraw hF hbelow

def TriplingClockTwentyFiveLowPriceResidueCovered (v : ℕ) : Prop :=
  TriplingClockTwentyFiveEntryRepaired v ∨ v % 64 = 13

theorem triplingAgreement_of_clockTwentyFiveLowPriceResidueReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 19 ≤ d) (hDhi : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hguard : TriplingClockTwentyFiveLowPriceResidueCovered v) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hDlo : 16 ≤ D := by rcases hphase with h | h <;> omega
  have hprice := triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6)
    hDhi hphase hshape (by decide)
  have hraw : v ≤ 6 * (2 ^ d * u) := by simpa using hprice
  have hconnect : P ((104444 + 2 ^ 10 * v) / 3 ^ 10) ↔ P v := by
    rcases hguard with hentry | hshort
    · exact triplingAgreement_of_clockTwentyFiveReserveCofactor hp hW (by omega) hshape hv hentry hraw hbelow
    · exact triplingAgreement_of_clockTwentyFiveThreeHalvingsCofactor hp hW hDlo hshape hv hshort hraw hbelow
  exact triplingAgreement_of_rationalEighteenBitDrop hp hW hd hDhi hphase (by decide)
    hshape hadm hconnect hbelow

#print axioms triplingAgreement_of_clockTwentyFiveReserveEntry
#print axioms triplingAgreement_of_clockTwentyFiveReserve89011Cofactor
#print axioms triplingAgreement_of_clockTwentyFiveReserveCofactor
#print axioms triplingAgreement_of_clockTwentyFiveThreeHalvingsCofactor
#print axioms triplingAgreement_of_clockTwentyFiveLowPriceResidueReturn

end CollatzConjecture
