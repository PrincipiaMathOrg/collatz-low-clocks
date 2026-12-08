import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 350000

private theorem clock49ShiftChecked :
    earlySignedCheck ⟨2 ^ 21 * 1345, 2 ^ 21 * 1458⟩ ⟨674, 729⟩
      0 (8, 0) ⟨1345, 1458⟩ [⟨172125, 8, 0, 4, true, 1, 8, true⟩] = true := by decide

/-- The rational predecessor `(128*v-35)/81` moves the upper arm
to the smaller shifted cofactor. -/
theorem triplingClock49_shiftUpper {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 1458 = 1345) (hraw : 2 ^ 21 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P ((v + 3) / 2) := by
  let j := v / 1458
  have hv : v = 1345 + 1458 * j := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hy : (v + 3) / 2 = 674 + 729 * j := by rw [hv]; omega
  have hprice : (⟨2 ^ 21 * 1345, 2 ^ 21 * 1458⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 21 * 1345 + (2 ^ 21 * 1458) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcmp := earlySignedCheck_sound hp hW clock49ShiftChecked j hprice hbelow
  change P (1345 + 1458 * j) ↔ P (674 + 729 * j) at hcmp
  rwa [← hv, ← hy] at hcmp

private def clock49Affine (m k : ℕ) (a : EarlySignedAffine) : EarlySignedAffine :=
  ⟨m * a.seed - k, m * a.stride⟩

private def clock49Budget (a : EarlySignedAffine) : EarlySignedAffine :=
  ⟨2 ^ 21 * (clock49Affine 486 599 a).seed, 2 ^ 21 * (clock49Affine 486 599 a).stride⟩

private theorem clock49Affine_value (m k : ℕ) (a : EarlySignedAffine) (j : ℕ)
    (hk : k ≤ m * a.seed) :
    (clock49Affine m k a).value j = m * a.value j - k := by
  have he : (clock49Affine m k a).value j + k = m * a.value j := by
    simp only [clock49Affine, EarlySignedAffine.value]
    rw [Nat.add_right_comm _ _ k, Nat.sub_add_cancel hk, mul_add, ← mul_assoc m]
  rw [← he, Nat.add_sub_cancel]

private theorem clock49AffineSound {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {a : EarlySignedAffine} {b t j : ℕ} {finish : ℕ × ℕ} {path : List EarlySignedStep}
    (hseed : 2 ≤ a.seed)
    (hcheck : earlySignedCheck (clock49Budget a) (clock49Affine 243 298 a) 0 finish
      (clock49Affine 3 1 a) path = true)
    (ht : a.value j = t) (hraw : 2 ^ 21 * (486 * t - 599) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * t - 1) ↔ P (243 * t - 298) := by
  have hprice : (clock49Budget a).value j ≤ b := by
    have he : (clock49Budget a).value j = 2 ^ 21 * (clock49Affine 486 599 a).value j := by
      simp only [clock49Budget, EarlySignedAffine.value]
      ring
    rwa [he, clock49Affine_value 486 599 a j (by omega), ht]
  have h := earlySignedCheck_sound hp hW hcheck j hprice hbelow
  rwa [clock49Affine_value 3 1 a j (by omega), clock49Affine_value 243 298 a j (by omega), ht] at h

private def clock49HighBase : EarlySignedAffine := ⟨6688, 7776⟩

private theorem clock49HighChecked :
    earlySignedCheck (clock49Budget clock49HighBase) (clock49Affine 243 298 clock49HighBase)
      0 (4, 2) (clock49Affine 3 1 clock49HighBase)
      [⟨1284021, 11, 0, 2, false, 5, 11, true⟩,
        ⟨642009, 10, 0, 1, false, 11, 10, true⟩,
        ⟨160470, 8, 0, 2, false, 10, 8, true⟩,
        ⟨240724, 7, 1, 0, false, 8, 7, true⟩] = true := by decide

/-- An early signed attachment and a fixed comparison between negative-one
phases three and six cover every width with `32 ∣ t`. -/
theorem triplingClock49_highShifted {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (hres : t % 243 = 127) (h32 : 32 ∣ t)
    (hraw : 2 ^ 21 * (486 * t - 599) ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 * t - 1) ↔ P (243 * t - 298) := by
  have h2 : Nat.ModEq 32 t 6688 := by
    change t % 32 = 0
    exact Nat.mod_eq_zero_of_dvd h32
  have h3 : Nat.ModEq 243 t 6688 := hres
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 243)).mp ⟨h2, h3⟩
  change t % 7776 = 6688 at hmod
  have ht : clock49HighBase.value (t / 7776) = t := by
    change 6688 + 7776 * (t / 7776) = t
    rw [← hmod]
    exact Nat.mod_add_div _ _
  exact clock49AffineSound hp hW (by decide) clock49HighChecked ht hraw hbelow

private structure Clock49ShortRow where
  residue : ℕ
  endClocks : ℕ × ℕ
  path : List EarlySignedStep

private def clock49ShortRow : ℕ → Clock49ShortRow
  | 0 => ⟨2917099, (7, 1),
      [⟨21853558, 15, 0, 0, false, 1, 15, true⟩,
        ⟨73755757, 12, 3, 0, false, 15, 12, true⟩,
        ⟨31115710, 6, 6, 0, false, 12, 6, true⟩,
        ⟨62231419, 7, 6, 0, false, 6, 7, true⟩]⟩
  | 1 => ⟨2255711, (8, 2),
      [⟨33797494, 16, 0, 0, false, 2, 16, true⟩,
        ⟨48121822, 7, 6, 0, false, 16, 7, true⟩,
        ⟨96243643, 8, 6, 0, false, 7, 8, true⟩]⟩
  | 2 => ⟨1925017, (5, 3),
      [⟨259584148, 16, 2, 0, false, 3, 16, true⟩,
        ⟨25987726, 0, 10, 0, true, 16, 0, true⟩,
        ⟨82134046, 8, 6, 0, false, 0, 8, true⟩,
        ⟨277202404, 5, 9, 0, false, 8, 5, true⟩]⟩
  | 3 => ⟨165347, (6, 4),
      [⟨44593300, 17, 2, 0, false, 4, 17, true⟩,
        ⟨47619892, 6, 9, 0, false, 17, 6, true⟩]⟩
  | 4 => ⟨879835, (7, 5),
      [⟨949150000, 19, 2, 0, false, 5, 19, true⟩,
        ⟨506784916, 7, 9, 0, false, 19, 7, true⟩]⟩
  | _ => ⟨0, (0, 0), []⟩

private def clock49ShortBase (s : ℕ) : EarlySignedAffine :=
  ⟨2 ^ s * (clock49ShortRow s).residue, 2 ^ s * 3188646⟩

private theorem clock49ShortRowsChecked {s : ℕ} (hmax : s ≤ 4) :
    let r := (clock49ShortRow s).residue
    (2 ^ s * r) % 1594323 = 1322776 ∧ Odd r ∧ r < 3188646 ∧
    2 ≤ (clock49ShortBase s).seed ∧
    earlySignedCheck (clock49Budget (clock49ShortBase s)) (clock49Affine 243 298 (clock49ShortBase s))
      0 (clock49ShortRow s).endClocks (clock49Affine 3 1 (clock49ShortBase s))
      (clock49ShortRow s).path = true := by
  interval_cases s <;> decide

theorem triplingClock49_shortShifted {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t s u : ℕ} (hmax : s ≤ 4) (ht : t = 2 ^ s * u) (hu : Odd u)
    (hres : t % 1594323 = 1322776) (hraw : 2 ^ 21 * (486 * t - 599) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * t - 1) ↔ P (243 * t - 298) := by
  let r := (clock49ShortRow s).residue
  obtain ⟨hr, hor, hrl, hseed, hcheck⟩ := clock49ShortRowsChecked hmax
  have hm : Nat.ModEq 1594323 (2 ^ s * u) (2 ^ s * r) := by
    change (2 ^ s * u) % 1594323 = (2 ^ s * r) % 1594323
    rw [← ht, hres, hr]
  have h3 := hm.cancel_left_of_coprime ((by decide : Nat.Coprime 1594323 2).pow_right s)
  have h2 : Nat.ModEq 2 u r := (Nat.odd_iff.mp hu).trans (Nat.odd_iff.mp hor).symm
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 2 1594323)).mp ⟨h2, h3⟩
  change u % 3188646 = r % 3188646 at hmod
  rw [Nat.mod_eq_of_lt hrl] at hmod
  change u % 3188646 = r at hmod
  let j := u / 3188646
  have hu' : u = r + 3188646 * j := by
    rw [← hmod]
    exact (Nat.mod_add_div _ _).symm
  have ha : (clock49ShortBase s).value j = t := by
    change 2 ^ s * r + (2 ^ s * 3188646) * j = t
    rw [ht, hu']
    ring
  exact clock49AffineSound hp hW hseed hcheck ha hraw hbelow

private theorem clock49ShortWidth {t : ℕ} (ht : 0 < t) (h32 : ¬ 32 ∣ t) :
    ∃ s u, s ≤ 4 ∧ t = 2 ^ s * u ∧ Odd u := by
  obtain ⟨s, u, he, hu⟩ := adaptive_exists_odd_part t ht
  have hs : s ≤ 4 := by
    by_contra hn
    apply h32
    rw [← show (2 : ℕ) ^ 5 = 32 by decide, he]
    exact (Nat.pow_dvd_pow 2 (show 5 ≤ s from lt_of_not_ge hn)).trans (dvd_mul_right _ _)
  exact ⟨s, u, hs, he, hu⟩

private theorem clock49Arms {v t : ℕ} (ht : 0 < t) (hvt : v + 599 = 486 * t) :
    shortcutStep ((v + 356) / 243) = 3 * t - 1 ∧ (v + 3) / 2 = 243 * t - 298 := by
  have hl : v + 356 = 243 * (2 * t - 1) := by omega
  have hr : v + 3 = 2 * (243 * t - 298) := by omega
  rw [hl, hr, Nat.mul_div_cancel_left _ (by decide : 0 < 243),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  refine ⟨?_, rfl⟩
  rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

/-- The funded depth drop and direct phase-26 reference give the same
shifted cofactor at clock 49 and close for every binary width. -/
theorem triplingAgreement_of_clockFortyNineReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 49 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 774840978 = 642868537 :=
    triplingUpperCofactorResidue (m := 18) (r := 642868537) (by omega) (by decide)
      hshape hv (by decide)
  have hsplit : v = 642868537 + 774840978 * (v / 774840978) := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  let t := 1322776 + 1594323 * (v / 774840978)
  have ht : 0 < t := by dsimp only [t]; positivity
  have htres : t % 1594323 = 1322776 := by dsimp only [t]; rw [Nat.add_mul_mod_self_left]
  have hvt : v + 599 = 486 * t := by rw [hsplit]; dsimp only [t]; ring
  have hvt' : 486 * t - 599 = v := by rw [← hvt, Nat.add_sub_cancel]
  have hprice := triplingUpperClockCofactorPrice (C := 21) (d := d) (by decide) hmax hphase hshape
  have hraw : 2 ^ 21 * (486 * t - 599) ≤ 2 ^ d * u := by rwa [hvt']
  have hcmp : P (3 * t - 1) ↔ P (243 * t - 298) := by
    by_cases h32 : 32 ∣ t
    · have hlow : t % 243 = 127 := by
        rw [← Nat.mod_mod_of_dvd t (by decide : 243 ∣ 1594323), htres]
      exact triplingClock49_highShifted hp hW hlow h32 hraw hbelow
    · obtain ⟨s, z, hs, he, ho⟩ := clock49ShortWidth ht h32
      exact triplingClock49_shortShifted hp hW hs he ho htres hraw hbelow
  have hvres : v % 1458 = 1345 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 1458 ∣ 774840978), hres]
  have hs := triplingClock49_shiftUpper hp hW hvres hprice hbelow
  obtain ⟨hl, hr⟩ := clock49Arms ht hvt
  have hnorm : P ((356 + v) / 243) ↔ P v := by
    rw [Nat.add_comm 356]
    exact ((hp _).trans (Iff.of_eq (congrArg P hl))).trans (hcmp.trans ((hr ▸ hs).symm))
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 5) (E := 0) (A := 356) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, show (3 : ℕ) ^ 5 = 243 by decide] using hnorm

#print axioms triplingClock49_shiftUpper
#print axioms triplingClock49_highShifted
#print axioms triplingClock49_shortShifted
#print axioms triplingAgreement_of_clockFortyNineReturn

end CollatzConjecture
