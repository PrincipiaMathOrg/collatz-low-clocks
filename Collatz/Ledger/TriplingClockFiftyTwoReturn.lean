import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 350000

private def clock52Target (a : EarlySignedAffine) : EarlySignedAffine :=
  ⟨162 * a.seed - 85, 162 * a.stride⟩

private def clock52Budget (C : ℕ) (a : EarlySignedAffine) : EarlySignedAffine :=
  ⟨2 ^ C * (clock52Target a).seed, 2 ^ C * (clock52Target a).stride⟩

private theorem clock52AffineSound {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {a : EarlySignedAffine} {C b x j : ℕ} {finish : ℕ × ℕ} {path : List EarlySignedStep}
    (hseed : 85 ≤ 162 * a.seed)
    (hcheck : earlySignedCheck (clock52Budget C a) (clock52Target a) 0 finish a path = true)
    (hx : a.value j = x) (hraw : 2 ^ C * (162 * x - 85) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (162 * x - 85) := by
  have hv : (clock52Target a).value j + 85 = 162 * a.value j := by
    simp only [clock52Target, EarlySignedAffine.value]
    rw [Nat.add_right_comm _ _ 85, Nat.sub_add_cancel hseed, mul_add, ← mul_assoc 162]
  have htarget : (clock52Target a).value j = 162 * x - 85 := by
    rw [← hx, ← hv, Nat.add_sub_cancel]
  have hbound : (clock52Budget C a).value j ≤ b := by
    have hm : (clock52Budget C a).value j = 2 ^ C * (clock52Target a).value j := by
      simp only [clock52Budget, EarlySignedAffine.value]
      ring
    rwa [hm, htarget]
  have h := earlySignedCheck_sound hp hW hcheck j hbound hbelow
  rwa [hx, htarget] at h

private def clock52EightStart : EarlySignedAffine := ⟨640, 5832⟩

private theorem clock52EightChecked :
    earlySignedCheck (clock52Budget 20 clock52EightStart) (clock52Target clock52EightStart) 0
      (8, 4) clock52EightStart
      [⟨1310094, 14, 0, 4, false, 0, 11, true⟩,
        ⟨163710, 11, 0, 2, false, 14, 11, true⟩,
        ⟨61390, 8, 1, 0, false, 9, 6, true⟩] = true := by
  decide

/-- Three fixed predecessors join the normalized clock-52 arms at
every width with eight dividing the cofactor. -/
theorem triplingClock52_eightDivides {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hres : x % 729 = 640) (h8 : 8 ∣ x) (hraw : 2 ^ 20 * (162 * x - 85) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (162 * x - 85) := by
  have h2 : Nat.ModEq 8 x 640 := by
    change x % 8 = 0
    exact Nat.mod_eq_zero_of_dvd h8
  have h3 : Nat.ModEq 729 x 640 := hres
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 729)).mp ⟨h2, h3⟩
  change x % 5832 = 640 at hmod
  have hx : clock52EightStart.value (x / 5832) = x := by
    change 640 + 5832 * (x / 5832) = x
    rw [← hmod]
    exact Nat.mod_add_div _ _
  exact clock52AffineSound hp hW (by decide) clock52EightChecked hx hraw hbelow

private structure Clock52ShortRow where
  residue : ℕ
  endClocks : ℕ × ℕ
  path : List EarlySignedStep

private def clock52ShortRow : ℕ → Clock52ShortRow
  | 0 => ⟨994267, (20, 2),
      [⟨100555957, 14, 3, 0, false, 1, 14, true⟩,
        ⟨89383051, 17, 1, 0, true, 14, 17, true⟩,
        ⟨715064446, 20, 1, 0, false, 17, 20, true⟩]⟩
  | 1 => ⟨1294295, (9, 3),
      [⟨155140194, 19, 0, 1, false, 2, 19, true⟩,
        ⟨73630990, 10, 5, 0, false, 19, 10, true⟩,
        ⟨248504590, 7, 8, 0, false, 10, 7, true⟩,
        ⟨2982055078, 9, 9, 0, false, 7, 9, true⟩]⟩
  | 2 => ⟨1444309, (13, 4),
      [⟨3423547, 7, 4, 0, false, 3, 7, true⟩,
        ⟨657321013, 13, 5, 0, false, 7, 13, true⟩]⟩
  | _ => ⟨0, (0, 0), []⟩

private def clock52ShortStart (s : ℕ) : EarlySignedAffine :=
  ⟨2 ^ s * (clock52ShortRow s).residue, 2 ^ s * 3188646⟩

private theorem clock52ShortRowsChecked {s : ℕ} (hmax : s ≤ 2) :
    let r := (clock52ShortRow s).residue
    (2 ^ s * r) % 1594323 = 994267 ∧ Odd r ∧ r < 3188646 ∧
    85 ≤ 162 * (clock52ShortStart s).seed ∧
    earlySignedCheck (clock52Budget 24 (clock52ShortStart s)) (clock52Target (clock52ShortStart s)) 0
      (clock52ShortRow s).endClocks (clock52ShortStart s) (clock52ShortRow s).path = true := by
  interval_cases s <;> decide

/-- The three exact widths below the uniform return have whole-progression
certificates at the full cofactor price. -/
theorem triplingClock52_shortCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x s t : ℕ} (hmax : s ≤ 2) (hx : x = 2 ^ s * t) (ht : Odd t)
    (hres : x % 1594323 = 994267) (hraw : 2 ^ 24 * (162 * x - 85) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (162 * x - 85) := by
  let r := (clock52ShortRow s).residue
  obtain ⟨hr, hor, hrl, hseed, hcheck⟩ := clock52ShortRowsChecked hmax
  have hm : Nat.ModEq 1594323 (2 ^ s * t) (2 ^ s * r) := by
    change (2 ^ s * t) % 1594323 = (2 ^ s * r) % 1594323
    rw [← hx, hres, hr]
  have ht3 := hm.cancel_left_of_coprime
    ((by decide : Nat.Coprime 1594323 2).pow_right s)
  have ht2 : Nat.ModEq 2 t r := (Nat.odd_iff.mp ht).trans (Nat.odd_iff.mp hor).symm
  have htres := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 2 1594323)).mp ⟨ht2, ht3⟩
  change t % 3188646 = r % 3188646 at htres
  rw [Nat.mod_eq_of_lt hrl] at htres
  change t % 3188646 = r at htres
  let j := t / 3188646
  have htshape : t = r + 3188646 * j := by
    rw [← htres]
    exact (Nat.mod_add_div _ _).symm
  have hstart : (clock52ShortStart s).value j = x := by
    change 2 ^ s * r + (2 ^ s * 3188646) * j = x
    rw [hx, htshape]
    ring
  exact clock52AffineSound hp hW hseed hcheck hstart hraw hbelow

private theorem clock52Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock52Width {x : ℕ} (hx : 0 < x) (h8 : ¬ 8 ∣ x) :
    ∃ s t, s ≤ 2 ∧ x = 2 ^ s * t ∧ Odd t := by
  obtain ⟨s, t, he, ht⟩ := adaptive_exists_odd_part x hx
  have hs : s ≤ 2 := by
    by_contra hn
    apply h8
    rw [← show (2 : ℕ) ^ 3 = 8 by decide, he]
    exact (Nat.pow_dvd_pow 2 (show 3 ≤ s from lt_of_not_ge hn)).trans (dvd_mul_right _ _)
  exact ⟨s, t, hs, he, ht⟩

/-- The funded depth drop and the direct phase-26 reference close at clock
52 for every cofactor. -/
theorem triplingAgreement_of_clockFiftyTwoReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 52 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 258280326 = 161071169 :=
    triplingUpperCofactorResidue (m := 17) (r := 161071169) (by omega) (by decide)
      hshape hv (by decide)
  have hsplit : v = 161071169 + 258280326 * (v / 258280326) := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  let x := 994267 + 1594323 * (v / 258280326)
  have hx : 0 < x := by dsimp only [x]; positivity
  have hxres : x % 1594323 = 994267 := by dsimp only [x]; rw [Nat.add_mul_mod_self_left]
  have hvx : v + 85 = 162 * x := by rw [hsplit]; dsimp only [x]; ring
  have hvsub : 162 * x - 85 = v := by rw [← hvx, Nat.add_sub_cancel]
  have hprice := triplingUpperClockCofactorPrice (C := 24) (d := d)
    (by decide) hmax hphase hshape
  have hcmp : P x ↔ P v := by
    by_cases h8 : 8 ∣ x
    · have hxlow : x % 729 = 640 := by
        rw [← Nat.mod_mod_of_dvd x (by decide : 729 ∣ 1594323), hxres]
      have hbelow20 : 2 ^ 20 * (162 * x - 85) ≤ 2 ^ d * u := by
        rw [hvsub]
        exact (Nat.mul_le_mul_right v (by decide : (2 : ℕ) ^ 20 ≤ 2 ^ 24)).trans hprice
      simpa only [hvsub] using triplingClock52_eightDivides hp hW hxlow h8 hbelow20 hbelow
    · obtain ⟨s, t, hs, he, ht⟩ := clock52Width hx h8
      have hraw : 2 ^ 24 * (162 * x - 85) ≤ 2 ^ d * u := by rwa [hvsub]
      simpa only [hvsub] using triplingClock52_shortCofactor hp hW hs he ht hxres hraw hbelow
  have hland : P ((85 + v) / 81) ↔ P v := by
    rw [Nat.add_comm 85, hvx, show 162 * x = 81 * (2 * x) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 81)]
    exact (clock52Label hp (shortcutFork_halvings 1 x)).trans hcmp
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 4) (E := 0) (A := 85) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, show (3 : ℕ) ^ 4 = 81 by decide] using hland

#print axioms triplingClock52_eightDivides
#print axioms triplingClock52_shortCofactor
#print axioms triplingAgreement_of_clockFiftyTwoReturn

end CollatzConjecture
