import Collatz.Ledger.TriplingClockTwentyFiveCenterOneEight
import Collatz.Ledger.TriplingClockTwentySevenLightOdd
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149LightRational
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149SecondaryNearOne

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 2700000

private theorem clock25EightPositiveLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y k : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock25EightPositiveShortLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {r : ℕ} (hr : r % 9 = 1) : W (triplingPositiveNineteenBase 2 1 r) ≤ triplingPositiveNineteenBase 2 1 r := by
  let c := triplingPositiveNineteenBase 2 1 r
  have hshape : c = 19 + 294912 * r := by
    change 19 + 32768 * (9 * r) = 19 + 294912 * r
    omega
  have h16 : c % 16 = 3 := by rw [hshape]; omega
  have h81 : c % 81 = 10 := by rw [hshape]; omega
  have avoid {m r a : ℕ} (hd : a ∣ m) (hne : c % a ≠ r % a) : c % m ≠ r := by
    intro he
    exact hne ((Nat.mod_mod_of_dvd c hd).symm.trans (congrArg (fun x : ℕ => x % a) he))
  have hdy (m r : ℕ) (hd : 16 ∣ m) (hr : r % 16 ≠ 3) : c % m ≠ r :=
    avoid hd (by rw [h16]; exact hr.symm)
  have ht1 : c % 4782969 ≠ 1 := avoid (by decide : 81 ∣ 4782969) (by rw [h81]; decide)
  have ht17 : c % 4782969 ≠ 4782952 := avoid (by decide : 81 ∣ 4782969) (by rw [h81]; decide)
  have hlight : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, hdy 16 1 (by decide) (by decide), hdy 8192 2031 (by decide) (by decide),
      ht1, ht17, hdy 1099511627776 0 (by decide) (by decide), hdy 1099511627776 1099511627775 (by decide) (by decide),
      hdy 1099511627776 1099511627768 (by decide) (by decide), hdy 1099511627776 1099511627759 (by decide) (by decide),
      ite_false, one_mul]
  have h4 : c % 4 ≠ 1 := avoid (m := 4) (by decide : 4 ∣ 4) (by
    rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), h16]
    decide)
  exact hW.2.2 c hlight (Or.inl h4) (hdy 262144 194543 (by decide) (by decide))

private def clock25EightPositivePrice (h : ℕ) : ℕ := 19 + 2 ^ 15 * 3 ^ ((h + 5) / 2 - 5)

private theorem clock25EightPositiveCoefficient (n : ℕ) : clock25EightPositivePrice (14 + n) < 750 * 2 ^ (14 + n) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    unfold clock25EightPositivePrice at ih ⊢
    rw [show (14 + (n + 2) + 5) / 2 - 5 = (14 + n + 5) / 2 - 5 + 1 by omega, pow_succ,
      show (2 : ℕ) ^ (14 + (n + 2)) = 4 * 2 ^ (14 + n) by
        rw [show 14 + (n + 2) = (14 + n) + 2 by omega, pow_add]; ring]
    norm_num at ih ⊢
    omega

private theorem clock25EightPositiveWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h r : ℕ} (hh : 14 ≤ h) (hr : Odd r) (hguard : h = 14 → r % 9 = 1)
    (hprice : 750 * 2 ^ h * r ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingPositiveFlatPhase r h) ↔ P (triplingPositiveFlatPhase r (h + 5)) := by
  have hn := clock25EightPositiveCoefficient (h - 14)
  rw [Nat.add_sub_of_le hh] at hn
  have hbudget := (Nat.mul_lt_mul_of_pos_right hn hr.pos).trans_le hprice
  rw [triplingPositiveFlatPhase, triplingPositiveFlatPhase]
  apply triplingPositive_nineteenFlatWindow hp hr (by omega) (by omega) _ hbelow
  intro k hkl hku
  let c := triplingPositiveNineteenFlatBase r k
  have hs : W c ≤ c := by
    by_cases hm : 3 ≤ k / 2 - 5
    · exact (triplingPositive_nineteenLightWeight hW hm).le
    · have hk : k = 15 := by omega
      have he : h = 14 := by omega
      simpa only [c, hk, triplingPositiveNineteenFlatBase, show (15 : ℕ) / 2 - 5 = 2 by decide,
        show (15 : ℕ) % 2 = 1 by decide] using clock25EightPositiveShortLight hW (hguard he)
  have hcoef : 2 ^ (14 + k % 2) * 3 ^ (k / 2 - 5) ≤ 2 ^ 15 * 3 ^ ((h + 5) / 2 - 5) := by
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hsize : c ≤ clock25EightPositivePrice h * r := by
    dsimp only [c, triplingPositiveNineteenFlatBase, triplingPositiveNineteenBase, clock25EightPositivePrice]
    rw [add_mul, ← mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hr.pos) (Nat.mul_le_mul_right r hcoef)
  exact (hs.trans hsize).trans_lt (hbudget.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))

/-- The lift of `122` reaches the positive two-cycle in fourteen shortcuts.
Both arms then occupy one window of five consecutive protected comparisons. -/
theorem triplingClock25_centerEightPositiveReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b h r : ℕ} (hh : 14 ≤ h) (hr : Odd r) (hguard : h = 14 → r % 9 = 1)
    (hprice : 250 * (1 + 2 ^ h * (3 * r)) ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 ^ h * (3 * r)) ↔ P (243 * (1 + 2 ^ h * (3 * r)) - 121) := by
  let q := 1 + 2 ^ h * (3 * r)
  let e := h - 14
  have hq : 243 * q - 121 = 122 + 2 ^ 14 * (2 ^ e * (3 ^ 6 * r)) := by
    have hh' : (2 : ℕ) ^ h = 2 ^ 14 * 2 ^ e := by rw [← pow_add, show 14 + e = h by dsimp [e]; omega]
    dsimp only [q]
    rw [hh', Nat.mul_add, mul_one, Nat.add_comm 243, Nat.add_sub_assoc (by decide : 121 ≤ 243)]
    ring
  have hland : shortcutStep^[14] (243 * q - 121) = 2 + 2 ^ e * (3 ^ 11 * r) := by
    rw [hq, shortcutIterate_add_pow, show shortcutStep^[14] 122 = 2 by decide,
      show shortcutSlope 14 122 = 3 ^ 5 by decide]
    ring
  have hpre : shortcutStep (1 + 2 ^ (e + 1) * (3 ^ 10 * r)) = 2 + 2 ^ e * (3 ^ 11 * r) := by
    rw [pow_succ, show (2 : ℕ) ^ e * 2 * (3 ^ 10 * r) = 2 ^ 1 * (2 ^ e * (3 ^ 10 * r)) by ring,
      show shortcutStep = shortcutStep^[1] by simp, shortcutIterate_add_pow,
      show shortcutStep^[1] 1 = 2 by decide, show shortcutSlope 1 1 = 3 by decide]
    ring
  have hleft := triplingPositive_flatLiftLabel hp (a := h) (m := 1) hr (by omega)
  rw [pow_one, show h + 2 * 1 - 2 = h by omega] at hleft
  have hright := triplingPositive_flatLiftLabel hp (a := e + 1) (m := 10) hr (by omega)
  rw [show e + 1 + 2 * 10 - 2 = h + 5 by dsimp [e]; omega] at hright
  have houter : 750 * 2 ^ h * r ≤ b := by
    rw [show 250 * (1 + 2 ^ h * (3 * r)) = 250 + 750 * 2 ^ h * r by ring] at hprice
    exact (Nat.le_add_left _ _).trans hprice
  have hw := clock25EightPositiveWindow hp hW hh hr hguard houter hbelow
  have hprelabel := hp (1 + 2 ^ (e + 1) * (3 ^ 10 * r))
  rw [hpre] at hprelabel
  exact hleft.trans (hw.trans (hright.symm.trans (hprelabel.trans
    (clock25EightPositiveLabel hp hland).symm)))

/-- The long positive neighborhood persists in the original clock-25 return
with the same rank, including the fourteen-bit boundary. -/
theorem triplingAgreement_of_clockTwentyFiveCenterOneEightPositiveReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v h r : ℕ} (hd : 19 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 25 * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbinary : v % 512 = 257) (hh : 14 ≤ h) (hr : Odd r) (hqs : 1536 * (1 + 2 ^ h * (3 * r)) = v + 767)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let q := 1 + 2 ^ h * (3 * r)
  change 1536 * q = v + 767 at hqs
  have hq : (v + 767) / 1536 = q := by rw [← hqs, Nat.mul_div_cancel_left _ (by decide : 0 < 1536)]
  have hv : Odd v := by rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd v (by decide : 2 ∣ 512), hbinary]
  have ht := triplingUpperCofactorResidue (m := 4) (r := 85) (by omega : 4 ≤ D) (by decide) hshape hv (by decide)
  have hm := ht.of_dvd (by decide : 81 ∣ 2 * 3 ^ 4)
  change v % 81 = 4 at hm
  have hguard : h = 14 → r % 9 = 1 := by
    intro he
    have heq := hqs
    dsimp only [q] at heq
    rw [he] at heq
    change 1536 * (1 + 16384 * (3 * r)) = v + 767 at heq
    omega
  have hraw := triplingUpperCofactor_budget_of_topProfile (A := 1) (B := 6) hmax hphase hshape (by decide)
  rw [one_mul] at hraw
  have hqbig : 22 ≤ q := by
    have hpow : (2 : ℕ) ^ 14 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    exact (by decide : 22 ≤ 1 + 2 ^ 14 * (3 * 1)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul hpow (Nat.mul_le_mul_left 3 hr.pos)) 1)
  have hbudget : 250 * q ≤ 2 ^ d * u := by omega
  apply triplingAgreement_of_clockTwentyFiveCenterOneEightReturnWith hp hW hd hmax hphase hshape hadm hbinary _ hbelow
  rw [hq]
  exact triplingClock25_centerEightPositiveReturn hp hW hh hr hguard hbudget hbelow

#print axioms triplingClock25_centerEightPositiveReturn
#print axioms triplingAgreement_of_clockTwentyFiveCenterOneEightPositiveReturn

end CollatzConjecture
