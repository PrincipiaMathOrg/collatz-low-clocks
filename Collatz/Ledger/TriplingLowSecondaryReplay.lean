import Collatz.Ledger.TriplingLowerPhaseThirtyFour149LightRational
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 850

/-- The exact rational reference and an allowance valid at the first two widths. -/
structure TriplingLowSecondaryReplay where
  clock : ℕ
  excess : ℕ
  minimum : ℕ

namespace TriplingLowSecondaryReplay

def length (r : TriplingLowSecondaryReplay) (g s : ℕ) :=
  s + g + 1 - r.clock + 2 * r.excess

def scale (D g : ℕ) : ℕ := 3 ^ (D + 1) + (2 ^ g - 3)

def Fits (r : TriplingLowSecondaryReplay) (d D g s : ℕ) : Prop :=
  r.clock ≤ s + g + 1 ∧ 16 ≤ r.length g s ∧
    scale D g * 2 ^ 33 ≤ 2 ^ (d + g + 1 + s) ∧
    scale D g * triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (r.length g s)) ≤
      2 ^ (d + g + 1 + s)

instance (r : TriplingLowSecondaryReplay) (d D g s : ℕ) : Decidable (r.Fits d D g s) := by
  unfold Fits
  infer_instance

def Certified (r : TriplingLowSecondaryReplay) (d D g : ℕ) : Prop :=
  ((shortcutRationalNumeratorStep (3 ^ (D + 1)))^[r.clock] (3 - 2 ^ g) = 3 ^ (D + 1)) ∧
    shortcutRationalOddCount (3 ^ (D + 1)) r.clock (3 - 2 ^ g) = D + 1 + r.excess ∧
    r.Fits d D g r.minimum ∧ r.Fits d D g (r.minimum + 1)

instance (r : TriplingLowSecondaryReplay) (d D g : ℕ) : Decidable (r.Certified d D g) := by
  unfold Certified
  infer_instance

private theorem fits_add_two {r : TriplingLowSecondaryReplay} {d D g s : ℕ}
    (hs : r.Fits d D g s) : r.Fits d D g (s + 2) := by
  obtain ⟨hc, hn, he, hw⟩ := hs
  have hl : r.length g (s + 2) = r.length g s + 2 := by unfold length; omega
  let j := triplingPositiveLightTailEnd (r.length g s)
  have hj : 5 ≤ j := by dsimp [j, triplingPositiveLightTailEnd]; omega
  have hnext : triplingPositiveLightTailEnd (r.length g (s + 2)) = j + 1 := by
    rw [hl]
    dsimp only [j, triplingPositiveLightTailEnd]
    omega
  have hprice : triplingPositiveNineteenWindowPrice (j + 1) ≤
      3 * triplingPositiveNineteenWindowPrice j := by
    unfold triplingPositiveNineteenWindowPrice
    rw [show j + 1 - 5 = (j - 5) + 1 by omega, pow_succ (3 : ℕ) (j - 5), ← mul_assoc]
    omega
  have hpow : (2 : ℕ) ^ (d + g + 1 + (s + 2)) = 2 ^ (d + g + 1 + s) * 4 := by
    rw [show d + g + 1 + (s + 2) = (d + g + 1 + s) + 2 by omega, pow_add]
    rfl
  refine ⟨by omega, by omega, he.trans (by rw [hpow]; omega), ?_⟩
  rw [hnext, hpow]
  calc
    _ ≤ scale D g * (3 * triplingPositiveNineteenWindowPrice j) := Nat.mul_le_mul_left _ hprice
    _ = (scale D g * triplingPositiveNineteenWindowPrice j) * 3 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ hw).trans (Nat.mul_le_mul_left _ (by decide))

theorem fits_of_certified {r : TriplingLowSecondaryReplay} {d D g s : ℕ}
    (hr : r.Certified d D g) (hs : r.minimum ≤ s) : r.Fits d D g s := by
  have hiter (start : ℕ) (hstart : r.Fits d D g start) (j : ℕ) :
      r.Fits d D g (start + 2 * j) := by
    induction j with
    | zero => simpa using hstart
    | succ j ih =>
      rw [show start + 2 * (j + 1) = start + 2 * j + 2 by omega]
      exact fits_add_two ih
  let j := (s - r.minimum) / 2
  have h : s = r.minimum + 2 * j ∨ s = r.minimum + 1 + 2 * j := by dsimp [j]; omega
  rcases h with h | h
  · rw [h]; exact hiter r.minimum hr.2.2.1 j
  · rw [h]; exact hiter (r.minimum + 1) hr.2.2.2 j

end TriplingLowSecondaryReplay

private theorem lowSecondaryLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x y C : ℕ} (he : shortcutStep^[C] x = y) : P x ↔ P y := by
  subst y
  induction C with
  | zero => rfl
  | succ C ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem lowSecondary_u_pos {D g u v : ℕ}
    (hupper : 3 ^ D * u = 1 + 2 ^ g * v) : 0 < u := by
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, mul_zero] at hupper
  omega

private theorem lowSecondary_scaled {D g s u v w : ℕ} (hg : 2 ≤ g)
    (hupper : 3 ^ D * u = 1 + 2 ^ g * v) (hsteps : 3 * v + 1 = 2 ^ (s + 1) * w) :
    3 ^ (D + 1) * u + (2 ^ g - 3) = 2 ^ (s + g + 1) * w := by
  have h3 : 3 ≤ (2 : ℕ) ^ g :=
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hg)
  calc
    _ = 3 * (3 ^ D * u) + (2 ^ g - 3) := by rw [pow_succ]; ring
    _ = 2 ^ g * (3 * v + 1) := by
      rw [hupper, Nat.mul_add _ (3 * v) 1, show 2 ^ g * (3 * v) = 3 * (2 ^ g * v) by ring]
      omega
    _ = _ := by rw [hsteps, ← mul_assoc, ← pow_add, show g + (s + 1) = s + g + 1 by omega]

/-- Any signed reference that reaches one gives exact labels for both arms
of the secondary return whenever the actual input has sufficient replay precision. -/
theorem triplingLowSecondaryReplay_labelLandings {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    {d D g s u v w C E : ℕ}
    (hphase : D = d + 2 ∨ D = d + 3) (hg : 2 ≤ g) (hv : Odd v)
    (hupper : 3 ^ D * u = 1 + 2 ^ g * v) (hsteps : 3 * v + 1 = 2 ^ (s + 1) * w)
    (hreference : (shortcutRationalNumeratorStep (3 ^ (D + 1)))^[C] (3 - 2 ^ g) =
      3 ^ (D + 1))
    (hcount : shortcutRationalOddCount (3 ^ (D + 1)) C (3 - 2 ^ g) = D + 1 + E)
    (hclock : C ≤ s + g + 1) :
    (P (2 ^ d * u) ↔ P (1 + 2 ^ (s + g + 1 - C) * (3 ^ E * w))) ∧
      (P (9 * (2 ^ d * u) - 1) ↔ P w) := by
  let n := s + g + 1 - C
  have h3 : 3 ≤ (2 : ℕ) ^ g :=
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hg)
  have hcast0 : (3 : ℤ) ^ (D + 1) * (u : ℤ) + ((2 : ℤ) ^ g - 3) =
      2 ^ (s + g + 1) * (w : ℤ) := by
    have he := congrArg ((↑) : ℕ → ℤ) (lowSecondary_scaled hg hupper hsteps)
    push_cast [Nat.cast_sub h3] at he
    exact he
  have hcast : (3 : ℤ) ^ (D + 1) * (u : ℤ) = (3 - 2 ^ g) + 2 ^ (C + n) * (w : ℤ) := by
    rw [show C + n = s + g + 1 by dsimp [n]; omega]
    omega
  have hden : (3 : ℤ) ^ (D + 1) % 2 = 1 :=
    Int.odd_iff.mp ((by decide : Odd (3 : ℤ)).pow)
  have htrace := shortcutRational_lift_numerator hden hcast hreference hcount
  have hland : shortcutStep^[C] u = 1 + 2 ^ n * (3 ^ E * w) := by
    have he : (3 : ℤ) ^ (D + 1) * (shortcutStep^[C] u : ℤ) =
        3 ^ (D + 1) * (1 + 2 ^ n * (3 ^ E * w)) := by
      rw [htrace, pow_add (3 : ℤ) (D + 1) E]
      ring
    exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℤ) ^ (D + 1) ≠ 0) he
  have hfirst : shortcutStep v = 2 ^ s * w := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv), hsteps, pow_succ]
    rw [mul_right_comm]
    simp
  exact ⟨(lowSecondaryLabel hp (shortcutFork_halvings d u)).trans (lowSecondaryLabel hp hland),
    (triplingUpperHalving_upperLabel hp (lowSecondary_u_pos hupper) hg hphase hupper).trans
      ((lowSecondaryLabel hp (show shortcutStep^[1] v = 2 ^ s * w by simpa using hfirst)).trans
        (lowSecondaryLabel hp (shortcutFork_halvings s w)))⟩

private theorem lowSecondaryWindowBudget {d g s A m u w B : ℕ} (hu : 0 < u)
    (hs : 3 ^ m * u + A = 2 ^ (s + g + 1) * w)
    (hB : (3 ^ m + A) * B ≤ 2 ^ (d + g + 1 + s)) : B * w ≤ 2 ^ d * u := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 ^ m + A by positivity)
  calc
    _ = ((3 ^ m + A) * B) * w := by ring
    _ ≤ 2 ^ (d + g + 1 + s) * w := Nat.mul_le_mul_right _ hB
    _ = 2 ^ d * (2 ^ (s + g + 1) * w) := by
      rw [show d + g + 1 + s = d + (s + g + 1) by omega, pow_add, mul_assoc]
    _ = 2 ^ d * (3 ^ m * u + A) := by rw [hs]
    _ ≤ 2 ^ d * ((3 ^ m + A) * u) := by
      rw [Nat.add_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _)
    _ = _ := by ring

/-- A signed rational reference that lands at one pays for any second run
whose two positive-phase budgets fit under the original comparison. -/
theorem triplingAgreement_of_lowSecondaryReplay {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {r : TriplingLowSecondaryReplay} {d D g s u v w : ℕ}
    (hphase : D = d + 2 ∨ D = d + 3) (hg : 2 ≤ g) (hv : Odd v) (hw : Odd w)
    (hupper : 3 ^ D * u = 1 + 2 ^ g * v) (hsteps : 3 * v + 1 = 2 ^ (s + 1) * w)
    (hr : r.Certified d D g) (hs : r.minimum ≤ s)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let b := 2 ^ d * u
  let n := s + g + 1 - r.clock
  let H := r.length g s
  have hclock := TriplingLowSecondaryReplay.fits_of_certified hr hs
  obtain ⟨hc, hh, hentry, hwin⟩ := hclock
  have hH : 16 ≤ H := hh
  have hh' : H = n + 2 * r.excess := rfl
  have hu := lowSecondary_u_pos hupper
  have hshape := lowSecondary_scaled hg hupper hsteps
  have hw3 : w % 3 ≠ 0 := by
    intro h
    have hh := congrArg (fun x : ℕ => x % 3) hsteps
    rw [Nat.add_mod, Nat.mul_mod 3 v 3, Nat.mul_mod (2 ^ (s + 1)) w 3, h] at hh
    norm_num at hh
  have h33 : 2 ^ 33 * w ≤ b := lowSecondaryWindowBudget hu hshape hentry
  have hwindow : triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd H) * w ≤ b :=
    lowSecondaryWindowBudget hu hshape hwin
  have hwcap : 1048576 * triplingPositiveSmallPhaseBase w 13 < W b := by
    have hs : 1048576 * triplingPositiveSmallPhaseBase w 13 < 2 ^ 33 * w := by
      norm_num [triplingPositiveSmallPhaseBase, Nat.mul_add, Nat.mul_assoc]
      have := hw.pos
      omega
    exact hs.trans_le (h33.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hpositive : P w ↔ P (1 + 2 ^ H * w) :=
    triplingAgreement_of_lightPositiveHalvingTail hp hW hh hw
      (triplingOddNine_of_unitWithBudget hp hW hw hw3 h33 hbelow).symm hwcap hwindow hbelow
  obtain ⟨hleft, hright⟩ := triplingLowSecondaryReplay_labelLandings hp hphase hg hv
    hupper hsteps hr.1 hr.2.1 hc
  let i := H / 2 - 1
  have hbridge1 := triplingRationalBridgePhase hp (n := n) (E := r.excess) (i := i) hw
    (by dsimp only [i]; omega)
  have hbridge2 := triplingRationalBridgePhase hp (n := H) (E := 0) (i := i) hw
    (by dsimp only [i]; omega)
  rw [show H % 2 = n % 2 by omega, pow_zero, one_mul] at hbridge2
  exact hleft.trans (hbridge1.trans (hbridge2.symm.trans (hpositive.symm.trans hright.symm)))

/-- Generated from exact signed reference replay and checked at both first widths. -/
private def triplingLowSecondaryTable : Array TriplingLowSecondaryReplay := #[
  ⟨6, 0, 35⟩, ⟨6, 0, 37⟩, ⟨6, 0, 36⟩, ⟨14, 0, 37⟩, ⟨14, 0, 36⟩, ⟨14, 0, 38⟩,
  ⟨14, 0, 37⟩, ⟨17, 2, 39⟩, ⟨17, 2, 38⟩, ⟨21, 5, 39⟩, ⟨21, 5, 38⟩, ⟨24, 2, 40⟩,
  ⟨24, 2, 39⟩, ⟨18, 0, 40⟩, ⟨18, 0, 39⟩, ⟨26, 2, 41⟩, ⟨26, 2, 40⟩, ⟨24, 2, 42⟩,
  ⟨24, 2, 41⟩, ⟨34, 6, 42⟩, ⟨34, 6, 41⟩, ⟨34, 6, 43⟩, ⟨34, 6, 42⟩, ⟨32, 2, 43⟩,
  ⟨32, 2, 42⟩, ⟨32, 2, 44⟩, ⟨32, 2, 43⟩, ⟨36, 0, 49⟩, ⟨36, 0, 49⟩, ⟨36, 2, 45⟩,
  ⟨36, 2, 45⟩, ⟨36, 0, 49⟩, ⟨36, 0, 49⟩, ⟨36, 0, 49⟩, ⟨36, 0, 49⟩, ⟨48, 2, 57⟩,
  ⟨48, 2, 57⟩, ⟨48, 2, 57⟩, ⟨48, 2, 57⟩, ⟨60, 2, 69⟩, ⟨60, 2, 69⟩, ⟨60, 2, 69⟩,
  ⟨60, 2, 69⟩, ⟨52, 0, 65⟩, ⟨52, 0, 65⟩, ⟨46, 2, 55⟩, ⟨46, 2, 55⟩, ⟨62, 2, 71⟩,
  ⟨62, 2, 71⟩, ⟨52, 0, 65⟩, ⟨52, 0, 65⟩, ⟨70, 6, 71⟩, ⟨70, 6, 71⟩, ⟨70, 6, 71⟩,
  ⟨70, 6, 71⟩, ⟨70, 6, 71⟩, ⟨70, 6, 71⟩, ⟨57, 2, 66⟩, ⟨57, 2, 66⟩, ⟨68, 0, 81⟩,
  ⟨68, 0, 81⟩, ⟨66, 0, 79⟩, ⟨66, 0, 79⟩, ⟨71, 2, 80⟩, ⟨71, 2, 80⟩, ⟨71, 2, 80⟩,
  ⟨71, 2, 80⟩, ⟨78, 2, 87⟩, ⟨78, 2, 87⟩, ⟨78, 2, 87⟩, ⟨78, 2, 87⟩, ⟨89, 5, 92⟩,
  ⟨89, 5, 92⟩, ⟨78, 2, 87⟩, ⟨78, 2, 87⟩, ⟨83, 2, 92⟩, ⟨83, 2, 92⟩, ⟨83, 2, 92⟩,
  ⟨83, 2, 92⟩, ⟨149, 39, 146⟩, ⟨5, 0, 34⟩, ⟨7, 0, 36⟩, ⟨7, 0, 35⟩, ⟨11, 0, 36⟩,
  ⟨11, 0, 35⟩, ⟨11, 0, 37⟩, ⟨11, 0, 36⟩, ⟨17, 2, 38⟩, ⟨17, 2, 37⟩, ⟨23, 6, 38⟩,
  ⟨23, 6, 37⟩, ⟨17, 0, 39⟩, ⟨17, 0, 38⟩, ⟨23, 0, 39⟩, ⟨23, 0, 38⟩, ⟨25, 0, 40⟩,
  ⟨25, 0, 39⟩, ⟨25, 0, 41⟩, ⟨25, 0, 40⟩, ⟨23, 0, 41⟩, ⟨23, 0, 40⟩, ⟨31, 2, 42⟩,
  ⟨31, 2, 41⟩, ⟨39, 6, 42⟩, ⟨39, 6, 41⟩, ⟨39, 6, 43⟩, ⟨39, 6, 42⟩, ⟨36, 2, 44⟩,
  ⟨36, 2, 44⟩, ⟨47, 2, 55⟩, ⟨47, 2, 55⟩, ⟨47, 2, 55⟩, ⟨47, 2, 55⟩, ⟨41, 0, 53⟩,
  ⟨41, 0, 53⟩, ⟨59, 0, 71⟩, ⟨59, 0, 71⟩, ⟨59, 0, 71⟩, ⟨59, 0, 71⟩, ⟨53, 2, 61⟩,
  ⟨53, 2, 61⟩, ⟨47, 2, 55⟩, ⟨47, 2, 55⟩, ⟨59, 0, 71⟩, ⟨59, 0, 71⟩, ⟨58, 1, 68⟩,
  ⟨58, 1, 68⟩, ⟨58, 1, 68⟩, ⟨58, 1, 68⟩, ⟨58, 1, 68⟩, ⟨58, 1, 68⟩, ⟨58, 1, 68⟩,
  ⟨58, 1, 68⟩, ⟨58, 2, 66⟩, ⟨58, 2, 66⟩, ⟨80, 5, 82⟩, ⟨80, 5, 82⟩, ⟨61, 0, 73⟩,
  ⟨61, 0, 73⟩, ⟨61, 0, 73⟩, ⟨61, 0, 73⟩, ⟨77, 6, 77⟩, ⟨77, 6, 77⟩, ⟨77, 6, 77⟩,
  ⟨77, 6, 77⟩, ⟨71, 2, 79⟩, ⟨71, 2, 79⟩, ⟨77, 6, 77⟩, ⟨77, 6, 77⟩, ⟨79, 0, 91⟩,
  ⟨79, 0, 91⟩, ⟨79, 0, 91⟩, ⟨79, 0, 91⟩, ⟨71, 2, 79⟩, ⟨71, 2, 79⟩, ⟨79, 0, 91⟩,
  ⟨79, 0, 91⟩, ⟨83, 0, 95⟩, ⟨83, 0, 95⟩, ⟨83, 0, 95⟩, ⟨4, 0, 34⟩, ⟨8, 0, 35⟩,
  ⟨8, 0, 34⟩, ⟨10, 0, 35⟩, ⟨10, 0, 34⟩, ⟨14, 2, 36⟩, ⟨14, 2, 35⟩, ⟨16, 2, 37⟩,
  ⟨16, 2, 36⟩, ⟨24, 6, 37⟩, ⟨24, 6, 36⟩, ⟨20, 0, 38⟩, ⟨20, 0, 37⟩, ⟨20, 0, 38⟩,
  ⟨20, 0, 37⟩, ⟨20, 0, 39⟩, ⟨20, 0, 38⟩, ⟨24, 0, 40⟩, ⟨24, 0, 39⟩, ⟨31, 5, 40⟩,
  ⟨31, 5, 39⟩, ⟨37, 2, 44⟩, ⟨37, 2, 44⟩, ⟨38, 2, 45⟩, ⟨38, 2, 45⟩, ⟨38, 2, 45⟩,
  ⟨38, 2, 45⟩, ⟨39, 2, 46⟩, ⟨39, 2, 46⟩, ⟨34, 2, 43⟩, ⟨34, 2, 42⟩, ⟨44, 0, 55⟩,
  ⟨44, 0, 55⟩, ⟨43, 2, 50⟩, ⟨43, 2, 50⟩, ⟨54, 6, 53⟩, ⟨54, 6, 53⟩, ⟨54, 6, 53⟩,
  ⟨54, 6, 53⟩, ⟨47, 4, 50⟩, ⟨47, 4, 50⟩, ⟨44, 0, 55⟩, ⟨44, 0, 55⟩, ⟨67, 5, 68⟩,
  ⟨67, 5, 68⟩, ⟨46, 0, 57⟩, ⟨46, 0, 57⟩, ⟨59, 7, 56⟩, ⟨59, 7, 56⟩, ⟨65, 5, 66⟩,
  ⟨65, 5, 66⟩, ⟨65, 5, 66⟩, ⟨65, 5, 66⟩, ⟨60, 0, 71⟩, ⟨60, 0, 71⟩, ⟨68, 2, 75⟩,
  ⟨68, 2, 75⟩, ⟨60, 0, 71⟩, ⟨60, 0, 71⟩, ⟨76, 2, 83⟩, ⟨76, 2, 83⟩, ⟨76, 2, 83⟩,
  ⟨76, 2, 83⟩, ⟨70, 2, 77⟩, ⟨70, 2, 77⟩, ⟨80, 0, 91⟩, ⟨80, 0, 91⟩, ⟨64, 0, 75⟩,
  ⟨64, 0, 75⟩, ⟨96, 7, 93⟩, ⟨96, 7, 93⟩, ⟨96, 7, 93⟩, ⟨96, 7, 93⟩, ⟨87, 2, 94⟩,
  ⟨87, 2, 94⟩, ⟨87, 2, 94⟩, ⟨87, 2, 94⟩, ⟨87, 2, 94⟩, ⟨87, 2, 94⟩, ⟨87, 2, 94⟩
]

def triplingLowSecondaryProfile (d δ g : ℕ) : TriplingLowSecondaryReplay :=
  (triplingLowSecondaryTable[(g - 2) * 80 + 2 * d + δ]?).getD ⟨0, 0, 0⟩

set_option maxHeartbeats 18000000 in
private theorem lowSecondary_checked :
    ∀ (d : Fin 40) (δ : Fin 2) (g : Fin 3),
      (triplingLowSecondaryProfile d.val δ.val (2 + g.val)).Certified d.val (d.val + 2 + δ.val)
        (2 + g.val) := by decide

set_option maxHeartbeats 10000000 in
private theorem lowSecondary_thresholds :
    ∀ (d : Fin 40) (δ : Fin 2) (g : Fin 3),
      (triplingLowSecondaryProfile d.val δ.val (2 + g.val)).minimum ≤ 146 := by decide

/-- The checked references are usable independently of their positive-window
allowances. The replay clock is the only precision condition on the input. -/
theorem triplingLowSecondaryProfile_labelLandings {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    {d δ g s u v w : ℕ} (hd : d < 40) (hδ : δ < 2) (hg : 2 ≤ g) (hg' : g ≤ 4)
    (hv : Odd v) (hupper : 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v)
    (hsteps : 3 * v + 1 = 2 ^ (s + 1) * w)
    (hclock : (triplingLowSecondaryProfile d δ g).clock ≤ s + g + 1) :
    (P (2 ^ d * u) ↔ P (1 + 2 ^ (s + g + 1 - (triplingLowSecondaryProfile d δ g).clock) *
      (3 ^ (triplingLowSecondaryProfile d δ g).excess * w))) ∧
      (P (9 * (2 ^ d * u) - 1) ↔ P w) := by
  have he : 2 + (g - 2) = g := by omega
  have hc := lowSecondary_checked ⟨d, hd⟩ ⟨δ, hδ⟩ ⟨g - 2, by omega⟩
  change (triplingLowSecondaryProfile d δ (2 + (g - 2))).Certified d (d + 2 + δ) (2 + (g - 2)) at hc
  rw [he] at hc
  exact triplingLowSecondaryReplay_labelLandings hp (by omega) hg hv hupper hsteps hc.1 hc.2.1 hclock

/-- At effective precision two the lifted reference and the upper
cofactor meet through ordinary steps. -/
theorem triplingAgreement_of_lowSecondaryWidthTwo {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n E w : ℕ} (hw : Odd w) (hwidth : n + 2 * E = 2) :
    P (1 + 2 ^ n * (3 ^ E * w)) ↔ P w := by
  have hcases : (n = 2 ∧ E = 0) ∨ (n = 0 ∧ E = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hmerge : shortcutStep^[3] (1 + 4 * w) = shortcutStep w := by
      obtain ⟨k, rfl⟩ := hw
      rw [show 1 + 4 * (2 * k + 1) = 5 + 2 ^ 3 * k by ring, shortcutIterate_add_pow,
        show shortcutStep^[3] 5 = 2 by decide, show shortcutSlope 3 5 = 3 by decide]
      rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)]
      omega
    simpa [pow_zero, one_mul, show (2 : ℕ) ^ 2 = 4 by decide] using
      (lowSecondaryLabel hp hmerge).trans (hp w).symm
  · have he : Even (1 + 3 * w) := by
      rw [Nat.even_iff]
      have h := Nat.odd_iff.mp hw
      omega
    have hmerge : shortcutStep (1 + 3 * w) = shortcutStep w := by
      simp only [shortcutStep, ite_eq_left he, ite_eq_right (Nat.not_even_iff_odd.mpr hw)]
      rw [Nat.add_comm 1]
    have hland := (lowSecondaryLabel hp
      (show shortcutStep^[1] (1 + 3 * w) = shortcutStep w by simpa using hmerge)).trans (hp w).symm
    simpa [pow_zero, pow_one, one_mul] using hland

def TriplingLowSecondaryFreeTwoCovered (b : ℕ) : Prop :=
  ∃ d δ g s u v w : ℕ, d < 40 ∧ δ < 2 ∧ 2 ≤ g ∧ g ≤ 4 ∧ b = 2 ^ d * u ∧
    Odd v ∧ Odd w ∧ 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v ∧ 3 * v + 1 = 2 ^ (s + 1) * w ∧
    (triplingLowSecondaryProfile d δ g).clock ≤ s + g + 1 ∧
    (triplingLowSecondaryProfile d δ g).length g s = 2

theorem triplingAgreement_of_lowSecondaryFreeTwoCovered {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (h : TriplingLowSecondaryFreeTwoCovered b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, δ, g, s, u, v, w, hd, hδ, hg, hg', rfl, hv, hw, hupper, hsteps, hclock, hwidth⟩ := h
  obtain ⟨hleft, hright⟩ := triplingLowSecondaryProfile_labelLandings hp hd hδ hg hg' hv hupper hsteps hclock
  exact hleft.trans ((triplingAgreement_of_lowSecondaryWidthTwo hp hw hwidth).trans hright.symm)

theorem triplingAgreement_of_lowClockSecondary {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d δ g s u v w : ℕ} (hd : d < 40) (hδ : δ < 2) (hg : 2 ≤ g) (hg' : g ≤ 4)
    (hv : Odd v) (hw : Odd w)
    (hupper : 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v) (hsteps : 3 * v + 1 = 2 ^ (s + 1) * w)
    (hs : (triplingLowSecondaryProfile d δ g).minimum ≤ s)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have he : 2 + (g - 2) = g := by omega
  have hc := lowSecondary_checked ⟨d, hd⟩ ⟨δ, hδ⟩ ⟨g - 2, by omega⟩
  change (triplingLowSecondaryProfile d δ (2 + (g - 2))).Certified d (d + 2 + δ) (2 + (g - 2)) at hc
  rw [he] at hc
  exact triplingAgreement_of_lowSecondaryReplay hp hW (by omega) hg hv hw
    hupper hsteps hc hs hbelow

theorem triplingLowSecondaryProfile_minimum_le {d δ g : ℕ}
    (hd : d < 40) (hδ : δ < 2) (hg : 2 ≤ g) (hg' : g ≤ 4) :
    (triplingLowSecondaryProfile d δ g).minimum ≤ 146 := by
  have he : 2 + (g - 2) = g := by omega
  have hc := lowSecondary_thresholds ⟨d, hd⟩ ⟨δ, hδ⟩ ⟨g - 2, by omega⟩
  change (triplingLowSecondaryProfile d δ (2 + (g - 2))).minimum ≤ 146 at hc
  rwa [he] at hc

def TriplingLowSecondaryCovered (b : ℕ) : Prop :=
  ∃ d δ g s u v w : ℕ, d < 40 ∧ δ < 2 ∧ 2 ≤ g ∧ g ≤ 4 ∧ b = 2 ^ d * u ∧
    Odd v ∧ Odd w ∧ 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v ∧ 3 * v + 1 = 2 ^ (s + 1) * w ∧
    (triplingLowSecondaryProfile d δ g).minimum ≤ s

theorem triplingAgreement_of_lowSecondaryCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowSecondaryCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, δ, g, s, u, v, w, hd, hδ, hg, hg', rfl, hv, hw, hu, hsteps, hs⟩ := h
  exact triplingAgreement_of_lowClockSecondary hp hW hd hδ hg hg' hv hw hu hsteps hs hbelow

#print axioms triplingAgreement_of_lowSecondaryReplay
#print axioms triplingLowSecondaryReplay_labelLandings
#print axioms triplingLowSecondaryProfile_labelLandings
#print axioms triplingAgreement_of_lowSecondaryWidthTwo
#print axioms triplingAgreement_of_lowSecondaryFreeTwoCovered
#print axioms triplingAgreement_of_lowClockSecondary
#print axioms triplingLowSecondaryProfile_minimum_le
#print axioms triplingAgreement_of_lowSecondaryCovered

end CollatzConjecture
