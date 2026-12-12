import Collatz.Community.Ledger.Row314CompFiveVariableClock
import Collatz.Community.Ledger.Row314CompSixCore

/-! Row 314 own height one: linked transfer to the smaller companion-five variable-clock helper
(notes n-dfb6423c1f + erratum, n-1e8079b14a).

For `r : ℕ`, set `s = 3 + 9*r`,
- `B r = 82 + 288*(679 + 2048*s) = 1965106 + 5308416*r` (companion five),
- `D r = (16*B r + 2)/9 = 82 + 288*(12130 + 32768*r) = 3493522 + 9437184*r` (own height one),
- `C r = 82 + 288*(143 + 432*s) = 82 + 288*(1439 + 3888*r) = 414514 + 1119744*r` (companion five).

We prove the exact affine joins `T^[4](B r) = T^[8](D r)` and `T^[12](9*B r - 1) = T^[16](9*D r - 1)`
(via the upper prefixes `x = 557099 + 1679616*s` and `3*x + 2` with `x % 16 = 11`), compose with
the landed variable-clock family `Row314CompFiveVariableClock.family` to obtain
`T^[15](D r) = T^[4](C r)`, `T^[a+22](9*D r - 1) = T^[a+11](9*C r - 1)`, and `8*C r < D r`
(`2048*C r = 243*D r - 1174`), prove that every clock `a` gives a full residue class of `r`
modulo `2^(a+2)`, and instantiate `Row314CommonRank.Paid` at `D r` without touching `B`'s price:
- for any rank `W` with `W (C r) < W (D r)`,
- for any `ThreeRow314Price.weight L price mult` with `price (C r) ≤ 8 * price (D r)` and `0 < price (D r)`,
- unconditionally on the hosted common ranks `Row314OwnThreeFourFive.weight L` and
  `Row314CompSixRank.weight L`.
We also certify `rebooked_fee_obstruction`: at the Rebooked rank `Row314FlexibleCriterion.Here Shield L`
where `D ∈ Shield` has fee `2^30`, any helper fee `pC ≥ 2^65` (`Middle \ Floor`, `Keep \ (Floor ∪ Middle)`,
or `¬Keep`) fails `pC * C r < 2^30 * D r` because `D r < 9 * C r`, whereas `Floor LowDonors` (`pC = 1`)
succeeds by `paid_eight_fee`. -/

namespace CollatzConjecture.Row314OwnOneLinkedCompFive

open Row314SmallerTransfers
open ThreeRow224Price (Live)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

abbrev sOf (r : ℕ) : ℕ := 3 + 9 * r
abbrev hB (r : ℕ) : ℕ := 679 + 2048 * sOf r
abbrev hD (r : ℕ) : ℕ := 12130 + 32768 * r
abbrev hC (r : ℕ) : ℕ := 143 + 432 * sOf r

abbrev B (r : ℕ) : ℕ := 82 + 288 * hB r
abbrev D (r : ℕ) : ℕ := 82 + 288 * hD r
abbrev C (r : ℕ) : ℕ := 82 + 288 * hC r

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

theorem linear_link (r : ℕ) :
    9 * D r = 16 * B r + 2 ∧ D r = (16 * B r + 2) / 9 := by
  dsimp [B, D, hB, hD, sOf]
  omega

theorem size_ratio (r : ℕ) :
    2048 * C r = 243 * D r - 1174 ∧ 8 * C r < D r ∧ D r < 9 * C r := by
  dsimp [C, D, hC, hD, sOf]
  omega

theorem lower_BD (r : ℕ) :
    shortcutStep^[4] (B r) = shortcutStep^[8] (D r) := by
  let b : TriplingLowerAffineForm := ⟨1965106, 5308416⟩
  let d : TriplingLowerAffineForm := ⟨3493522, 9437184⟩
  have eb : B r = b.value r := by dsimp [B, hB, sOf, b, TriplingLowerAffineForm.value]; omega
  have ed : D r = d.value r := by dsimp [D, hD, d, TriplingLowerAffineForm.value]; omega
  rw [eb, ed]
  exact joinEq (i := 4) (j := 8) (by decide +kernel) r

theorem upper_prefix_B (r : ℕ) :
    shortcutStep^[8] (9 * B r - 1) = 557099 + 1679616 * sOf r := by
  let b : TriplingLowerAffineForm := ⟨1965106, 5308416⟩
  let x : TriplingLowerAffineForm := ⟨5595947, 15116544⟩
  have eb : B r = b.value r := by dsimp [B, hB, sOf, b, TriplingLowerAffineForm.value]; omega
  have ex : 557099 + 1679616 * sOf r = x.value r := by
    dsimp [sOf, x, TriplingLowerAffineForm.value]; omega
  rw [eb, ex, ← upper_value (a := b) (by decide) r]
  exact joinEq (i := 8) (j := 0) (by decide +kernel) r

theorem upper_prefix_D (r : ℕ) :
    shortcutStep^[12] (9 * D r - 1) = 3 * (557099 + 1679616 * sOf r) + 2 := by
  let d : TriplingLowerAffineForm := ⟨3493522, 9437184⟩
  let y : TriplingLowerAffineForm := ⟨16787843, 45349632⟩
  have ed : D r = d.value r := by dsimp [D, hD, d, TriplingLowerAffineForm.value]; omega
  have ey : 3 * (557099 + 1679616 * sOf r) + 2 = y.value r := by
    dsimp [sOf, y, TriplingLowerAffineForm.value]; omega
  rw [ed, ey, ← upper_value (a := d) (by decide) r]
  exact joinEq (i := 12) (j := 0) (by decide +kernel) r

theorem upper_prefix_mod16 (r : ℕ) :
    (557099 + 1679616 * sOf r) % 16 = 11 := by
  dsimp [sOf]
  omega

/-- Upper join `T^[12](9*B r - 1) = T^[16](9*D r - 1)`, proved from the `x` / `3*x+2` prefixes
with `x ≡ 11 (mod 16)` via two odd twin steps (`twin 2`) followed by the two-step merge (`merge`). -/
theorem upper_BD (r : ℕ) :
    shortcutStep^[12] (9 * B r - 1) = shortcutStep^[16] (9 * D r - 1) := by
  let x := 557099 + 1679616 * sOf r
  let u := 4 * (x / 16) + 3
  have hxmod : x % 16 = 11 := upper_prefix_mod16 r
  have hxu : x = 2 ^ 2 * u - 1 := by dsimp [u]; omega
  obtain ⟨t1, t2⟩ := Row314CompFiveVariableClock.twin 2 u (by dsimp [u]; omega)
  have hmod4 : (3 ^ 2 * u - 1) % 4 = 2 := by dsimp [u]; omega
  have hm := Row314CompFiveVariableClock.merge hmod4
  rw [show (12 : ℕ) = (2 + 2) + 8 by decide, show (16 : ℕ) = (2 + 2) + 12 by decide,
    Function.iterate_add_apply shortcutStep (2 + 2) 8,
    Function.iterate_add_apply shortcutStep (2 + 2) 12,
    upper_prefix_B r, upper_prefix_D r]
  change shortcutStep^[2 + 2] x = shortcutStep^[2 + 2] (3 * x + 2)
  rw [hxu, Function.iterate_add_apply shortcutStep 2 2,
    Function.iterate_add_apply shortcutStep 2 2, t1, t2]
  exact hm.symm

/-- Composed lower join `T^[15](D r) = T^[4](C r)` for every `r`. -/
theorem lower_DC (r : ℕ) :
    shortcutStep^[15] (D r) = shortcutStep^[4] (C r) := by
  rw [show (15 : ℕ) = 7 + 8 by decide, Function.iterate_add_apply shortcutStep 7 8,
    ← lower_BD r, ← Function.iterate_add_apply shortcutStep 7 4]
  exact Row314CompFiveVariableClock.lower (sOf r)

/-- Composed variable-clock family linking own-height-one `D r` directly to companion-five `C r`:
lower clocks `15/4`, upper clocks `(a+22)/(a+11)`, and `8 * C r < D r`. -/
theorem family (r a u : ℕ) (hu : 58756 + 177147 * sOf r + 1 = 2 ^ a * u) (h3 : (3 ^ a * u) % 4 = 3) :
    shortcutStep^[15] (D r) = shortcutStep^[4] (C r) ∧
    shortcutStep^[a + 22] (9 * D r - 1) = shortcutStep^[a + 11] (9 * C r - 1) ∧
    8 * C r < D r := by
  obtain ⟨_, hiBC, _⟩ := Row314CompFiveVariableClock.family (sOf r) a u hu h3
  refine ⟨lower_DC r, ?_, (size_ratio r).2.1⟩
  rw [show a + 22 = (a + 6) + 16 by omega,
    Function.iterate_add_apply shortcutStep (a + 6) 16,
    ← upper_BD r,
    ← Function.iterate_add_apply shortcutStep (a + 6) 12,
    show a + 6 + 12 = a + 18 by omega]
  exact hiBC

/-- For every clock `a`, a full residue class of `r` modulo `2^(a+2)` satisfies the variable-clock
hypothesis on `s = 3 + 9*r` (since `9 * 177147 = 1594323` is odd). -/
theorem residue_r (a : ℕ) : ∃ r0 < 2 ^ (a + 2), ∀ r, r % 2 ^ (a + 2) = r0 →
    ∃ u, 58756 + 177147 * sOf r + 1 = 2 ^ a * u ∧ (3 ^ a * u) % 4 = 3 := by
  obtain ⟨v, hv4, hv⟩ : ∃ v, v < 4 ∧ (3 ^ a * v) % 4 = 3 := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' a
    · refine ⟨3, by norm_num, ?_⟩
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod]; norm_num
    · refine ⟨1, by norm_num, ?_⟩
      rw [mul_one, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have : NeZero (2 ^ (a + 2)) := ⟨by positivity⟩
  have hcop : Nat.Coprime 1594323 (2 ^ (a + 2)) := Nat.Coprime.pow_right _ (by norm_num)
  let U := ZMod.unitOfCoprime 1594323 hcop
  let Ui : ZMod (2 ^ (a + 2)) := ((U⁻¹ : (ZMod (2 ^ (a + 2)))ˣ) : ZMod (2 ^ (a + 2)))
  let X : ZMod (2 ^ (a + 2)) := ((2 ^ a * v : ℕ) : ZMod (2 ^ (a + 2)))
  let z : ZMod (2 ^ (a + 2)) := (X - 590198) * Ui
  have hU : (1594323 : ZMod (2 ^ (a + 2))) * Ui = 1 := by
    have h := U.mul_inv
    rw [ZMod.coe_unitOfCoprime] at h
    exact_mod_cast h
  have hz : (1594323 : ZMod (2 ^ (a + 2))) * z = X - 590198 := by
    calc (1594323 : ZMod (2 ^ (a + 2))) * z = (X - 590198) * (1594323 * Ui) := by ring
      _ = X - 590198 := by rw [hU, mul_one]
  refine ⟨z.val, ZMod.val_lt z, fun r hr => ?_⟩
  have hr' : ((r : ℕ) : ZMod (2 ^ (a + 2))) = z := by
    rw [← ZMod.natCast_mod, hr, ZMod.natCast_zmod_val]
  have hlin : 58756 + 177147 * sOf r + 1 = 590198 + 1594323 * r := by dsimp [sOf]; omega
  rw [hlin]
  have hcast : ((590198 + 1594323 * r : ℕ) : ZMod (2 ^ (a + 2))) = X := by
    push_cast
    rw [hr', hz]
    ring
  have hlt : 2 ^ a * v < 2 ^ (a + 2) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_eq hv4 (by norm_num)) (by positivity)
  have hmod : (590198 + 1594323 * r) % 2 ^ (a + 2) = 2 ^ a * v := by
    have h := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at h
    exact h
  have hm4 : 2 ^ (a + 2) = 2 ^ a * 4 := by rw [pow_add]; norm_num
  refine ⟨4 * ((590198 + 1594323 * r) / 2 ^ (a + 2)) + v, ?_, ?_⟩
  · have h := Nat.div_add_mod (590198 + 1594323 * r) (2 ^ (a + 2))
    rw [hmod] at h
    calc 590198 + 1594323 * r
        = 2 ^ (a + 2) * ((590198 + 1594323 * r) / 2 ^ (a + 2)) + 2 ^ a * v := h.symm
      _ = 2 ^ a * (4 * ((590198 + 1594323 * r) / 2 ^ (a + 2)) + v) := by rw [hm4]; ring
  · rw [show 3 ^ a * (4 * ((590198 + 1594323 * r) / 2 ^ (a + 2)) + v) =
          3 ^ a * v + 4 * (3 ^ a * ((590198 + 1594323 * r) / 2 ^ (a + 2))) by ring,
        Nat.add_mul_mod_self_left]
    exact hv

theorem family_residue (a : ℕ) : ∃ r0 < 2 ^ (a + 2), ∀ r, r % 2 ^ (a + 2) = r0 →
    shortcutStep^[15] (D r) = shortcutStep^[4] (C r) ∧
    shortcutStep^[a + 22] (9 * D r - 1) = shortcutStep^[a + 11] (9 * C r - 1) ∧
    8 * C r < D r := by
  obtain ⟨r0, hr0, hall⟩ := residue_r a
  refine ⟨r0, hr0, fun r hr => ?_⟩
  obtain ⟨u, hu, h3⟩ := hall r hr
  exact family r a u hu h3

theorem helper_live (r : ℕ) : Live (C r) :=
  Row314CompFiveVariableClock.helper_live (sOf r)

theorem descends (r a u : ℕ) (hu : 58756 + 177147 * sOf r + 1 = 2 ^ a * u) (h3 : (3 ^ a * u) % 4 = 3) :
    Descends (D r) := by
  obtain ⟨lo, hi, hlt⟩ := family r a u hu h3
  exact ⟨C r, by dsimp [C, hC, sOf]; omega, by omega, by dsimp [C, hC, sOf]; omega,
    helper_live r, ⟨15, 4, lo⟩, ⟨a + 22, a + 11, hi⟩⟩

/-- `Row314CommonRank.Paid` clause 3 at the own-height-one caller `D r`, for any rank `W`
with `W (C r) < W (D r)`. The price of `B r` is never used or changed. -/
theorem paid {W : ℕ → ℕ} (r a u : ℕ)
    (hu : 58756 + 177147 * sOf r + 1 = 2 ^ a * u) (h3 : (3 ^ a * u) % 4 = 3)
    (order : W (C r) < W (D r)) :
    Row314CommonRank.Paid W (hD r) := by
  obtain ⟨lo, hi, _⟩ := family r a u hu h3
  exact Or.inr (Or.inr (Or.inl ⟨C r, by dsimp [C, hC, sOf]; omega,
    by dsimp [C, hC, sOf]; omega, order, ⟨15, 4, lo⟩, ⟨a + 22, a + 11, hi⟩⟩))

/-- At any `ThreeRow314Price.weight`, the order reduces to `price (C r) * C r < price (D r) * D r`. -/
theorem paid_fee {L mult : ℕ} {price : ℕ → ℕ} (r a u : ℕ)
    (hu : 58756 + 177147 * sOf r + 1 = 2 ^ a * u) (h3 : (3 ^ a * u) % 4 = 3)
    (guard : Row314CommonRank.Guard (hD r))
    (fee : price (C r) * C r < price (D r) * D r) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hD r) := by
  have liveD : Live (D r) :=
    ⟨Or.inr (Or.inr ⟨hD r, rfl, guard⟩), Or.inr (by dsimp [D, hD]; omega)⟩
  apply paid r a u hu h3
  rw [ThreeRow314Price.at_open314 (helper_live r) (by dsimp [C, hC, sOf]; omega),
    ThreeRow314Price.at_open314 liveD (by dsimp [D, hD]; omega)]
  exact fee

/-- Factor-8 fee budget: `Paid` holds whenever `price (C r) ≤ 8 * price (D r)` and `0 < price (D r)`.
Covers both flat-fee ranks (`price C = price D = 1`) and the Rebooked `Floor LowDonors` tier
(`price C = 1`, `price D = 2^30`). -/
theorem paid_eight_fee {L mult : ℕ} {price : ℕ → ℕ} (r a u : ℕ)
    (hu : 58756 + 177147 * sOf r + 1 = 2 ^ a * u) (h3 : (3 ^ a * u) % 4 = 3)
    (guard : Row314CommonRank.Guard (hD r))
    (le : price (C r) ≤ 8 * price (D r)) (pos : 0 < price (D r)) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hD r) := by
  have hlt : 8 * C r < D r := (size_ratio r).2.1
  apply paid_fee r a u hu h3 guard
  calc price (C r) * C r
      ≤ (8 * price (D r)) * C r := Nat.mul_le_mul_right _ le
    _ = price (D r) * (8 * C r) := by ring
    _ < price (D r) * D r := Nat.mul_lt_mul_of_pos_left hlt pos

/-- Exact Rebooked-rank tier obstruction at `D ∈ Shield` (fee `low = 2^30`): since `D r < 9 * C r`,
every helper fee `pC ≥ 2^65` (`Middle \ Floor` = `2^65`, `Keep \ (Floor ∪ Middle)` = `2^94`,
`¬Keep` = `highCharge`) fails `pC * C r < 2^30 * D r`. -/
theorem rebooked_fee_obstruction (r : ℕ) {pC : ℕ} (hi : 2 ^ 65 ≤ pC) :
    ¬ (pC * C r < 2 ^ 30 * D r) := by
  have hlt : D r < 9 * C r := (size_ratio r).2.2
  have h2 : 2 ^ 30 * 9 ≤ pC := le_trans (by norm_num) hi
  have h3 : 2 ^ 30 * D r < 2 ^ 30 * (9 * C r) := Nat.mul_lt_mul_of_pos_left hlt (by norm_num)
  have h4 : 2 ^ 30 * (9 * C r) ≤ pC * C r := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h2
  omega

/-- Direct instantiation on the hosted rank `Row314OwnThreeFourFive.weight L` (flat fee 1 on both
`C r` and `D r`). -/
theorem paid_ownThreeFourFive (L r a u : ℕ)
    (hu : 58756 + 177147 * sOf r + 1 = 2 ^ a * u) (h3 : (3 ^ a * u) % 4 = 3)
    (guard : Row314CommonRank.Guard (hD r)) :
    Row314CommonRank.Paid (Row314OwnThreeFourFive.weight L) (hD r) := by
  have hC1 : Row314OwnThreeFourFive.price (C r) = 1 := by
    unfold Row314OwnThreeFourFive.price Row314OwnThreeFourFive.Raised
    simp only [show ¬((C r) % 2304 = 1522 ∨ (C r) % 4608 = 370 ∨ (C r) % 9216 = 2674 ∨
      (C r) % 9437184 = 6010930) by dsimp [C, hC, sOf]; omega, ↓reduceIte]
  have hD1 : Row314OwnThreeFourFive.price (D r) = 1 := by
    unfold Row314OwnThreeFourFive.price Row314OwnThreeFourFive.Raised
    simp only [show ¬((D r) % 2304 = 1522 ∨ (D r) % 4608 = 370 ∨ (D r) % 9216 = 2674 ∨
      (D r) % 9437184 = 6010930) by dsimp [D, hD]; omega, ↓reduceIte]
  exact paid_eight_fee r a u hu h3 guard (by rw [hC1, hD1]; decide) (by rw [hD1]; decide)

/-- Direct instantiation on `Row314CompSixRank.weight L` (the rank of `Row314CompSixCuts.open_steps_iff_two`,
flat fee 1 on both `C r` and `D r`). -/
theorem paid_compSixRank (L r a u : ℕ)
    (hu : 58756 + 177147 * sOf r + 1 = 2 ^ a * u) (h3 : (3 ^ a * u) % 4 = 3)
    (guard : Row314CommonRank.Guard (hD r)) :
    Row314CommonRank.Paid (Row314CompSixRank.weight L) (hD r) := by
  have hC1 : Row314CompSixRank.price (C r) = 1 := by
    unfold Row314CompSixRank.price Row314OwnThreeFourFive.Raised
    simp only [show ¬((C r) % 2304 = 1522 ∨ (C r) % 4608 = 370 ∨ (C r) % 9216 = 2674 ∨
      (C r) % 9437184 = 6010930) by dsimp [C, hC, sOf]; omega,
      show ¬((C r) % 4608 = 946) by dsimp [C, hC, sOf]; omega, ↓reduceIte]
  have hD1 : Row314CompSixRank.price (D r) = 1 := by
    unfold Row314CompSixRank.price Row314OwnThreeFourFive.Raised
    simp only [show ¬((D r) % 2304 = 1522 ∨ (D r) % 4608 = 370 ∨ (D r) % 9216 = 2674 ∨
      (D r) % 9437184 = 6010930) by dsimp [D, hD]; omega,
      show ¬((D r) % 4608 = 946) by dsimp [D, hD]; omega, ↓reduceIte]
  exact paid_eight_fee r a u hu h3 guard (by rw [hC1, hD1]; decide) (by rw [hD1]; decide)

/-- Explicit `a = 1` specialization (`r = 4 + 8*q`, `s = 39 + 72*q`, `h_D = 143202 + 262144*q`,
`h_C = 16991 + 31104*q`, clocks `15/4` and `23/12`). -/
theorem case_a1 (q : ℕ) :
    shortcutStep^[15] (82 + 288 * (143202 + 262144 * q)) =
      shortcutStep^[4] (82 + 288 * (16991 + 31104 * q)) ∧
    shortcutStep^[23] (9 * (82 + 288 * (143202 + 262144 * q)) - 1) =
      shortcutStep^[12] (9 * (82 + 288 * (16991 + 31104 * q)) - 1) ∧
    8 * (82 + 288 * (16991 + 31104 * q)) < 82 + 288 * (143202 + 262144 * q) := by
  have h := family (4 + 8 * q) 1 (3483745 + 6377292 * q) (by dsimp [sOf]; omega) (by omega)
  simpa only [D, C, hD, hC, sOf,
    show 12130 + 32768 * (4 + 8 * q) = 143202 + 262144 * q by omega,
    show 143 + 432 * (3 + 9 * (4 + 8 * q)) = 16991 + 31104 * q by omega] using h

#print axioms linear_link
#print axioms size_ratio
#print axioms lower_BD
#print axioms upper_prefix_B
#print axioms upper_prefix_D
#print axioms upper_BD
#print axioms lower_DC
#print axioms family
#print axioms residue_r
#print axioms family_residue
#print axioms descends
#print axioms paid
#print axioms paid_fee
#print axioms paid_eight_fee
#print axioms rebooked_fee_obstruction
#print axioms paid_ownThreeFourFive
#print axioms paid_compSixRank
#print axioms case_a1

end CollatzConjecture.Row314OwnOneLinkedCompFive
