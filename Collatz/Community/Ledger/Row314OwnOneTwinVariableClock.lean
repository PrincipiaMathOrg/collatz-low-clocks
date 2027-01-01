import Collatz.Community.Ledger.Row314CompFiveTwinAutomaton

/-! # Own-Height-One Variable-Clock Twin Automaton (`h = 98 + 128*t → c_h = 55 + 72*t`) & Exact Smaller Transfers

Targets the own-height-one Shield callback (`h` even, `parent h = 82 + 288 * h`) of
`Row314TwoFamilyFootprints` and `Row314TwoFamilyIndependentFootprints`:

1. **Master own-1 → companion-5 variable-clock family** (`h = 98 + 128 * t → c_h = 55 + 72 * t`):
   - `c_h = 55 + 72 * t ≡ 7 (mod 8)` is companion-five and **1.78× physically smaller** (`c_h < h`).
   - Lower arm: `T^8(parent h) = T^4(parent c_h)` identically for every `t : ℕ`.
   - Upper arm: `T^9(9*parent h - 1) = 40303 + 52488 * t` and
     `T^5(9*parent c_h - 1) = 3 * (40303 + 52488 * t) - 1`.
   - Since `40303 + 52488 * t ≡ 3 (mod 4)` for **100% of `t`**, `twin_minus1_flip` sends every `t`
     into `TwinPlus2` at `w = 30227 + 2 * 19683 * t` (odd half-slope `3^9`), so `o98_residue`
     yields a full residue class `t mod 2^(a + 2)` (i.e. `h mod 2^(a + 9)`) for **EVERY `a : ℕ`**
     (covering `h ≡ 226 mod 512`, `610 mod 1024`, `1890 mod 2048`, `866 mod 4096`, `2914 mod 8192`,
     ..., total density `1/2` of `h ≡ 98 mod 128` at stage 1, plus arbitrary-depth `TwinMinus1Merges`!).
   - Discharges `Row314CommonRank.Paid (ThreeRow314Price.weight L price mult)` whenever
     `price (parent c_h) ≤ price (parent h)` (automatic whenever a Shield caller calls a Floor or
     Middle companion-five helper).

2. **Two 100%-exact fixed-clock physically smaller own-1 → own-1 transfers**:
   - `h = 810 + 2048 * s → c_h = 192 + 486 * s` (`lo=(14,4)`, `up=(13,3)`, 4.21× smaller)
   - `h = 1894 + 4096 * s → c_h = 674 + 1458 * s` (`lo=(15,4)`, `up=(11,0)`, 2.81× smaller)
-/

namespace CollatzConjecture.Row314OwnOneTwinVariableClock

open Function
open Row314CommonRank (parent Guard Paid)
open Row314SmallerTransfers (Meets Descends)
open ThreeRow224Price (Live)
open Row314CompFiveTwinAutomaton
  (TwinPlus2Merges TwinMinus1Merges twinPlus2_eq twinMinus1_eq
   exists_plus2_residue exists_plus2_residue_half exists_minus1_residue comp5_live)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

/-- Every own-height-one index `h` (`h % 2 = 0`) automatically satisfies `Row314CommonRank.Guard h`. -/
theorem own1_guard {h : ℕ} (hh : h % 2 = 0) : Guard h := by
  rintro (⟨z, hz⟩ | ⟨z, hz⟩ | ⟨g, w, hw, _⟩)
  · change 46 + 162 * h = 64 * z at hz; omega
  · change 56 + 216 * h = 128 * z at hz; omega
  · have hdvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := hdvd
    rw [hz] at hw
    change 3 * (82 + 288 * h) = 278 + 4194304 * z at hw
    omega

theorem own1_live {h : ℕ} (hh : h % 2 = 0) : Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, own1_guard hh⟩), Or.inr (by unfold parent; omega)⟩

theorem own1_paid_same_fee {L mult : ℕ} {price : ℕ → ℕ} {hB hC : ℕ}
    (hhB : hB % 2 = 0) (liveC : Live (parent hC)) (hlt : hC < hB)
    (le : price (parent hC) ≤ price (parent hB))
    (pos : 0 < price (parent hB))
    (lo : Meets (parent hB) (parent hC))
    (hi : Meets (9 * parent hB - 1) (9 * parent hC - 1)) :
    Paid (ThreeRow314Price.weight L price mult) hB := by
  refine Or.inr (Or.inr (Or.inl ⟨parent hC, by unfold parent; omega,
    by unfold parent; omega, ?_, lo, hi⟩))
  rw [ThreeRow314Price.at_open314 liveC (by unfold parent; omega),
      ThreeRow314Price.at_open314 (own1_live hhB) (by unfold parent; omega)]
  calc price (parent hC) * parent hC
      ≤ price (parent hB) * parent hC := Nat.mul_le_mul_right _ le
    _ < price (parent hB) * parent hB :=
        Nat.mul_lt_mul_of_pos_left (by unfold parent; omega) pos

/-! ## Section 1: Master Own-1 → Comp-5 Variable-Clock Family (`h = 98 + 128 * t → c_h = 55 + 72 * t`) -/

theorem o98_lower (t : ℕ) :
    shortcutStep^[8] (parent (98 + 128 * t)) = shortcutStep^[4] (parent (55 + 72 * t)) := by
  let a : TriplingLowerAffineForm := ⟨28306, 36864⟩
  let c : TriplingLowerAffineForm := ⟨15922, 20736⟩
  have ea : parent (98 + 128 * t) = a.value t := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (55 + 72 * t) = c.value t := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 8) (j := 4) (by decide +kernel) t

theorem o98_upper (t : ℕ) :
    shortcutStep^[9] (9 * parent (98 + 128 * t) - 1) = 40303 + 52488 * t ∧
    shortcutStep^[5] (9 * parent (55 + 72 * t) - 1) = 3 * (40303 + 52488 * t) - 1 := by
  let a : TriplingLowerAffineForm := ⟨28306, 36864⟩
  let c : TriplingLowerAffineForm := ⟨15922, 20736⟩
  let y : TriplingLowerAffineForm := ⟨40303, 52488⟩
  let y3 : TriplingLowerAffineForm := ⟨120908, 157464⟩
  constructor
  · have ea : parent (98 + 128 * t) = a.value t := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
    have ey : 40303 + 52488 * t = y.value t := rfl
    rw [ea, ey, ← upper_value (a := a) (by decide) t]
    exact joinEq (i := 9) (j := 0) (by decide +kernel) t
  · have ec : parent (55 + 72 * t) = c.value t := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
    have ey : 3 * (40303 + 52488 * t) - 1 = y3.value t := by dsimp [y3, TriplingLowerAffineForm.value]; omega
    rw [ec, ey, ← upper_value (a := c) (by decide) t]
    exact joinEq (i := 5) (j := 0) (by decide +kernel) t

theorem o98_paid {L mult : ℕ} {price : ℕ → ℕ} (t : ℕ)
    (hm : TwinMinus1Merges (40303 + 52488 * t))
    (le : price (parent (55 + 72 * t)) ≤ price (parent (98 + 128 * t)))
    (pos : 0 < price (parent (98 + 128 * t))) :
    Paid (ThreeRow314Price.weight L price mult) (98 + 128 * t) := by
  obtain ⟨k, hk⟩ := twinMinus1_eq hm
  exact own1_paid_same_fee (by omega) (comp5_live (by omega)) (by omega) le pos
    ⟨8, 4, o98_lower t⟩
    ⟨k + 9, k + 5, by
      rw [iterate_add_apply shortcutStep k 9, iterate_add_apply shortcutStep k 5,
          (o98_upper t).1, (o98_upper t).2, hk.symm]⟩

/-- For EVERY `a : ℕ`, a full residue class `t mod 2^(a + 2)` (i.e. `h mod 2^(a + 9)`) satisfies
`TwinMinus1Merges (40303 + 52488 * t)` via immediate 2-step flip to `TwinPlus2`. -/
theorem o98_residue (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ t, t % 2 ^ (a + 2) = r →
      TwinMinus1Merges (40303 + 52488 * t) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_residue_half (c := 30227) (d' := 19683) (by decide) (by decide) a
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨u, hu, h3⟩ := hall t ht
  refine TwinMinus1Merges.toPlus2 (b := 0) (m := 40302 + 52488 * t)
    (j := 10075 + 13122 * t) (by ring) (by ring) ?_
  have hw : 3 * (10075 + 13122 * t) + 2 = 30227 + 2 * 19683 * t := by ring
  rw [hw]
  exact TwinPlus2Merges.stop hu h3

/-! ## Section 2: Exact Fixed-Clock Physically Smaller Own-1 → Own-1 Transfers -/

theorem o810_lower (s : ℕ) :
    shortcutStep^[14] (parent (810 + 2048 * s)) = shortcutStep^[4] (parent (192 + 486 * s)) := by
  let a : TriplingLowerAffineForm := ⟨233362, 589824⟩
  let c : TriplingLowerAffineForm := ⟨55378, 139968⟩
  have ea : parent (810 + 2048 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (192 + 486 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 14) (j := 4) (by decide +kernel) s

theorem o810_upper (s : ℕ) :
    shortcutStep^[13] (9 * parent (810 + 2048 * s) - 1) =
      shortcutStep^[3] (9 * parent (192 + 486 * s) - 1) := by
  let a : TriplingLowerAffineForm := ⟨233362, 589824⟩
  let c : TriplingLowerAffineForm := ⟨55378, 139968⟩
  have ea : parent (810 + 2048 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (192 + 486 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec, ← upper_value (a := a) (by decide) s, ← upper_value (a := c) (by decide) s]
  exact joinEq (i := 13) (j := 3) (by decide +kernel) s

theorem o810_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (le : price (parent (192 + 486 * s)) ≤ price (parent (810 + 2048 * s)))
    (pos : 0 < price (parent (810 + 2048 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (810 + 2048 * s) :=
  own1_paid_same_fee (by omega) (own1_live (by omega)) (by omega) le pos
    ⟨14, 4, o810_lower s⟩ ⟨13, 3, o810_upper s⟩

theorem o1894_lower (s : ℕ) :
    shortcutStep^[15] (parent (1894 + 4096 * s)) = shortcutStep^[4] (parent (674 + 1458 * s)) := by
  let a : TriplingLowerAffineForm := ⟨545554, 1179648⟩
  let c : TriplingLowerAffineForm := ⟨194194, 419904⟩
  have ea : parent (1894 + 4096 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (674 + 1458 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 15) (j := 4) (by decide +kernel) s

theorem o1894_upper (s : ℕ) :
    shortcutStep^[11] (9 * parent (1894 + 4096 * s) - 1) =
      shortcutStep^[0] (9 * parent (674 + 1458 * s) - 1) := by
  let a : TriplingLowerAffineForm := ⟨545554, 1179648⟩
  let c : TriplingLowerAffineForm := ⟨194194, 419904⟩
  have ea : parent (1894 + 4096 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (674 + 1458 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec, ← upper_value (a := a) (by decide) s, ← upper_value (a := c) (by decide) s]
  exact joinEq (i := 11) (j := 0) (by decide +kernel) s

theorem o1894_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (le : price (parent (674 + 1458 * s)) ≤ price (parent (1894 + 4096 * s)))
    (pos : 0 < price (parent (1894 + 4096 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (1894 + 4096 * s) :=
  own1_paid_same_fee (by omega) (own1_live (by omega)) (by omega) le pos
    ⟨15, 4, o1894_lower s⟩ ⟨11, 0, o1894_upper s⟩

/-! ## Section 3: Cross-Tier Companion-Five Middle → Smaller Own-1 Variable-Clock Families -/

theorem comp5_to_own1_paid {L mult : ℕ} {price : ℕ → ℕ} {hB hC : ℕ}
    (hhB : hB % 8 = 7) (hhC : hC % 2 = 0) (hlt : hC < hB)
    (le : price (parent hC) ≤ price (parent hB))
    (pos : 0 < price (parent hB))
    (lo : Meets (parent hB) (parent hC))
    (hi : Meets (9 * parent hB - 1) (9 * parent hC - 1)) :
    Paid (ThreeRow314Price.weight L price mult) hB := by
  refine Or.inr (Or.inr (Or.inl ⟨parent hC, by unfold parent; omega,
    by unfold parent; omega, ?_, lo, hi⟩))
  rw [ThreeRow314Price.at_open314 (own1_live hhC) (by unfold parent; omega),
      ThreeRow314Price.at_open314 (comp5_live hhB) (by unfold parent; omega)]
  calc price (parent hC) * parent hC
      ≤ price (parent hB) * parent hC := Nat.mul_le_mul_right _ le
    _ < price (parent hB) * parent hB :=
        Nat.mul_lt_mul_of_pos_left (by unfold parent; omega) pos

-- ### Cross-Tier Family 1: `h = 2855 + 8192 * s → c_h = 602 + 1728 * s` (`3Y + 2`, 4.74× smaller own-1)

theorem c2855_lower (s : ℕ) :
    shortcutStep^[11] (parent (2855 + 8192 * s)) = shortcutStep^[4] (parent (602 + 1728 * s)) := by
  let a : TriplingLowerAffineForm := ⟨822322, 2359296⟩
  let c : TriplingLowerAffineForm := ⟨173458, 497664⟩
  have ea : parent (2855 + 8192 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (602 + 1728 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 11) (j := 4) (by decide +kernel) s

theorem c2855_upper (s : ℕ) :
    shortcutStep^[18] (9 * parent (2855 + 8192 * s) - 1) = 3 * (185231 + 531441 * s) + 2 ∧
    shortcutStep^[11] (9 * parent (602 + 1728 * s) - 1) = 185231 + 531441 * s := by
  let a : TriplingLowerAffineForm := ⟨822322, 2359296⟩
  let c : TriplingLowerAffineForm := ⟨173458, 497664⟩
  let y : TriplingLowerAffineForm := ⟨185231, 531441⟩
  let y3 : TriplingLowerAffineForm := ⟨555695, 1594323⟩
  constructor
  · have ea : parent (2855 + 8192 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
    have ey : 3 * (185231 + 531441 * s) + 2 = y3.value s := by dsimp [y3, TriplingLowerAffineForm.value]; omega
    rw [ea, ey, ← upper_value (a := a) (by decide) s]
    exact joinEq (i := 18) (j := 0) (by decide +kernel) s
  · have ec : parent (602 + 1728 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
    have ey : 185231 + 531441 * s = y.value s := rfl
    rw [ec, ey, ← upper_value (a := c) (by decide) s]
    exact joinEq (i := 11) (j := 0) (by decide +kernel) s

theorem c2855_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (hm : TwinPlus2Merges (185231 + 531441 * s))
    (le : price (parent (602 + 1728 * s)) ≤ price (parent (2855 + 8192 * s)))
    (pos : 0 < price (parent (2855 + 8192 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (2855 + 8192 * s) := by
  obtain ⟨k, hk⟩ := twinPlus2_eq hm
  exact comp5_to_own1_paid (by omega) (by omega) (by omega) le pos
    ⟨11, 4, c2855_lower s⟩
    ⟨k + 18, k + 11, by
      rw [iterate_add_apply shortcutStep k 18, iterate_add_apply shortcutStep k 11,
          (c2855_upper s).1, (c2855_upper s).2, hk]⟩

theorem c2855_residue (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ s, s % 2 ^ (a + 2) = r → TwinPlus2Merges (185231 + 531441 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := 185231) (d := 531441) (by decide) a
  exact ⟨r, hr, fun s hs => let ⟨_, hu, h3⟩ := hall s hs; TwinPlus2Merges.stop hu h3⟩

-- ### Cross-Tier Family 2: `h = 6951 + 8192 * s → c_h = 1466 + 1728 * s` (`inv3Y - 1`, 4.74× smaller own-1)

theorem c6951_lower (s : ℕ) :
    shortcutStep^[11] (parent (6951 + 8192 * s)) = shortcutStep^[4] (parent (1466 + 1728 * s)) := by
  let a : TriplingLowerAffineForm := ⟨2001970, 2359296⟩
  let c : TriplingLowerAffineForm := ⟨422290, 497664⟩
  have ea : parent (6951 + 8192 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (1466 + 1728 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 11) (j := 4) (by decide +kernel) s

theorem c6951_upper (s : ℕ) :
    shortcutStep^[18] (9 * parent (6951 + 8192 * s) - 1) = 450952 + 531441 * s ∧
    shortcutStep^[11] (9 * parent (1466 + 1728 * s) - 1) = 3 * (450952 + 531441 * s) - 1 := by
  let a : TriplingLowerAffineForm := ⟨2001970, 2359296⟩
  let c : TriplingLowerAffineForm := ⟨422290, 497664⟩
  let y : TriplingLowerAffineForm := ⟨450952, 531441⟩
  let y3 : TriplingLowerAffineForm := ⟨1352855, 1594323⟩
  constructor
  · have ea : parent (6951 + 8192 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
    have ey : 450952 + 531441 * s = y.value s := rfl
    rw [ea, ey, ← upper_value (a := a) (by decide) s]
    exact joinEq (i := 18) (j := 0) (by decide +kernel) s
  · have ec : parent (1466 + 1728 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
    have ey : 3 * (450952 + 531441 * s) - 1 = y3.value s := by dsimp [y3, TriplingLowerAffineForm.value]; omega
    rw [ec, ey, ← upper_value (a := c) (by decide) s]
    exact joinEq (i := 11) (j := 0) (by decide +kernel) s

theorem c6951_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (hm : TwinMinus1Merges (450952 + 531441 * s))
    (le : price (parent (1466 + 1728 * s)) ≤ price (parent (6951 + 8192 * s)))
    (pos : 0 < price (parent (6951 + 8192 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (6951 + 8192 * s) := by
  obtain ⟨k, hk⟩ := twinMinus1_eq hm
  exact comp5_to_own1_paid (by omega) (by omega) (by omega) le pos
    ⟨11, 4, c6951_lower s⟩
    ⟨k + 18, k + 11, by
      rw [iterate_add_apply shortcutStep k 18, iterate_add_apply shortcutStep k 11,
          (c6951_upper s).1, (c6951_upper s).2, hk.symm]⟩

theorem c6951_residue (b a : ℕ) :
    ∃ r < 2 ^ (2 * b + a + 4), ∀ s, s % 2 ^ (2 * b + a + 4) = r →
      TwinMinus1Merges (450952 + 531441 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := 450952) (d := 531441) (by decide) b a
  exact ⟨r, hr, fun s hs =>
    let ⟨_, _, _, hm, hj, hu, h3⟩ := hall s hs
    TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3)⟩

#print axioms o98_paid
#print axioms o98_residue
#print axioms o810_paid
#print axioms o1894_paid
#print axioms c2855_paid
#print axioms c2855_residue
#print axioms c6951_paid
#print axioms c6951_residue

end CollatzConjecture.Row314OwnOneTwinVariableClock
