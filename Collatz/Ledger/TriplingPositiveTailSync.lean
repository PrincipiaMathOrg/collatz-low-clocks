import Mathlib.Data.Fintype.Pigeonhole
import Collatz.Ledger.TriplingUpperPrefixZero
import Collatz.Ledger.GapTwoSignedCorner

namespace CollatzConjecture

open Function

private theorem tailSync_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem tailSync_oddRunLabels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {X j y : ℕ} (hX : X + 1 = 2 ^ j * y) (hy : Odd y) :
    (P X ↔ P (3 ^ j * y - 1)) ∧ (P (1 + 2 * X) ↔ P (3 * (3 ^ j * y) - 1)) := by
  have hstep : shortcutStep (1 + 2 * X) = 3 * (X + 1) - 1 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have hleft : shortcutStep^[j] X = 3 ^ j * y - 1 := by
    nth_rewrite 1 [show X = 2 ^ j * y - 1 by omega]
    exact adaptive_odd_shift j y hy.pos
  have hright : shortcutStep^[j] (3 * (X + 1) - 1) = 3 * (3 ^ j * y) - 1 := by
    rw [hX, show 3 * (2 ^ j * y) = 2 ^ j * (3 * y) by ring,
      show 3 * (3 ^ j * y) = 3 ^ j * (3 * y) by ring]
    exact adaptive_odd_shift j (3 * y) (by have := hy.pos; positivity)
  have hodd := hp (1 + 2 * X)
  rw [hstep] at hodd
  exact ⟨tailSync_label hp hleft, hodd.trans (tailSync_label hp hright)⟩

private theorem tailSync_gapStep (w : ℕ) : shortcutStep^[2] (12 * w + 2) = 9 * w + 2 := by
  rw [show 12 * w + 2 = 2 + 2 ^ 2 * (3 * w) by ring, shortcutIterate_add_pow,
    show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
  ring

/-- After one extra bit of positive replay, the actual odd run either gives
an ordinary merger or leaves exactly one gap-two comparison. -/
theorem triplingPositiveTail_oddRunSplit {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {X j y : ℕ} (hX : X + 1 = 2 ^ j * y) (hy : Odd y) :
    let Z := 3 ^ j * y
    (P X ↔ P (1 + 2 * X)) ↔
      Z % 4 = 3 ∨ (Z % 4 = 1 ∧ (P (Z / 4) ↔ P (9 * (Z / 4) + 2))) := by
  let Z := 3 ^ j * y
  change (P X ↔ P (1 + 2 * X)) ↔
    Z % 4 = 3 ∨ (Z % 4 = 1 ∧ (P (Z / 4) ↔ P (9 * (Z / 4) + 2)))
  obtain ⟨hleft, hright⟩ := tailSync_oddRunLabels hp hX hy
  change (P X ↔ P (Z - 1)) at hleft
  change (P (1 + 2 * X) ↔ P (3 * Z - 1)) at hright
  rw [hleft, hright]
  have hodd : Odd Z := ((by decide : Odd (3 : ℕ)).pow).mul hy
  rcases (show Z % 4 = 1 ∨ Z % 4 = 3 by have := Nat.odd_iff.mp hodd; omega) with hi | hi
  · have hZ := Nat.mod_add_div Z 4
    have h₁ : Z - 1 = 2 ^ 2 * (Z / 4) := by rw [show (2 : ℕ) ^ 2 = 4 by decide]; omega
    have h₂ : 3 * Z - 1 = 12 * (Z / 4) + 2 := by omega
    rw [h₁, h₂, tailSync_label hp (shortcutFork_halvings 2 (Z / 4)),
      tailSync_label hp (tailSync_gapStep (Z / 4))]
    simp [hi]
  · simp only [hi, Nat.reduceEqDiff, true_or, iff_true]
    exact adaptive_free_phase hp hi

/-- Transport the odd-run split from the positive lower landing to the
initial comparison after any verified upper prefix. -/
theorem triplingUpperPrefix_positiveOddRunSplit {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b d D u g v h m z w H X j y : ℕ}
    (profile : TriplingShiftedPositiveLanding (D + m) ((2 : ℤ) ^ g * z - 3 ^ m))
    (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u) (hg : 2 ≤ g)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v)
    (hrun : shortcutStep^[h] v = w) (ha : 2 ^ h * w = 3 ^ m * v + z) (hw : w = 2 ^ H * X)
    (hE : profile.excess = 0) (hclock : g + h + H = profile.clock + 1)
    (hX : X + 1 = 2 ^ j * y) (hy : Odd y) :
    let Z := 3 ^ j * y
    (P b ↔ P (9 * b - 1)) ↔
      Z % 4 = 3 ∨ (Z % 4 = 1 ∧ (P (Z / 4) ↔ P (9 * (Z / 4) + 2))) := by
  have huPos : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hu
    omega
  have hs := triplingUpperPrefix_shape hu ha hw
  rw [hclock] at hs
  have hlow : shortcutStep^[profile.clock] u = 1 + 2 * X := by
    simpa only [hE, pow_zero, pow_one, one_mul] using triplingShiftedPositive_lift profile hs
  have hL : P b ↔ P (1 + 2 * X) := by
    rw [hb]
    exact (tailSync_label hp (shortcutFork_halvings d u)).trans (tailSync_label hp hlow)
  have hR : P (9 * b - 1) ↔ P X := by
    rw [hb]
    exact (triplingUpperHalving_upperLabel hp huPos hg hphase hu).trans
      ((tailSync_label hp hrun).trans (tailSync_label hp (hw ▸ shortcutFork_halvings H X)))
  rw [hL, hR]
  exact (iff_comm).trans (triplingPositiveTail_oddRunSplit hp hX hy)

/-- The G=10 two-odd band contains this entire free progression. The two
thirteen-step words have a common intercept and slope. -/
theorem triplingAgreement_of_shortPositiveMod663552 {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (hb : b % 663552 = 558181) :
    P b ↔ P (9 * b - 1) := by
  let k := b / 663552
  have hb' : b = 558181 + 663552 * k := by
    simpa only [hb] using (Nat.mod_add_div b 663552).symm
  have hleft : shortcutStep^[13] b = 49673 + 59049 * k := by
    rw [hb', show 663552 * k = 2 ^ 13 * (81 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[13] 558181 = 49673 by decide, show shortcutSlope 13 558181 = 729 by decide]
    ring
  have hright : shortcutStep^[13] (9 * b - 1) = 49673 + 59049 * k := by
    rw [show 9 * b - 1 = 5023628 + 2 ^ 13 * (729 * k) by rw [hb']; omega, shortcutIterate_add_pow,
      show shortcutStep^[13] 5023628 = 49673 by decide, show shortcutSlope 13 5023628 = 81 by decide]
    ring
  exact (tailSync_label hp hleft).trans (tailSync_label hp hright).symm


private theorem tailSync_signedCount_le (n : ℕ) (x : ℤ) : gapTwoSignedOddCount n x ≤ n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h := ih (gapTwoSignedStep x)
    rw [gapTwoSignedOddCount]
    split_ifs <;> omega

private theorem tailSync_signedCount_add (i j : ℕ) (x : ℤ) :
    gapTwoSignedOddCount (i + j) x =
      gapTwoSignedOddCount i x + gapTwoSignedOddCount j (gapTwoSignedStep^[i] x) := by
  induction i generalizing x with
  | zero => simp [gapTwoSignedOddCount]
  | succ i ih =>
    rw [show i + 1 + j = (i + j) + 1 by omega]
    simp only [gapTwoSignedOddCount, ih, iterate_succ_apply, add_assoc]

private theorem tailSync_minusOne (n : ℕ) :
    gapTwoSignedStep^[n] (-1) = -1 ∧ gapTwoSignedOddCount n (-1) = n := by
  induction n with
  | zero => simp [gapTwoSignedOddCount]
  | succ n ih =>
    constructor
    · rw [iterate_succ_apply, show gapTwoSignedStep (-1) = -1 by decide]
      exact ih.1
    · rw [gapTwoSignedOddCount, ite_eq_right (by decide : (-1 : ℤ) % 2 ≠ 0),
        show gapTwoSignedStep (-1) = -1 by decide, ih.2]
      omega

private theorem tailSync_zero (n : ℕ) : gapTwoSignedStep^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [iterate_succ_apply, show gapTwoSignedStep 0 = 0 by decide] using ih

/-- The magnitude of a negative start can decrease only through its even inputs. -/
private theorem tailSync_signedHalves (n : ℕ) {x : ℤ} (hx : x < 0) :
    gapTwoSignedStep^[n] x < 0 ∧
      (2 : ℤ) ^ (n - gapTwoSignedOddCount n x) * gapTwoSignedStep^[n] x ≤ x := by
  induction n generalizing x with
  | zero => simp [gapTwoSignedOddCount, hx]
  | succ n ih =>
    have hneg : gapTwoSignedStep x < 0 := by
      unfold gapTwoSignedStep
      split_ifs <;> omega
    obtain ⟨h₁, h₂⟩ := ih hneg
    have hl := tailSync_signedCount_le n (gapTwoSignedStep x)
    rw [iterate_succ_apply, gapTwoSignedOddCount]
    by_cases he : x % 2 = 0
    · rw [ite_eq_left he, zero_add, show n + 1 - gapTwoSignedOddCount n (gapTwoSignedStep x) =
        (n - gapTwoSignedOddCount n (gapTwoSignedStep x)) + 1 by omega, pow_succ]
      refine ⟨h₁, ?_⟩
      calc
        _ = 2 * (2 ^ (n - gapTwoSignedOddCount n (gapTwoSignedStep x)) *
            gapTwoSignedStep^[n] (gapTwoSignedStep x)) := by ring
        _ ≤ 2 * gapTwoSignedStep x := mul_le_mul_of_nonneg_left h₂ (by decide)
        _ = x := by rw [gapTwoSignedStep, ite_eq_left he]; omega
    · rw [ite_eq_right he, show n + 1 - (1 + gapTwoSignedOddCount n (gapTwoSignedStep x)) =
        n - gapTwoSignedOddCount n (gapTwoSignedStep x) by omega]
      exact ⟨h₁, h₂.trans (by rw [gapTwoSignedStep, ite_eq_right he]; omega)⟩

private theorem tailSync_signedOneEven (n : ℕ) :
    gapTwoSignedStep^[2 * n] 1 = 1 ∧ gapTwoSignedOddCount (2 * n) 1 = n := by
  induction n with
  | zero => simp [gapTwoSignedOddCount]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 + 2 * n by omega,
      tailSync_signedCount_add, show gapTwoSignedOddCount 2 1 = 1 by decide,
      show gapTwoSignedStep^[2] 1 = 1 by decide, ih.2]
    constructor
    · rw [show 2 + 2 * n = 2 * n + 2 by omega, iterate_add_apply,
        show gapTwoSignedStep^[2] 1 = 1 by decide, ih.1]
    · omega

private theorem tailSync_signedOneOdd (n : ℕ) :
    gapTwoSignedStep^[2 * n + 1] 1 = 2 ∧ gapTwoSignedOddCount (2 * n + 1) 1 = n + 1 := by
  obtain ⟨he, hc⟩ := tailSync_signedOneEven n
  rw [tailSync_signedCount_add, hc, he, show gapTwoSignedOddCount 1 1 = 1 by decide,
    show 2 * n + 1 = 1 + 2 * n by omega, iterate_add_apply, he,
    show gapTwoSignedStep^[1] 1 = 2 by decide]
  exact ⟨rfl, rfl⟩

private theorem tailSync_fromOne (R : ℕ) :
    gapTwoSignedOddCount R (1 - 2 ^ R) = gapTwoSignedOddCount R 1 ∧
      gapTwoSignedStep^[R] (1 - 2 ^ R) =
        gapTwoSignedStep^[R] 1 - 3 ^ (gapTwoSignedOddCount R 1) := by
  obtain ⟨hc, he⟩ := gapTwoSignedIterate_add_pow R 1 (-1)
  rw [show (1 : ℤ) + 2 ^ R * (-1) = 1 - 2 ^ R by ring] at hc he
  exact ⟨hc, by rw [he]; ring⟩

private theorem tailSync_afterPrefix {n R e : ℕ} {x y : ℤ} (hR : R ≤ n)
    (hy : gapTwoSignedStep^[R] x = y) (hyneg : y < 0)
    (hfinal : gapTwoSignedStep^[n] x = -1) (he : n - gapTwoSignedOddCount n x = e) :
    -y ≤ (2 : ℤ) ^ (e - (R - gapTwoSignedOddCount R x)) := by
  let q := n - R
  have hn : n = R + q := by dsimp only [q]; omega
  have hf : gapTwoSignedStep^[q] y = -1 := by
    rw [← hy, ← iterate_add_apply, show q + R = n by omega]
    exact hfinal
  have hc : gapTwoSignedOddCount n x = gapTwoSignedOddCount R x + gapTwoSignedOddCount q y := by
    rw [hn, tailSync_signedCount_add, hy]
  have hboundR := tailSync_signedCount_le R x
  have hboundq := tailSync_signedCount_le q y
  have hq : q - gapTwoSignedOddCount q y = e - (R - gapTwoSignedOddCount R x) := by omega
  have h := (tailSync_signedHalves q hyneg).2
  rw [hf, hq, mul_neg_one] at h
  omega

private theorem tailSync_three_pow_gap {n : ℕ} (hn : 2 ≤ n) : (2 : ℤ) ^ n + 2 < 3 ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_add, show (2 : ℤ) ^ 2 = 4 by decide, show (3 : ℤ) ^ 2 = 9 by decide]
  have hpow : (2 : ℤ) ^ r ≤ 3 ^ r := by
    exact_mod_cast Nat.pow_le_pow_left (show (2 : ℕ) ≤ 3 by decide) r
  have hp : 0 < (2 : ℤ) ^ r := by positivity
  omega

/-- Among positive-cycle tails, only the two exact free clocks have a
synchronized signed merger at the reference cofactor minus one. -/
theorem triplingPositiveTail_signedCertificateOnly {R E n : ℕ} (hn : R ≤ n)
    (hc : n - gapTwoSignedOddCount n (1 - 2 ^ R * 3 ^ E) = R + E)
    (he : gapTwoSignedStep^[n] (1 - 2 ^ R * 3 ^ E) = -1) :
    (R = 2 ∧ E = 0) ∨ (R = 0 ∧ E = 1) := by
  by_cases hE : E = 0
  · subst E
    simp only [pow_zero, mul_one, Nat.add_zero] at hc he
    by_cases hR2 : R = 2
    · exact Or.inl ⟨hR2, rfl⟩
    by_cases hR0 : R = 0
    · subst R
      rw [show (1 : ℤ) - 2 ^ 0 = 0 by decide, tailSync_zero] at he
      omega
    by_cases hR1 : R = 1
    · subst R
      rw [show (1 : ℤ) - 2 ^ 1 = -1 by decide, (tailSync_minusOne n).2] at hc
      omega
    have hR3 : 3 ≤ R := by omega
    obtain ⟨q, hq⟩ : ∃ q : ℕ, R = 2 * q ∨ R = 2 * q + 1 :=
      ⟨R / 2, by omega⟩
    rcases hq with rfl | rfl
    · have ⟨h₁, h₂⟩ := tailSync_signedOneEven q
      obtain ⟨hcnt, hland⟩ := tailSync_fromOne (2 * q)
      rw [h₁, h₂] at hland
      rw [h₂] at hcnt
      have hq₂ : 2 ≤ q := by omega
      have hgap := tailSync_three_pow_gap hq₂
      have hpos : 0 < (2 : ℤ) ^ q := by positivity
      have hneg : (1 : ℤ) - 3 ^ q < 0 := by omega
      have h := tailSync_afterPrefix hn hland hneg he hc
      rw [hcnt, show 2 * q - (2 * q - q) = q by omega] at h
      omega
    · have ⟨h₁, h₂⟩ := tailSync_signedOneOdd q
      obtain ⟨hcnt, hland⟩ := tailSync_fromOne (2 * q + 1)
      rw [h₁, h₂] at hland
      rw [h₂] at hcnt
      have hq₂ : 2 ≤ q + 1 := by omega
      have hgap := tailSync_three_pow_gap hq₂
      have hpos : 0 < (2 : ℤ) ^ (q + 1) := by positivity
      have hneg : (2 : ℤ) - 3 ^ (q + 1) < 0 := by omega
      have h := tailSync_afterPrefix hn hland hneg he hc
      rw [hcnt, show 2 * q + 1 - (2 * q + 1 - (q + 1)) = q + 1 by omega] at h
      omega
  · have hEpos : 0 < E := by omega
    have hpow : (2 : ℤ) ^ E < 3 ^ E := by
      exact_mod_cast Nat.pow_lt_pow_left (show (2 : ℕ) < 3 by decide) (by omega : E ≠ 0)
    have he3 : (3 : ℤ) ≤ 3 ^ E := by
      exact_mod_cast Nat.pow_le_pow_right (show 0 < (3 : ℕ) by decide) (show 1 ≤ E by omega)
    have hRpow : 1 ≤ (2 : ℤ) ^ R := by
      have : 0 < (2 : ℤ) ^ R := by positivity
      omega
    have hprod : (3 : ℤ) ≤ 2 ^ R * 3 ^ E := by
      simpa only [one_mul] using mul_le_mul hRpow he3 (by decide : 0 ≤ (3 : ℤ)) (by positivity)
    have h := (tailSync_signedHalves n (x := 1 - 2 ^ R * 3 ^ E) (by omega)).2
    rw [he, hc, pow_add, mul_neg_one] at h
    have hgap : (2 : ℤ) ^ R * (3 ^ E - 2 ^ E) ≤ 1 := by rw [mul_sub]; omega
    have hR : R = 0 := by
      by_contra! h
      have hRpow : (2 : ℤ) ≤ 2 ^ R := by
        exact_mod_cast Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 1 ≤ R by omega)
      have hd : (2 : ℤ) * 1 ≤ 2 ^ R * (3 ^ E - 2 ^ E) :=
        mul_le_mul hRpow (by omega) (by decide) (by positivity)
      omega
    subst R
    have hE1 : E = 1 := by
      by_contra! h
      have hbig := tailSync_three_pow_gap (show 2 ≤ E by omega)
      simp only [pow_zero, one_mul] at hgap
      omega
    exact Or.inr ⟨rfl, hE1⟩

private theorem tailSync_twoThree_inj {a b c d : ℕ}
    (h : (2 : ℤ) ^ a * 3 ^ b = 2 ^ c * 3 ^ d) : a = c ∧ b = d := by
  have hn : (2 : ℕ) ^ a * 3 ^ b = 2 ^ c * 3 ^ d := by exact_mod_cast h
  have hab (j : ℕ) : Odd ((3 : ℕ) ^ j) := (by decide : Odd (3 : ℕ)).pow
  have hac : a ≤ c := by
    by_contra! hlt
    apply adaptive_not_dvd_of_short hlt (hab d)
    rw [← hn]
    exact dvd_mul_right _ _
  have hca : c ≤ a := by
    by_contra! hlt
    apply adaptive_not_dvd_of_short hlt (hab b)
    rw [hn]
    exact dvd_mul_right _ _
  obtain rfl := le_antisymm hac hca
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ a) hn
  refine ⟨rfl, ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) hl
    omega
  · have := Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) hl
    omega

private theorem tailSync_signedStep_nat (x : ℕ) :
    gapTwoSignedStep (x : ℤ) = (shortcutStep x : ℤ) := by
  have h : (x : ℤ) % 2 = 0 ↔ x % 2 = 0 := by omega
  simp only [gapTwoSignedStep, shortcutStep, Nat.even_iff, h]
  split_ifs <;> omega

private theorem tailSync_signedIterate_nat (n x : ℕ) :
    gapTwoSignedStep^[n] (x : ℤ) = (shortcutStep^[n] x : ℤ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply, tailSync_signedStep_nat, ih]

private theorem tailSync_translateLeft {R E J l X t : ℕ} (hl : l ≤ J + R)
    (hX : X + 1 = 2 ^ J * t) :
    (shortcutStep^[l] (1 + 2 ^ R * 3 ^ E * X) : ℤ) =
      gapTwoSignedStep^[l] (1 - 2 ^ R * 3 ^ E) +
        (2 : ℤ) ^ (J + R - l) * 3 ^ (gapTwoSignedOddCount l (1 - 2 ^ R * 3 ^ E) + E) * t := by
  have hx : (X : ℤ) + 1 = 2 ^ J * t := by exact_mod_cast hX
  have hpow : (2 : ℤ) ^ l * 2 ^ (J + R - l) = 2 ^ J * 2 ^ R := by
    rw [← pow_add, Nat.add_sub_of_le hl, pow_add]
  have hstart : ((1 + 2 ^ R * 3 ^ E * X : ℕ) : ℤ) =
      (1 - 2 ^ R * 3 ^ E) + 2 ^ l * (2 ^ (J + R - l) * 3 ^ E * t) := by
    push_cast
    rw [show (X : ℤ) = 2 ^ J * t - 1 by omega]
    calc
      (1 : ℤ) + 2 ^ R * 3 ^ E * (2 ^ J * t - 1) =
          (1 - 2 ^ R * 3 ^ E) + (2 ^ J * 2 ^ R) * (3 ^ E * t) := by ring
      _ = (1 - 2 ^ R * 3 ^ E) + 2 ^ l * (2 ^ (J + R - l) * 3 ^ E * t) := by
        rw [← hpow]
        ring
  rw [← tailSync_signedIterate_nat, hstart, (gapTwoSignedIterate_add_pow _ _ _).2, pow_add]
  ring

private theorem tailSync_translateRight {J r X t : ℕ} (hr : r ≤ J)
    (hX : X + 1 = 2 ^ J * t) :
    (shortcutStep^[r] X : ℤ) = -1 + (2 : ℤ) ^ (J - r) * 3 ^ r * t := by
  have hx : (X : ℤ) + 1 = 2 ^ J * t := by exact_mod_cast hX
  have hpow : (2 : ℤ) ^ r * 2 ^ (J - r) = 2 ^ J := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hstart : (X : ℤ) = -1 + 2 ^ r * (2 ^ (J - r) * t) := by
    rw [← mul_assoc, hpow]
    omega
  rw [← tailSync_signedIterate_nat, hstart, (gapTwoSignedIterate_add_pow _ _ _).2,
    (tailSync_minusOne r).1, (tailSync_minusOne r).2]
  ring

/-- On the cylinder around reference cofactor minus one, two distinct
cofactors can merge at the same clocks only in the two exact free cases. -/
theorem triplingPositiveTail_twoHitsOnly {R E J l r X Y t u : ℕ}
    (hl : l ≤ J + R) (hr : r ≤ J) (hX : X + 1 = 2 ^ J * t) (hY : Y + 1 = 2 ^ J * u)
    (hne : t ≠ u)
    (h₁ : shortcutStep^[l] (1 + 2 ^ R * 3 ^ E * X) = shortcutStep^[r] X)
    (h₂ : shortcutStep^[l] (1 + 2 ^ R * 3 ^ E * Y) = shortcutStep^[r] Y) :
    (R = 2 ∧ E = 0) ∨ (R = 0 ∧ E = 1) := by
  let ref : ℤ := 1 - 2 ^ R * 3 ^ E
  let b := gapTwoSignedOddCount l ref
  let L : ℤ := 2 ^ (J + R - l) * 3 ^ (b + E)
  let U : ℤ := 2 ^ (J - r) * 3 ^ r
  have ha : gapTwoSignedStep^[l] ref + L * t = -1 + U * t :=
    (tailSync_translateLeft hl hX).symm.trans
      ((congrArg (fun n : ℕ => (n : ℤ)) h₁).trans (tailSync_translateRight hr hX))
  have hz : gapTwoSignedStep^[l] ref + L * u = -1 + U * u :=
    (tailSync_translateLeft hl hY).symm.trans
      ((congrArg (fun n : ℕ => (n : ℤ)) h₂).trans (tailSync_translateRight hr hY))
  have hmul : (L - U) * ((t : ℤ) - u) = 0 := by linear_combination ha - hz
  have htu : (t : ℤ) - u ≠ 0 := by omega
  have hs : L = U := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right htu)
  obtain ⟨hbin, hter⟩ := tailSync_twoThree_inj hs
  have hclock : l = r + R := by omega
  have hend : gapTwoSignedStep^[l] ref = -1 := by rw [hs] at ha; omega
  have hc : l - b = R + E := by omega
  exact triplingPositiveTail_signedCertificateOnly (by omega) hc hend

/-- A bounded synchronized search misses a member of every positive
subprogression of the minus-one cylinder in either residual clock. -/
theorem triplingPositiveTail_noUniformClock {R E N J a c : ℕ}
    (hcase : ¬ ((R = 2 ∧ E = 0) ∨ (R = 0 ∧ E = 1))) (hJ : N ≤ J) (ha : 0 < a) (hc : 0 < c) :
    ∃ k : ℕ, ∀ l r : ℕ, l ≤ N + R → r ≤ N →
      shortcutStep^[l] (1 + 2 ^ R * 3 ^ E * (2 ^ J * (a + c * k) - 1)) ≠
        shortcutStep^[r] (2 ^ J * (a + c * k) - 1) := by
  classical
  by_contra h
  push Not at h
  let X (k : ℕ) := (2 : ℕ) ^ J * (a + c * k) - 1
  have hhit (k : ℕ) :
      ∃ q : Fin (N + R + 1) × Fin (N + 1),
        shortcutStep^[q.1.val] (1 + 2 ^ R * 3 ^ E * X k) = shortcutStep^[q.2.val] (X k) := by
    obtain ⟨l, r, hl, hr, he⟩ := h k
    exact ⟨⟨⟨l, by omega⟩, ⟨r, by omega⟩⟩, he⟩
  choose f hf using hhit
  obtain ⟨k, u, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hX (v : ℕ) : X v + 1 = (2 : ℕ) ^ J * (a + c * v) := by
    have hpos : 0 < (2 : ℕ) ^ J * (a + c * v) := by positivity
    dsimp only [X]
    omega
  have htu : a + c * k ≠ a + c * u := by
    intro hf
    exact hne (Nat.eq_of_mul_eq_mul_left hc (Nat.add_left_cancel hf))
  have hL := hf k
  rw [heq] at hL
  have hll := (f u).1.isLt
  have hrr := (f u).2.isLt
  exact hcase (triplingPositiveTail_twoHitsOnly (by omega) (by omega) (hX k) (hX u) htu hL (hf u))

/-- Equal affine endpoint functions on a CRT child force the synchronized
clock difference and the corresponding odd-count difference. -/
theorem triplingCRT_synchronizedClocks {G M J U X c l r : ℕ} (hc : 0 < c)
    (hl : l ≤ J + G) (hr : r ≤ J)
    (h₀ : shortcutStep^[l] U = shortcutStep^[r] X)
    (h₁ : shortcutStep^[l] (U + 2 ^ (J + G) * c) =
        shortcutStep^[r] (X + 2 ^ J * (3 ^ M * c))) :
    l = r + G ∧ shortcutOddCount l U = shortcutOddCount r X + M := by
  have hpL : (2 : ℕ) ^ l * 2 ^ (J + G - l) = 2 ^ (J + G) := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  have hpR : (2 : ℕ) ^ r * 2 ^ (J - r) = 2 ^ J := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hL : shortcutStep^[l] (U + 2 ^ (J + G) * c) =
      shortcutStep^[l] U + 2 ^ (J + G - l) * 3 ^ shortcutOddCount l U * c := by
    rw [← hpL, Nat.mul_assoc, shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
    ring
  have hR : shortcutStep^[r] (X + 2 ^ J * (3 ^ M * c)) =
      shortcutStep^[r] X + 2 ^ (J - r) * 3 ^ (shortcutOddCount r X + M) * c := by
    rw [← hpR, Nat.mul_assoc, shortcutIterate_add_pow, shortcutSlope_eq_three_pow, pow_add]
    ring
  rw [hL, hR, h₀] at h₁
  have hpow := Nat.eq_of_mul_eq_mul_right hc (Nat.add_left_cancel h₁)
  obtain ⟨h₂, h₃⟩ := tailSync_twoThree_inj (by exact_mod_cast hpow)
  exact ⟨by omega, h₃⟩

private theorem tailSync_parentMeet {X : ℕ} (hx : Odd X) :
    shortcutStep^[1] (1 + 3 * X) = shortcutStep^[1] X := by
  have hodd := Nat.odd_iff.mp hx
  have he : Even (1 + 3 * X) := Nat.even_iff.mpr (by omega)
  simp only [iterate_one, shortcutStep, he, ite_true, Nat.not_even_iff_odd.mpr hx, ite_false]
  rw [Nat.add_comm]

private theorem tailSync_positiveTwo (X : ℕ) : shortcutStep^[2] (1 + 4 * X) = 1 + 3 * X := by
  rw [show 4 * X = 2 ^ 2 * X by ring, shortcutIterate_add_pow,
    show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]

/-- On every odd progression of stride twice an odd number, a common
bound on ordinary merging clocks exists exactly in the two free cases. -/
theorem triplingPositiveTail_boundedMerger_iff {R E x s : ℕ} (hx : Odd x) (hs : Odd s) :
    (∃ N : ℕ, ∀ k : ℕ, ∃ l r : ℕ, l ≤ N ∧ r ≤ N ∧
      shortcutStep^[l] (1 + 2 ^ R * 3 ^ E * (x + 2 * s * k)) =
        shortcutStep^[r] (x + 2 * s * k)) ↔
      (R = 2 ∧ E = 0) ∨ (R = 0 ∧ E = 1) := by
  constructor
  · rintro ⟨N, hN⟩
    by_contra hcase
    obtain ⟨w, hxw⟩ := hx
    have hxw' : x = 2 * w + 1 := by omega
    let d := (2 : ℕ) ^ N
    have hd : 0 < d := by dsimp only [d]; positivity
    have hcop : s.Coprime d := (Nat.coprime_two_right.mpr hs).pow_right N
    let q := Nat.chineseRemainder hcop (w + 1) 0
    let M := d * s * (w + 1)
    let y := (q : ℕ) + M
    have hy' : w + 1 ≤ y := by
      have hdprod : 0 < d * s := Nat.mul_pos hd hs.pos
      exact (Nat.le_mul_of_pos_left (w + 1) hdprod).trans (Nat.le_add_left M (q : ℕ))
    have hsM : s ∣ M := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hdM : d ∣ M := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hyS : y ≡ w + 1 [MOD s] := by
      simpa only [add_zero, y] using q.property.1.add (Nat.modEq_zero_iff_dvd.mpr hsM)
    have hyD : d ∣ y := by
      apply Nat.modEq_zero_iff_dvd.mp
      simpa only [add_zero, y] using q.property.2.add (Nat.modEq_zero_iff_dvd.mpr hdM)
    obtain ⟨t, ht⟩ := hyD
    obtain ⟨k₀, hk₀⟩ := (Nat.modEq_iff_dvd' hy').mp hyS.symm
    have hyt : w + 1 + s * k₀ = y := by omega
    have htpos : 0 < t := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
      omega
    obtain ⟨k, hbad⟩ := triplingPositiveTail_noUniformClock (R := R) (E := E) (N := N)
      (J := N + 1) (a := t) (c := s) hcase (by omega) htpos hs.pos
    have hrepr : x + 2 * s * (k₀ + d * k) = 2 ^ (N + 1) * (t + s * k) - 1 := by
      have hsum : x + 2 * s * (k₀ + d * k) + 1 = 2 ^ (N + 1) * (t + s * k) := calc
        _ = 2 * y + 2 * d * (s * k) := by rw [← hyt, hxw']; ring
        _ = _ := by rw [ht, pow_succ]; dsimp only [d]; ring
      omega
    obtain ⟨l, r, hl, hr, hmeet⟩ := hN (k₀ + d * k)
    rw [hrepr] at hmeet
    exact hbad l r (by omega) hr hmeet
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨3, fun k => ⟨3, 1, by decide, by decide, ?_⟩⟩
      let X := x + 2 * s * k
      have hX : Odd X := Nat.odd_iff.mpr (by
        have h := Nat.odd_iff.mp hx
        dsimp only [X]
        rw [Nat.mul_assoc]
        omega)
      change shortcutStep^[3] (1 + 2 ^ 2 * 3 ^ 0 * X) = shortcutStep^[1] X
      rw [show (2 : ℕ) ^ 2 = 4 by decide, pow_zero, mul_one, show 3 = 1 + 2 by decide,
        iterate_add_apply, tailSync_positiveTwo, tailSync_parentMeet hX]
    · refine ⟨1, fun k => ⟨1, 1, by decide, by decide, ?_⟩⟩
      let X := x + 2 * s * k
      have hX : Odd X := Nat.odd_iff.mpr (by
        have h := Nat.odd_iff.mp hx
        dsimp only [X]
        rw [Nat.mul_assoc]
        omega)
      change shortcutStep^[1] (1 + 2 ^ 0 * 3 ^ 1 * X) = shortcutStep^[1] X
      simpa only [pow_zero, pow_one, one_mul] using tailSync_parentMeet hX

#print axioms triplingPositiveTail_oddRunSplit
#print axioms triplingUpperPrefix_positiveOddRunSplit
#print axioms triplingAgreement_of_shortPositiveMod663552
#print axioms triplingPositiveTail_signedCertificateOnly
#print axioms triplingPositiveTail_twoHitsOnly
#print axioms triplingPositiveTail_noUniformClock
#print axioms triplingCRT_synchronizedClocks
#print axioms triplingPositiveTail_boundedMerger_iff

end CollatzConjecture

