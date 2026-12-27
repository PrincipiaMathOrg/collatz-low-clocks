import Collatz.Ledger.GapTwoRationalRestart

/-!
# Signed Shield section and the analytic depth-53 obstruction (n-79510c5198)

Native port of kelvinleung's locally checked `Row314ShieldPacketBound.lean`
(SHA-256 9707cd71…). It proves the signed affine correction envelope
(`shield_signedShortcut_affine_error`), the exact 32-step signed section of both physical
Shield arms (`shield_physical_section32`), the finite integer interval identity for every
`d ≤ 52` (`shield_integerOffset_depth_ge_53`), and the two-arm canonical contact obstruction
`shield_signedCanonicalPacket_depth_ge_53`, which takes both orientations through the Bool `c`.
-/

namespace CollatzConjecture
open Function

set_option maxRecDepth 5000

private def signedShortcutCorrection : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n + 1, x =>
      let next := shortcutRationalNumeratorStep 1 x
      2 * signedShortcutCorrection n next +
        if x % 2 = 0 then 0 else 3 ^ (shortcutRationalOddCount 1 n next)

private theorem signedShortcutOddCount_le (n : ℕ) (x : ℤ) :
    shortcutRationalOddCount 1 n x ≤ n := by
  induction n generalizing x with
  | zero => simp [shortcutRationalOddCount]
  | succ n ih =>
    rw [shortcutRationalOddCount]
    split_ifs <;> have := ih (shortcutRationalNumeratorStep 1 x) <;> omega

private theorem signedShortcutCorrection_affine (n : ℕ) (x : ℤ) :
    2 ^ n * (shortcutRationalNumeratorStep 1)^[n] x =
      3 ^ (shortcutRationalOddCount 1 n x) * x + signedShortcutCorrection n x := by
  induction n generalizing x with
  | zero => simp [shortcutRationalOddCount, signedShortcutCorrection]
  | succ n ih =>
    let y := shortcutRationalNumeratorStep 1 x
    rw [iterate_succ_apply, pow_succ, mul_right_comm, mul_comm _ (2 : ℤ)]
    change 2 * (2 ^ n * (shortcutRationalNumeratorStep 1)^[n] y) = _
    rw [ih y]
    simp only [shortcutRationalOddCount, signedShortcutCorrection]
    change _ = 3 ^ ((if x % 2 = 0 then 0 else 1) + shortcutRationalOddCount 1 n y) * x +
      (2 * signedShortcutCorrection n y +
        if x % 2 = 0 then 0 else 3 ^ (shortcutRationalOddCount 1 n y))
    by_cases h : x % 2 = 0
    · have hy : 2 * y = x := by dsimp [y, shortcutRationalNumeratorStep]; simp [h]; omega
      simp only [h, ite_true, zero_add, add_zero]
      rw [← hy]
      ring
    · have hy : 2 * y = 3 * x + 1 := by dsimp [y, shortcutRationalNumeratorStep]; simp [h]; omega
      simp only [h, ite_false, pow_add, pow_one]
      linear_combination (3 : ℤ) ^ (shortcutRationalOddCount 1 n y) * hy

private theorem signedShortcutCorrection_bounds (n : ℕ) (x : ℤ) :
    let o := shortcutRationalOddCount 1 n x
    0 ≤ signedShortcutCorrection n x ∧
    signedShortcutCorrection n x ≤ 2 ^ (n - o) * ((3 : ℤ) ^ o - 2 ^ o) := by
  induction n generalizing x with
  | zero => simp [shortcutRationalOddCount, signedShortcutCorrection]
  | succ n ih =>
    let y := shortcutRationalNumeratorStep 1 x
    let k := shortcutRationalOddCount 1 n y
    let c := signedShortcutCorrection n y
    have hk : k ≤ n := signedShortcutOddCount_le n y
    have hc : 0 ≤ c ∧ c ≤ 2 ^ (n - k) * ((3 : ℤ) ^ k - 2 ^ k) := ih y
    change 0 ≤ 2 * c + (if x % 2 = 0 then 0 else (3 : ℤ) ^ k) ∧ _
    rw [shortcutRationalOddCount]
    change _ ∧ 2 * c + (if x % 2 = 0 then 0 else (3 : ℤ) ^ k) ≤
      2 ^ (n + 1 - ((if x % 2 = 0 then 0 else 1) + k)) *
        ((3 : ℤ) ^ ((if x % 2 = 0 then 0 else 1) + k) - 2 ^ ((if x % 2 = 0 then 0 else 1) + k))
    by_cases h : x % 2 = 0
    · simp only [h, ite_true, zero_add, add_zero]
      rw [show n + 1 - k = n - k + 1 by omega, pow_succ]
      constructor
      · omega
      · calc
          2 * c ≤ 2 * (2 ^ (n - k) * ((3 : ℤ) ^ k - 2 ^ k)) := by omega
          _ = _ := by ring
    · simp only [h, ite_false]
      rw [show 1 + k = k + 1 by omega, Nat.add_sub_add_right, pow_succ (3 : ℤ), pow_succ (2 : ℤ)]
      have hp : 0 < (2 : ℤ) ^ (n - k) := by positivity
      have hq : 0 < (3 : ℤ) ^ k := by positivity
      have hprod : (3 : ℤ) ^ k ≤ 2 ^ (n - k) * 3 ^ k := by
        simpa using (mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ 2 ^ (n - k) by omega)
          hq.le)
      constructor
      · omega
      · calc
          2 * c + 3 ^ k ≤
              2 * (2 ^ (n - k) * ((3 : ℤ) ^ k - 2 ^ k)) + 2 ^ (n - k) * 3 ^ k := by omega
          _ = _ := by ring

/-- The additive numerator of a signed shortcut word has normalized error at most 1/6. -/
theorem shield_signedShortcut_affine_error (n : ℕ) (x : ℤ) :
    ∃ c : ℤ, 0 ≤ c ∧
      6 * c ≤ 2 ^ n * 3 ^ (shortcutRationalOddCount 1 n x) ∧
      2 ^ n * (shortcutRationalNumeratorStep 1)^[n] x =
        3 ^ (shortcutRationalOddCount 1 n x) * x + c := by
  let k := shortcutRationalOddCount 1 n x
  let P : ℤ := 2 ^ (n - k)
  have hk : k ≤ n := signedShortcutOddCount_le n x
  have hc := signedShortcutCorrection_bounds n x
  change 0 ≤ signedShortcutCorrection n x ∧
    signedShortcutCorrection n x ≤ P * ((3 : ℤ) ^ k - 2 ^ k) at hc
  refine ⟨_, hc.1, ?_, signedShortcutCorrection_affine n x⟩
  change 6 * signedShortcutCorrection n x ≤ 2 ^ n * 3 ^ k
  have hfactor : (2 : ℤ) ^ n = P * 2 ^ k := by
    change (2 : ℤ) ^ n = 2 ^ (n - k) * 2 ^ k
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hfactor]
  have hkbound : (6 : ℤ) * (3 ^ k - 2 ^ k) ≤ 2 ^ k * 3 ^ k := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · have hm : (2 : ℤ) ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
      have hp : 0 ≤ (2 : ℤ) ^ k := by positivity
      have hq : 0 ≤ (3 : ℤ) ^ k := by positivity
      have he := mul_le_mul_of_nonneg_right (show (6 : ℤ) ≤ 2 ^ k by omega) hq
      omega
  calc
    6 * signedShortcutCorrection n x ≤ 6 * (P * ((3 : ℤ) ^ k - 2 ^ k)) := by omega
    _ = P * (6 * ((3 : ℤ) ^ k - 2 ^ k)) := by ring
    _ ≤ P * (2 ^ k * 3 ^ k) := mul_le_mul_of_nonneg_left hkbound (by dsimp [P]; positivity)
    _ = (P * 2 ^ k) * 3 ^ k := by ring

private def ShieldQ : ℤ := 6 * 150094635296999121
private def shieldCenter (arm : Bool) : ℤ :=
  if arm then 54 * 11434924882485926 else 6 * 102914323942373318
private def shieldRadius (arm : Bool) : ℤ := if arm then 9 else 1

private def shieldLow (D d : ℕ) (i j : Bool) : ℤ :=
  2 ^ d * shieldCenter j - shieldCenter i - 2 ^ D * shieldRadius i

private def shieldHigh (D d : ℕ) (i j : Bool) : ℤ :=
  2 ^ d * shieldCenter j - shieldCenter i + 2 ^ D * shieldRadius j

private theorem shieldIntervalEmpty52 :
    ∀ d : Fin 53, d.val ≠ 0 → ∀ crossed : Bool,
      ShieldQ * (min (shieldHigh 52 d.val false crossed) (shieldHigh 52 d.val true (!crossed)) /
        ShieldQ) <
      max (shieldLow 52 d.val false crossed) (shieldLow 52 d.val true (!crossed)) := by
  decide +kernel

/-- Every signed integer packet offset satisfying both necessary intervals has D at least 53. -/
theorem shield_integerOffset_depth_ge_53 {D d : ℕ} {crossed : Bool} {z : ℤ}
    (hd : 0 < d) (hdD : d ≤ D)
    (hL : shieldLow D d false crossed ≤ ShieldQ * z ∧ ShieldQ * z ≤ shieldHigh D d false crossed)
    (hU : shieldLow D d true (!crossed) ≤ ShieldQ * z ∧
      ShieldQ * z ≤ shieldHigh D d true (!crossed)) : 53 ≤ D := by
  by_contra h
  have hD : D ≤ 52 := by omega
  have hpow : (2 : ℤ) ^ D ≤ 2 ^ 52 := pow_le_pow_right₀ (by norm_num) hD
  have hmul (a : Bool) : (2 : ℤ) ^ D * shieldRadius a ≤ 2 ^ 52 * shieldRadius a :=
    mul_le_mul_of_nonneg_right hpow (by cases a <;> decide)
  have hlow (i j : Bool) : shieldLow 52 d i j ≤ shieldLow D d i j := by
    unfold shieldLow
    have := hmul i
    omega
  have hhigh (i j : Bool) : shieldHigh D d i j ≤ shieldHigh 52 d i j := by
    unfold shieldHigh
    have := hmul j
    omega
  have hZl : max (shieldLow 52 d false crossed) (shieldLow 52 d true (!crossed)) ≤ ShieldQ * z :=
    max_le (le_trans (hlow _ _) hL.1) (le_trans (hlow _ _) hU.1)
  have hZu : ShieldQ * z ≤ min (shieldHigh 52 d false crossed) (shieldHigh 52 d true (!crossed)) :=
    le_min (le_trans hL.2 (hhigh _ _)) (le_trans hU.2 (hhigh _ _))
  have hQ : 0 < ShieldQ := by decide
  have hz : z ≤ min (shieldHigh 52 d false crossed) (shieldHigh 52 d true (!crossed)) / ShieldQ :=
    (Int.le_ediv_iff_mul_le hQ).2 (by simpa only [mul_comm] using hZu)
  have hbad := shieldIntervalEmpty52 ⟨d, by omega⟩ (Nat.ne_of_gt hd) crossed
  exact not_lt_of_ge (le_trans hZl (mul_le_mul_of_nonneg_left hz hQ.le)) hbad

private def shieldRawArm (a : Bool) (v : ℤ) : ℤ :=
  let b := 126768278387294290 + 184884258895036416 * v
  if a then 9 * b - 1 else b

private def shieldImage (a : Bool) : ℤ :=
  if a then 11434924882485926 else 102914323942373318

private def shieldMultiplier (a : Bool) : ℤ :=
  if a then 3 ^ 34 else 3 ^ 36

/-- Exact signed affine section of the two original physical arms. -/
theorem shield_physical_section32 (a : Bool) (v : ℤ) :
    (shortcutRationalNumeratorStep 1)^[32] (shieldRawArm a v) =
      shieldImage a + shieldMultiplier a * v := by
  cases a
  · have hr : shieldRawArm false v = 126768278387294290 + 2 ^ 32 * (3 ^ 16 * v) := by
      unfold shieldRawArm
      simp only [Bool.false_eq_true, ite_false]
      norm_num
      ring
    rw [hr, shortcutRationalNumeratorIterate_add_pow]
    rw [show shortcutRationalOddCount 1 32 126768278387294290 = 20 by decide]
    rw [show (shortcutRationalNumeratorStep 1)^[32] 126768278387294290 =
      102914323942373318 by decide]
    unfold shieldImage shieldMultiplier
    norm_num
    ring
  · have hr : shieldRawArm true v = 1140914505485648609 + 2 ^ 32 * (3 ^ 18 * v) := by
      unfold shieldRawArm
      simp only [ite_true]
      norm_num
      ring
    rw [hr, shortcutRationalNumeratorIterate_add_pow]
    rw [show shortcutRationalOddCount 1 32 1140914505485648609 = 16 by decide]
    rw [show (shortcutRationalNumeratorStep 1)^[32] 1140914505485648609 =
      11434924882485926 by decide]
    unfold shieldImage shieldMultiplier
    norm_num
    ring

private def shieldSection (a : Bool) (v : ℤ) : ℤ :=
  shieldImage a + shieldMultiplier a * v

private def shieldFinalSlope (a : Bool) (n : ℕ) (v : ℤ) : ℤ :=
  shieldMultiplier a * 3 ^ (shortcutRationalOddCount 1 n (shieldSection a v))

private theorem shield_interval_of_contact {E d : ℕ} {a b : Bool} {x y : ℤ}
    (meet : (shortcutRationalNumeratorStep 1)^[E + d] (shieldSection a x) =
      (shortcutRationalNumeratorStep 1)^[E] (shieldSection b y))
    (slope : shieldFinalSlope a (E + d) x = shieldFinalSlope b E y) :
    shieldLow (E + d) d a b ≤ ShieldQ * (x - 2 ^ d * y) ∧
      ShieldQ * (x - 2 ^ d * y) ≤ shieldHigh (E + d) d a b := by
  let D := E+d
  let A := (3 : ℤ) ^ (shortcutRationalOddCount 1 D (shieldSection a x))
  let B := (3 : ℤ) ^ (shortcutRationalOddCount 1 E (shieldSection b y))
  let P := shieldFinalSlope a D x
  let W := (2 : ℤ) ^ d
  have hP : 0 < P := by
    unfold P shieldFinalSlope
    have hp : 0 < shieldMultiplier a := by cases a <;> decide
    positivity
  have ha : shieldMultiplier a * A = P := rfl
  have hb : shieldMultiplier b * B = P := slope.symm
  have haC : ShieldQ * shieldImage a = shieldMultiplier a * shieldCenter a := by
    cases a <;> decide
  have hbC : ShieldQ * shieldImage b = shieldMultiplier b * shieldCenter b := by
    cases b <;> decide
  have haR : ShieldQ = 6 * shieldMultiplier a * shieldRadius a := by cases a <;> decide
  have hbR : ShieldQ = 6 * shieldMultiplier b * shieldRadius b := by cases b <;> decide
  have har : 0 ≤ shieldMultiplier a * shieldRadius a := by cases a <;> decide
  have hbr : 0 ≤ shieldMultiplier b * shieldRadius b := by cases b <;> decide
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hpw : (2 : ℤ) ^ D = W * 2 ^ E := by
    dsimp [D, W]
    rw [Nat.add_comm, pow_add]
  obtain ⟨ca, hca, haBound, haEq⟩ := shield_signedShortcut_affine_error D (shieldSection a x)
  obtain ⟨cb, hcb, hbBound, hbEq⟩ := shield_signedShortcut_affine_error E (shieldSection b y)
  change 6 * ca ≤ 2 ^ D * A at haBound
  change 6 * cb ≤ 2 ^ E * B at hbBound
  change 2 ^ D * (shortcutRationalNumeratorStep 1)^[D] (shieldSection a x) =
    A * shieldSection a x + ca at haEq
  change 2 ^ E * (shortcutRationalNumeratorStep 1)^[E] (shieldSection b y) =
    B * shieldSection b y + cb at hbEq
  have hw : A * shieldSection a x + ca = W * (B * shieldSection b y + cb) := by
    calc
      _ = 2 ^ D * (shortcutRationalNumeratorStep 1)^[D] (shieldSection a x) := haEq.symm
      _ = W * (2 ^ E * (shortcutRationalNumeratorStep 1)^[E] (shieldSection b y)) := by
        rw [meet, hpw, mul_assoc]
      _ = _ := by rw [hbEq]
  have haQ : ShieldQ * ca ≤ P * (2 ^ D * shieldRadius a) := calc
    ShieldQ * ca = shieldMultiplier a * shieldRadius a * (6 * ca) := by rw [haR]; ring
    _ ≤ shieldMultiplier a * shieldRadius a * (2 ^ D * A) :=
      mul_le_mul_of_nonneg_left haBound har
    _ = P * (2 ^ D * shieldRadius a) := by rw [← ha]; ring
  have hbQ : ShieldQ * cb ≤ P * (2 ^ E * shieldRadius b) := calc
    ShieldQ * cb = shieldMultiplier b * shieldRadius b * (6 * cb) := by rw [hbR]; ring
    _ ≤ shieldMultiplier b * shieldRadius b * (2 ^ E * B) :=
      mul_le_mul_of_nonneg_left hbBound hbr
    _ = P * (2 ^ E * shieldRadius b) := by rw [← hb]; ring
  have scalar (a : Bool) (G z : ℤ) (eq : shieldMultiplier a * G = P)
      (constant : ShieldQ * shieldImage a = shieldMultiplier a * shieldCenter a) :
      ShieldQ * (G * shieldSection a z) = P * (ShieldQ * z + shieldCenter a) := by
    unfold shieldSection
    calc
      _ = G * (ShieldQ * shieldImage a) + (shieldMultiplier a * G) * (ShieldQ * z) := by ring
      _ = _ := by rw [constant, ← eq]; ring
  have hExact : P * (ShieldQ * (x - W * y) - (W * shieldCenter b - shieldCenter a)) =
      W * (ShieldQ * cb) - ShieldQ * ca := by
    have multiplied := congrArg (ShieldQ * ·) hw
    have hleft := scalar a A x ha haC
    have hright := scalar b B y hb hbC
    linear_combination multiplied - hleft + W * hright
  have hEnvelope : W * (ShieldQ * cb) ≤ P * (2 ^ D * shieldRadius b) := calc
    _ ≤ W * (P * (2 ^ E * shieldRadius b)) := mul_le_mul_of_nonneg_left hbQ hW
    _ = _ := by rw [hpw]; ring
  have qpos : 0 ≤ ShieldQ := by decide
  have hbNonneg := mul_nonneg hW (mul_nonneg qpos hcb)
  have haNonneg := mul_nonneg qpos hca
  constructor
  · apply le_of_mul_le_mul_left _ hP
    change P * (W * shieldCenter b - shieldCenter a - 2 ^ D * shieldRadius a) ≤
      P * (ShieldQ * (x - W * y))
    linear_combination -hExact + haQ + hbNonneg
  · apply le_of_mul_le_mul_left _ hP
    change P * (ShieldQ * (x - W * y)) ≤
      P * (W * shieldCenter b - shieldCenter a + 2 ^ D * shieldRadius b)
    linear_combination hExact + hEnvelope + haNonneg

/-- Both matched physical-arm contacts force at least 53 binary bits on the buyer. -/
theorem shield_signedCanonicalPacket_depth_ge_53 {E d : ℕ} {c : Bool} {x y : ℤ}
    (shrink : 0 < d)
    (meet : ∀ a : Bool, (shortcutRationalNumeratorStep 1)^[E+d+32] (shieldRawArm a x) =
      (shortcutRationalNumeratorStep 1)^[E+32] (shieldRawArm (a != c) y))
    (slope : ∀ a : Bool,
      shieldFinalSlope a (E+d) x = shieldFinalSlope (a != c) E y) : 53 ≤ E + d := by
  have sectionMeet (a : Bool) :
      (shortcutRationalNumeratorStep 1)^[E+d] (shieldSection a x) =
      (shortcutRationalNumeratorStep 1)^[E] (shieldSection (a != c) y) := by
    have h := meet a
    rw [iterate_add_apply _ (E+d) 32, iterate_add_apply _ E 32, shield_physical_section32,
      shield_physical_section32] at h
    exact h
  have hLo := shield_interval_of_contact (sectionMeet false) (slope false)
  have hHi := shield_interval_of_contact (sectionMeet true) (slope true)
  cases c
  · exact shield_integerOffset_depth_ge_53 (crossed := false) shrink (by omega) hLo hHi
  · exact shield_integerOffset_depth_ge_53 (crossed := true) shrink (by omega) hLo hHi

#print axioms shield_physical_section32
#print axioms shield_integerOffset_depth_ge_53
#print axioms shield_signedCanonicalPacket_depth_ge_53

end CollatzConjecture
