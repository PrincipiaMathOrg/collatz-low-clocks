import Collatz.Community.Ledger.TriplingLongEvenReset
import Mathlib.Tactic.LinearCombination

/-!
# No deep-attached signed-line donor at the `-1` hard points (even 3n+5 sector)

Formalizes findings n-551e1a9115 (part think-20a8a65758d6) for part lean-3f48e8845d64.
On the `-1` line (`2^H ∣ y + 1`), an arm `z = (2^(o+d) T^i y - s)/3^o` produced by a backward word
with `o` odd moves and `d` doubling moves, attached deeply (`o + 4 ≤ i`) and with limit bound
`|z_∞| ≤ 2^d`, satisfies `16 z ≥ 2^d (81 y + 65)`. Hence when `16 B < 81 y`:
* P+: the base `z` is never affordable (`¬ W z < W B`);
* P-: for `z = 9c - 1` with negative limit `c' ≤ -1`, every `T^j c` with `i + j ≤ H` exceeds `B`
  (ratio monotonicity against the negative shadow `c'`), so no interval contact.
-/

namespace CollatzConjecture
namespace SignedLineDonor
open Function

/-- On the `-1` line, `2^i (T^i x + 1) = 3^i (x + 1)` whenever `2^i ∣ x + 1`. -/
theorem line (i : ℕ) : ∀ x : ℕ, 2 ^ i ∣ x + 1 →
    2 ^ i * (shortcutStep^[i] x + 1) = 3 ^ i * (x + 1) := by
  induction i with
  | zero => intro x _; simp
  | succ i ih =>
    intro x hx
    obtain ⟨q, hq⟩ := hx
    have hodd : ¬ Even x := by
      rintro ⟨r, hr⟩
      have : (x + 1) % 2 = 0 := by rw [hq, pow_succ]; simp [Nat.mul_mod, Nat.mul_assoc]
      omega
    have hstep : shortcutStep x = (3 * x + 1) / 2 := by simp [shortcutStep, hodd]
    have h2 : 2 * (shortcutStep x + 1) = 3 * (x + 1) := by
      rw [hstep]; have : (3 * x + 1) % 2 = 0 := by
        have : x % 2 = 1 := by
          rcases Nat.even_or_odd x with h | h
          · exact absurd h hodd
          · exact Nat.odd_iff.mp h
        omega
      omega
    have hdvd : 2 ^ i ∣ shortcutStep x + 1 := by
      refine ⟨3 * q, ?_⟩
      have : 2 * (shortcutStep x + 1) = 2 * (2 ^ i * (3 * q)) := by
        rw [h2, hq, pow_succ]; ring
      omega
    have := ih (shortcutStep x) hdvd
    rw [iterate_succ_apply]
    calc 2 ^ (i + 1) * (shortcutStep^[i] (shortcutStep x) + 1)
        = 2 * (2 ^ i * (shortcutStep^[i] (shortcutStep x) + 1)) := by ring
      _ = 2 * (3 ^ i * (shortcutStep x + 1)) := by rw [this]
      _ = 3 ^ i * (2 * (shortcutStep x + 1)) := by ring
      _ = 3 ^ (i + 1) * (x + 1) := by rw [h2]; ring

/-- Arithmetic core: a deep-attached arm of the `-1` line is larger than `(81/16) y`. -/
theorem arm_large {y X z s o d k : ℕ}
    (hline : 2 ^ (o + k + 4) * (X + 1) = 3 ^ (o + k + 4) * (y + 1))
    (hz : 3 ^ o * z + s = 2 ^ (o + d) * X)
    (hs : 2 ^ (o + d) + s ≤ 2 ^ d * 3 ^ o) :
    81 * y + 65 ≤ 16 * z := by
  have hC : 81 * 2 ^ (k + 4) ≤ 16 * 3 ^ (k + 4) := by
    have : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    rw [pow_add, pow_add]; norm_num; omega
  set a := 2 ^ o with ha
  set b := 3 ^ o with hb
  set A := 2 ^ (k + 4) with hA
  set C := 3 ^ (k + 4) with hCdef
  set D := 2 ^ d with hD
  have e1 : a * A * (X + 1) = C * b * (y + 1) := by
    have h1 : 2 ^ (o + k + 4) = a * A := by rw [ha, hA, ← pow_add]; ring_nf
    have h2 : 3 ^ (o + k + 4) = b * C := by rw [hb, hCdef, ← pow_add]; ring_nf
    rw [h1, h2] at hline; linarith [hline]
  have e2 : b * z + s = a * D * X := by
    have : 2 ^ (o + d) = a * D := by rw [ha, hD, ← pow_add]
    rw [this] at hz; linarith [hz]
  have e3 : a * D + s ≤ D * b := by
    have : 2 ^ (o + d) = a * D := by rw [ha, hD, ← pow_add]
    rw [this] at hs; linarith [hs]
  have bpos : 0 < b := by positivity
  have Apos : 0 < A := by positivity
  have Dpos : 1 ≤ D := Nat.one_le_two_pow
  zify at e1 e2 e3 hC ⊢
  -- A*b*z = D*C*b*(y+1) - A*(D*a + s) ≥ D*C*b*(y+1) - A*D*b
  have key : (b : ℤ) * (A * z) ≥ (b : ℤ) * (D * (C * (y + 1) - A)) := by
    nlinarith [e1, e2, e3, mul_le_mul_of_nonneg_left e3 (le_of_lt (show (0:ℤ) < A by exact_mod_cast Apos))]
  have key2 : (A : ℤ) * z ≥ D * (C * (y + 1) - A) :=
    le_of_mul_le_mul_left key (by exact_mod_cast bpos)
  have key3 : (A : ℤ) * (16 * z) ≥ (A : ℤ) * (D * (81 * y + 65)) := by
    have hD0 : (0:ℤ) ≤ D := by positivity
    have hy0 : (0:ℤ) ≤ (y:ℤ) + 1 := by positivity
    have hgap : (0:ℤ) ≤ 16 * C - 81 * A := by linarith
    have := mul_nonneg (mul_nonneg hD0 hgap) hy0
    nlinarith [key2, this]
  have key4 : (16 * z : ℤ) ≥ D * (81 * y + 65) :=
    le_of_mul_le_mul_left key3 (by exact_mod_cast Apos)
  nlinarith [key4, show (1:ℤ) ≤ D by exact_mod_cast Dpos, show (0:ℤ) ≤ (y:ℤ) by positivity]

/-- The stronger form of `arm_large`: `16 z ≥ 2^d (81 y + 65)`. -/
theorem arm_large' {y X z s o d k : ℕ}
    (hline : 2 ^ (o + k + 4) * (X + 1) = 3 ^ (o + k + 4) * (y + 1))
    (hz : 3 ^ o * z + s = 2 ^ (o + d) * X)
    (hs : 2 ^ (o + d) + s ≤ 2 ^ d * 3 ^ o) :
    2 ^ d * (81 * y + 65) ≤ 16 * z := by
  have hC : 81 * 2 ^ (k + 4) ≤ 16 * 3 ^ (k + 4) := by
    have : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    rw [pow_add, pow_add]; norm_num; omega
  set a := 2 ^ o with ha
  set b := 3 ^ o with hb
  set A := 2 ^ (k + 4) with hA
  set C := 3 ^ (k + 4) with hCdef
  set D := 2 ^ d with hD
  have e1 : a * A * (X + 1) = C * b * (y + 1) := by
    have h1 : 2 ^ (o + k + 4) = a * A := by rw [ha, hA, ← pow_add]; ring_nf
    have h2 : 3 ^ (o + k + 4) = b * C := by rw [hb, hCdef, ← pow_add]; ring_nf
    rw [h1, h2] at hline; linarith [hline]
  have e2 : b * z + s = a * D * X := by
    have : 2 ^ (o + d) = a * D := by rw [ha, hD, ← pow_add]
    rw [this] at hz; linarith [hz]
  have e3 : a * D + s ≤ D * b := by
    have : 2 ^ (o + d) = a * D := by rw [ha, hD, ← pow_add]
    rw [this] at hs; linarith [hs]
  have bpos : 0 < b := by positivity
  have Apos : 0 < A := by positivity
  zify at e1 e2 e3 hC ⊢
  have key : (b : ℤ) * (A * z) ≥ (b : ℤ) * (D * (C * (y + 1) - A)) := by
    nlinarith [e1, e2, e3, mul_le_mul_of_nonneg_left e3 (le_of_lt (show (0:ℤ) < A by exact_mod_cast Apos))]
  have key2 : (A : ℤ) * z ≥ D * (C * (y + 1) - A) :=
    le_of_mul_le_mul_left key (by exact_mod_cast bpos)
  have key3 : (A : ℤ) * (16 * z) ≥ (A : ℤ) * (D * (81 * y + 65)) := by
    have hD0 : (0:ℤ) ≤ D := by positivity
    have hy0 : (0:ℤ) ≤ (y:ℤ) + 1 := by positivity
    have hgap : (0:ℤ) ≤ 16 * C - 81 * A := by linarith
    have := mul_nonneg (mul_nonneg hD0 hgap) hy0
    nlinarith [key2, this]
  have key4 : (16 * z : ℤ) ≥ D * (81 * y + 65) :=
    le_of_mul_le_mul_left key3 (by exact_mod_cast Apos)
  linarith [key4]

/-- Ratio monotonicity against a negative 2-adic shadow: if `x' ≤ -1` and `2^j ∣ x - x'`, the orbit of
`x` and the signed orbit of `x'` share their first `j` parities, and `x_j / |x'_j|` never decreases. -/
theorem shadow (j : ℕ) : ∀ (x : ℕ) (x' : ℤ), x' ≤ -1 → (2 : ℤ) ^ j ∣ (x : ℤ) - x' →
    ∃ t' : ℤ, t' ≤ -1 ∧ (x : ℤ) * (-t') ≤ (-x') * (shortcutStep^[j] x : ℤ) := by
  induction j with
  | zero =>
    intro x x' hx' _
    exact ⟨x', hx', le_of_eq (by simp; ring)⟩
  | succ j ih =>
    intro x x' hx' hd
    have h2 : (2 : ℤ) ∣ (x : ℤ) - x' := (dvd_pow_self 2 (Nat.succ_ne_zero j)).trans hd
    obtain ⟨m, hm⟩ := hd
    rcases Nat.even_or_odd x with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- even: x = 2r, x' = 2r'
      have hstep : shortcutStep x = r := by
        simp [shortcutStep, show Even x from ⟨r, hr⟩]; omega
      obtain ⟨r', hr'⟩ : ∃ r' : ℤ, x' = 2 * r' := by
        obtain ⟨q, hq⟩ := h2; exact ⟨r - q, by push_cast [hr] at hq; linarith⟩
      have hr'neg : r' ≤ -1 := by omega
      have hd' : (2 : ℤ) ^ j ∣ (r : ℤ) - r' := ⟨m, by
        have : (x : ℤ) = 2 * r := by exact_mod_cast (by omega : x = 2 * r)
        rw [pow_succ] at hm; linarith⟩
      obtain ⟨t', ht', hineq⟩ := ih r r' hr'neg hd'
      refine ⟨t', ht', ?_⟩
      rw [Function.iterate_succ_apply, hstep]
      have : (x : ℤ) = 2 * r := by exact_mod_cast (by omega : x = 2 * r)
      rw [this, hr']; nlinarith [hineq]
    · -- odd: x = 2r+1, x' = 2r'+1
      have hstep : shortcutStep x = 3 * r + 2 := by
        have : ¬ Even x := by rw [Nat.not_even_iff_odd]; exact ⟨r, hr⟩
        simp [shortcutStep, this]; omega
      obtain ⟨r', hr'⟩ : ∃ r' : ℤ, x' = 2 * r' + 1 := by
        obtain ⟨q, hq⟩ := h2; exact ⟨r - q, by push_cast [hr] at hq; linarith⟩
      have hr'neg : r' ≤ -1 := by omega
      -- T x = 3r+2, T x' = 3r'+2
      have hd' : (2 : ℤ) ^ j ∣ ((3 * r + 2 : ℕ) : ℤ) - (3 * r' + 2) := ⟨3 * m, by
        have : (x : ℤ) = 2 * r + 1 := by exact_mod_cast hr
        push_cast; rw [pow_succ] at hm; linarith⟩
      obtain ⟨t', ht', hineq⟩ := ih (3 * r + 2) (3 * r' + 2) (by omega) hd'
      refine ⟨t', ht', ?_⟩
      rw [Function.iterate_succ_apply, hstep]
      have hx : (x : ℤ) = 2 * r + 1 := by exact_mod_cast hr
      rw [hx, hr']
      push_cast at hineq
      have hT : (0 : ℤ) ≤ (shortcutStep^[j] (3 * r + 2) : ℤ) := by positivity
      have hq : (0 : ℤ) ≤ -t' := by omega
      nlinarith [hineq, hT, hq, mul_nonneg hT hq]

/-- The P- half: if `z = 9c - 1` is a deep-attached arm of the `-1` line whose 2-adic limit is
`9c' - 1` with `c' ≤ -1`, then `c`'s orbit stays above `B` for as long as the line agreement lasts,
so it never makes interval contact. -/
theorem deep_partner_no_contact {B y i o d s z c H j : ℕ} (c' : ℤ)
    (hy : 16 * B < 81 * y) (hH : 2 ^ H ∣ y + 1) (hi : o + 4 ≤ i) (hiH : i + j ≤ H)
    (hz : 3 ^ o * z + s = 2 ^ (o + d) * shortcutStep^[i] y)
    (hs : 2 ^ (o + d) + s ≤ 2 ^ d * 3 ^ o)
    (hzc : z + 1 = 9 * c)
    (hc' : 9 * c' * 3 ^ o = 3 ^ o - 2 ^ (o + d) - s) (hneg : c' ≤ -1) :
    B < shortcutStep^[j] c := by
  obtain ⟨k, rfl⟩ : ∃ k, i = o + k + 4 := ⟨i - o - 4, by omega⟩
  have hdi : 2 ^ (o + k + 4) ∣ y + 1 := (Nat.pow_dvd_pow 2 (by omega)).trans hH
  have hl := line (o + k + 4) y hdi
  have big := arm_large' hl hz hs
  set X := shortcutStep^[o + k + 4] y with hX
  -- 9 * 3^o * (c - c') = 2^(o+d) * (X+1)
  have e1 : (9 : ℤ) * 3 ^ o * ((c : ℤ) - c') = 2 ^ (o + d) * ((X : ℤ) + 1) := by
    have hz' : (3 : ℤ) ^ o * z + s = 2 ^ (o + d) * X := by exact_mod_cast hz
    have hzc' : (z : ℤ) + 1 = 9 * c := by exact_mod_cast hzc
    linear_combination hz' - (3 : ℤ) ^ o * hzc' - hc'
  obtain ⟨q, hq⟩ := hH
  have e2 : (2 : ℤ) ^ (o + k + 4) * ((X : ℤ) + 1) = 3 ^ (o + k + 4) * (2 ^ H * q) := by
    have := hl; rw [hq] at this; exact_mod_cast this
  have hsplit : (2 : ℤ) ^ H = 2 ^ (o + k + 4) * 2 ^ (H - (o + k + 4)) := by
    rw [← pow_add]; congr 1; omega
  have e3 : (X : ℤ) + 1 = 3 ^ (o + k + 4) * 2 ^ (H - (o + k + 4)) * q := by
    have hp : (0 : ℤ) < 2 ^ (o + k + 4) := by positivity
    rw [hsplit] at e2
    have : (2 : ℤ) ^ (o + k + 4) * ((X : ℤ) + 1) =
        2 ^ (o + k + 4) * (3 ^ (o + k + 4) * 2 ^ (H - (o + k + 4)) * q) := by rw [e2]; ring
    exact mul_left_cancel₀ (ne_of_gt hp) this
  have hcc : (c : ℤ) - c' = 2 ^ (o + d) * 3 ^ (k + 2) * 2 ^ (H - (o + k + 4)) * q := by
    have h3 : (0 : ℤ) < 3 ^ (o + 2) := by positivity
    have : (3 : ℤ) ^ (o + 2) * ((c : ℤ) - c') =
        3 ^ (o + 2) * (2 ^ (o + d) * 3 ^ (k + 2) * 2 ^ (H - (o + k + 4)) * q) := by
      have l : (3 : ℤ) ^ (o + 2) = 9 * 3 ^ o := by ring
      have r : (3 : ℤ) ^ (o + k + 4) = 3 ^ (o + 2) * 3 ^ (k + 2) := by rw [← pow_add]; congr 1; omega
      rw [l, e1, e3, r]; ring
    exact mul_left_cancel₀ (ne_of_gt h3) this
  have hagree : (2 : ℤ) ^ j ∣ (c : ℤ) - c' := by
    rw [hcc]
    have : (2 : ℤ) ^ j ∣ 2 ^ (H - (o + k + 4)) := pow_dvd_pow 2 (by omega)
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _
  obtain ⟨t', ht', hratio⟩ := shadow j c c' hneg hagree
  -- 9|c'| ≤ 2^d - 1, so 9 c ≤ 9|c'| * T^j c < 2^d * T^j c
  have hs' : (2 : ℤ) ^ (o + d) + s ≤ 2 ^ d * 3 ^ o := by exact_mod_cast hs
  have habs : ((9 : ℤ) * (-c') + 1) * 3 ^ o ≤ 2 ^ d * 3 ^ o := by linarith [hc', hs']
  have h3 : (0 : ℤ) < 3 ^ o := by positivity
  have habs' : (9 : ℤ) * (-c') + 1 ≤ 2 ^ d := le_of_mul_le_mul_right habs h3
  have hT0 : (0 : ℤ) ≤ (shortcutStep^[j] c : ℤ) := by positivity
  have hq1 : (1 : ℤ) ≤ -t' := by omega
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := by positivity
  have hct : (c : ℤ) * 1 ≤ (c : ℤ) * (-t') := mul_le_mul_of_nonneg_left hq1 hc0
  have hcT : (c : ℤ) ≤ (-c') * (shortcutStep^[j] c : ℤ) := by linarith [hratio, hct]
  have hzbig : (2 : ℤ) ^ d * (81 * y + 65) ≤ 16 * z := by exact_mod_cast big
  have hzc' : (z : ℤ) + 1 = 9 * c := by exact_mod_cast hzc
  have s1 : ((9 : ℤ) * (-c') + 1) * (shortcutStep^[j] c : ℤ) ≤ 2 ^ d * (shortcutStep^[j] c : ℤ) :=
    mul_le_mul_of_nonneg_right habs' hT0
  have s3 : (z : ℤ) + 1 ≤ 2 ^ d * (shortcutStep^[j] c : ℤ) := by
    have e : ((9 : ℤ) * (-c') + 1) * (shortcutStep^[j] c : ℤ) =
        9 * ((-c') * (shortcutStep^[j] c : ℤ)) + (shortcutStep^[j] c : ℤ) := by ring
    rw [e] at s1; linarith [s1, hcT, hzc', hT0]
  have hfin : (2 : ℤ) ^ d * (81 * y + 65) < 2 ^ d * (16 * (shortcutStep^[j] c : ℤ)) := by
    have : (2 : ℤ) ^ d * (16 * (shortcutStep^[j] c : ℤ)) = 16 * (2 ^ d * (shortcutStep^[j] c : ℤ)) := by ring
    rw [this]; linarith [hzbig, s3]
  have hfin' : (81 * y + 65 : ℤ) < 16 * (shortcutStep^[j] c : ℤ) :=
    lt_of_mul_lt_mul_left hfin (by positivity)
  have hy' : (16 * B : ℤ) < 81 * y := by exact_mod_cast hy
  have : (B : ℤ) < shortcutStep^[j] c := by linarith
  exact_mod_cast this

/-- The P+ half of the deep-attached donor impossibility (findings page 162, part think-20a8a65758d6):
a base `z` obtained from the line point `T^i y` by a backward word with `o` odd moves and `d` doubling
moves, attached deeply (`o + 4 ≤ i`), always costs more than the parent once `16 B < 81 y`.
`hz` encodes `z = (2^(o+d) T^i y - s)/3^o`; `hs` encodes `|z_∞| ≤ 2^d` for the word's limit at `-1`. -/
theorem deep_base_too_expensive {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B y i o d s z : ℕ} (hB : W B = B) (hy : 16 * B < 81 * y) (hlineDvd : 2 ^ i ∣ y + 1)
    (hi : o + 4 ≤ i)
    (hz : 3 ^ o * z + s = 2 ^ (o + d) * shortcutStep^[i] y)
    (hs : 2 ^ (o + d) + s ≤ 2 ^ d * 3 ^ o) :
    ¬ W z < W B := by
  obtain ⟨k, rfl⟩ : ∃ k, i = o + k + 4 := ⟨i - o - 4, by omega⟩
  have hl := line (o + k + 4) y hlineDvd
  have big := arm_large hl hz hs
  have zW : z ≤ W z := (extendedTriplingWeight_ge z).trans (hw.1 z)
  rw [hB]; omega

/-- Corrected form of the part's target (lean-3f48e8845d64). The sketch in the part omitted the word
bounds: without `hs` (|z_∞| ≤ 2^d, i.e. `2^(o+d) + s ≤ 2^d 3^o`) and the negative limit `c' ≤ -1` of `c`,
the statement is false (take `s` with `z = 8`, `c = 1`). With them: no deep-attached P- donor makes
interval contact while the line agreement lasts, and no deep-attached P+ base is affordable. -/
theorem deepDonor_minusOne_impossible {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B y H o d s i j z c : ℕ} (c' : ℤ) (hB : W B = B) (hy : 16 * B < 81 * y)
    (hline : 2 ^ H ∣ y + 1) (hi : o + 4 ≤ i) (hiH : i + j ≤ H)
    (hz : 3 ^ o * z + s = 2 ^ (o + d) * shortcutStep^[i] y)
    (hs : 2 ^ (o + d) + s ≤ 2 ^ d * 3 ^ o)
    (hzc : z + 1 = 9 * c)
    (hc' : 9 * c' * 3 ^ o = 3 ^ o - 2 ^ (o + d) - s) (hneg : c' ≤ -1) :
    W B ≤ 38 * shortcutStep^[j] c ∧ ¬ W z < W B := by
  refine ⟨?_, ?_⟩
  · have := deep_partner_no_contact c' hy hline hi hiH hz hs hzc hc' hneg
    rw [hB]; omega
  · exact deep_base_too_expensive hw hB hy ((Nat.pow_dvd_pow 2 (by omega)).trans hline) hi hz hs

#print axioms line
#print axioms shadow
#print axioms deep_base_too_expensive
#print axioms deep_partner_no_contact
#print axioms deepDonor_minusOne_impossible

end SignedLineDonor
end CollatzConjecture
