import Mathlib

/-!
# Alpha collision bound for replay labels

Part lean-a2664c3da8b9 (context n-5435829e88; plain statement as in n-a3d380b4d0).
A replay label is `(x, k) : ℤ × ℕ`; one shortcut step sends it to `(x/2, k)` for even `x`
and to `((3x+1)/2, k+1)` for odd `x`. Its normalized centre is `α(x,k) = (x + 1/2)/3^k`.

* `alpha_step` : `α(step p) = α(p)/2 + e` with `e = 1/(4·3^k)` (even) or `1/(12·3^k)` (odd).
* `alpha_iterate` : `α(p) = 2^d α(step^d p) - S` with `0 ≤ S ≤ (2^d - 1)/(2·3^k)`.
* `collision_bound` : if `step^i p = step^i p'` for some `i ≤ d`, `1 ≤ d`, then
  `|α p - α p'| < 2^(d-1) / 3^min(k,k')`.
* `no_collision_of_separated` : a label separated from another by at least that bound
  never collides with it within `d` steps (so it may be dropped from a collision replay).
-/

namespace AlphaCollisionCore

/-- One shortcut step on a replay label. -/
def lstep (p : ℤ × ℕ) : ℤ × ℕ :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2) else ((3 * p.1 + 1) / 2, p.2 + 1)

/-- Normalized centre of a label. -/
noncomputable def alpha (p : ℤ × ℕ) : ℚ := ((p.1 : ℚ) + 1 / 2) / 3 ^ p.2

theorem lstep_snd_ge (p : ℤ × ℕ) : p.2 ≤ (lstep p).2 := by
  unfold lstep; split_ifs <;> simp

theorem iterate_snd_ge (d : ℕ) (p : ℤ × ℕ) : p.2 ≤ (lstep^[d] p).2 := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact le_trans (lstep_snd_ge p) (ih _)

/-- The step increment `e(p) ∈ (0, 1/(4·3^k)]`. -/
theorem alpha_step (p : ℤ × ℕ) :
    ∃ e : ℚ, 0 ≤ e ∧ e ≤ 1 / (4 * 3 ^ p.2) ∧ alpha (lstep p) = alpha p / 2 + e := by
  rcases p with ⟨x, k⟩
  have hk : (0 : ℚ) < 3 ^ k := by positivity
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · obtain ⟨m, hm⟩ : ∃ m, x = 2 * m := ⟨x / 2, by omega⟩
    have hd : x / 2 = m := by omega
    have hl : lstep (x, k) = (m, k) := by simp [lstep, h, hd]
    refine ⟨1 / (4 * 3 ^ k), by positivity, le_refl _, ?_⟩
    rw [hl]
    simp only [alpha]
    rw [hm]
    push_cast
    field_simp
    ring
  · obtain ⟨m, hm⟩ : ∃ m, x = 2 * m + 1 := ⟨x / 2, by omega⟩
    have hne : ¬ x % 2 = 0 := by omega
    have hd : (3 * x + 1) / 2 = 3 * m + 2 := by omega
    refine ⟨1 / (12 * 3 ^ k), by positivity, ?_, ?_⟩
    · apply one_div_le_one_div_of_le (by positivity); linarith
    · have hl : lstep (x, k) = (3 * m + 2, k + 1) := by simp [lstep, hne, hd]
      rw [hl]
      simp only [alpha]
      rw [hm]
      push_cast
      rw [pow_succ]
      field_simp
      ring

/-- Iterated representation `α p = 2^d α(step^d p) - S`, `0 ≤ S ≤ (2^d - 1)/(2·3^k)`. -/
theorem alpha_iterate (d : ℕ) (p : ℤ × ℕ) :
    ∃ S : ℚ, 0 ≤ S ∧ S ≤ (2 ^ d - 1) / (2 * 3 ^ p.2) ∧
      alpha p = 2 ^ d * alpha (lstep^[d] p) - S := by
  induction d generalizing p with
  | zero => exact ⟨0, le_refl _, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨e, he0, he1, hstep⟩ := alpha_step p
    obtain ⟨S, hS0, hS1, hrep⟩ := ih (lstep p)
    have hk : (0 : ℚ) < 3 ^ p.2 := by positivity
    have hk1 : (3 : ℚ) ^ p.2 ≤ 3 ^ (lstep p).2 :=
      pow_le_pow_right₀ (by norm_num) (lstep_snd_ge p)
    have hpow : (1 : ℚ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have hS1' : S ≤ (2 ^ d - 1) / (2 * 3 ^ p.2) := by
      apply le_trans hS1
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      linarith
    refine ⟨2 * S + 2 * e, by linarith, ?_, ?_⟩
    · have h1 : 2 * S ≤ 2 * ((2 ^ d - 1) / (2 * 3 ^ p.2)) := by linarith
      have h2 : 2 * e ≤ 2 * (1 / (4 * 3 ^ p.2)) := by linarith
      calc 2 * S + 2 * e ≤ 2 * ((2 ^ d - 1) / (2 * 3 ^ p.2)) + 2 * (1 / (4 * 3 ^ p.2)) := by
            linarith
        _ = (2 ^ (d + 1) - 1) / (2 * 3 ^ p.2) := by
            field_simp
            ring
    · rw [Function.iterate_succ_apply]
      have : alpha p = 2 * alpha (lstep p) - 2 * e := by rw [hstep]; ring
      rw [this, hrep]
      ring

/-- Two labels that coincide after a common number `i ≤ d` of steps have close centres. -/
theorem collision_bound {p p' : ℤ × ℕ} {d i : ℕ} (hd : 1 ≤ d) (hi : i ≤ d)
    (hcol : lstep^[i] p = lstep^[i] p') :
    |alpha p - alpha p'| < 2 ^ (d - 1) / 3 ^ min p.2 p'.2 := by
  obtain ⟨S, hS0, hS1, hrep⟩ := alpha_iterate i p
  obtain ⟨S', hS0', hS1', hrep'⟩ := alpha_iterate i p'
  set m := min p.2 p'.2
  have hm : (0 : ℚ) < 3 ^ m := by positivity
  have hmp : (3 : ℚ) ^ m ≤ 3 ^ p.2 := pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
  have hmp' : (3 : ℚ) ^ m ≤ 3 ^ p'.2 := pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
  have hpi : (1 : ℚ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hb : ∀ k : ℕ, (3 : ℚ) ^ m ≤ 3 ^ k →
      ((2 : ℚ) ^ i - 1) / (2 * 3 ^ k) ≤ ((2 : ℚ) ^ i - 1) / (2 * 3 ^ m) := by
    intro k hk
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hT : alpha p - alpha p' = S' - S := by rw [hrep, hrep', hcol]; ring
  have hle : |alpha p - alpha p'| ≤ (2 ^ i - 1) / (2 * 3 ^ m) := by
    rw [hT, abs_le]
    have := hb _ hmp
    have := hb _ hmp'
    constructor <;> linarith
  have hlt : (2 ^ i - 1) / (2 * 3 ^ m) < (2 : ℚ) ^ (d - 1) / 3 ^ m := by
    have hid : (2 : ℚ) ^ i ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hi
    have hdd : (2 : ℚ) ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 := mul_le_mul_of_nonneg_right hid hm.le
    rw [hdd] at h3
    rw [div_lt_div_iff₀ (by positivity) hm]
    nlinarith [h3, hm]
  exact lt_of_le_of_lt hle hlt

/-- A label separated from another by at least `2^(d-1)/3^min(k,k')` collides with it
at no common step `i ≤ d`. -/
theorem no_collision_of_separated {p p' : ℤ × ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hsep : 2 ^ (d - 1) / 3 ^ min p.2 p'.2 ≤ |alpha p - alpha p'|) :
    ∀ i ≤ d, lstep^[i] p ≠ lstep^[i] p' := by
  intro i hi hcol
  exact absurd (collision_bound hd hi hcol) (not_lt.mpr hsep)

end AlphaCollisionCore
