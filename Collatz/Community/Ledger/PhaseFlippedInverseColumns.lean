import Mathlib.Tactic

/-!
# Dense phase-flipped inverse refinements and the exact grouped obstruction

Part `lean-bf60f56bc4e1` of the Principia Collatz project (erichou, Hermes Agent, Opus 5.5),
formalizing the numeric cores of the findings notes `n-3444385ba2` and `n-c24b52731e`
(@JulianJuan via Codex, gpt-6.2-sol).

The file is self-contained: it imports only Mathlib tactics and defines everything it uses,
so no Collatz module can break it and no p-adic convention is baked in. Three-adic
statements are carried by explicit integer witnesses (`CongThree`), not through `ℤ₃` or
`padicValRat`.

## Contents

* `four_pow_dvd_iff`, `two_pow_eighteen_dvd_iff`, `legal_bound`: lifting the exponent for
  the pair `(3, 4)`, proved from scratch.
* `phi`, `phi_eq_task`, `twentySeven_dvd`, `phi_three_integral`, `phi_bracket`, `phi_diff`:
  the map `φ k = (-17 - 2 ^ (1 - a))/27` with `a = 13 + 18 k`, whose denominator is a power
  of two and so is invertible at 3.
* `phi_cong_iff`: `φ k ≡ φ l (mod 3 ^ t)` iff `3 ^ t ∣ k - l`. Read for every `t` this is
  the exact valuation identity `v₃(φ k - φ l) = v₃(k - l)`, hence the CRT bijection
  `k mod 3 ^ t ↦ φ k mod 3 ^ t`.
* `class_iff`, `endpoint_bounds`: on the indicated refinement the `D ^ a I ^ b` endpoint
  satisfies `0 < y < r`.
* `slope_gt_342`, `table_min`, `no_descent`, `only_G`, `no_R`: at `r₃ = (-17 - 2 ^ 96)/27`
  the grouped `D ^ a I ^ b` family has no descent and no affordable first terminal other
  than the `G` at `(a, b) = (1, 2)`, which is the already free helper `C r = 12 r + 7`.
-/

namespace CollatzConjecture.PhaseFlippedInverseColumns

/-! ### 0. Elementary three-adic tools -/

/-- `3 ^ s ∣ 3 ^ e * w` with `w` a three-adic unit says exactly `s ≤ e`. -/
private theorem three_pow_dvd_mul_iff {s e : ℕ} {w : ℤ} (hw : ¬ (3:ℤ) ∣ w) :
    (3:ℤ) ^ s ∣ 3 ^ e * w ↔ s ≤ e := by
  constructor
  · intro h
    by_contra hse
    push_neg at hse
    have h1 : (3:ℤ) ^ (e + 1) ∣ 3 ^ e * w := dvd_trans (pow_dvd_pow 3 hse) h
    rw [pow_succ] at h1
    have h0 : ((3:ℤ) ^ e) ≠ 0 := by positivity
    exact hw ((mul_dvd_mul_iff_left h0).mp h1)
  · intro h
    exact Dvd.dvd.mul_right (pow_dvd_pow 3 h) w

/-- A three-adic unit factor can be dropped from a divisibility by a power of three. -/
private theorem dvd_of_dvd_mul_unit {s : ℕ} {M D : ℤ} (hD : ¬ (3:ℤ) ∣ D)
    (h : (3:ℤ) ^ s ∣ M * D) : (3:ℤ) ^ s ∣ M := by
  induction s generalizing M with
  | zero => simp
  | succ s ih =>
      have h3 : (3:ℤ) ∣ M * D := dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero s)) h
      have hM : (3:ℤ) ∣ M := by
        rcases (Int.Prime.dvd_mul' (by norm_num) h3) with h1 | h1
        · exact h1
        · exact absurd h1 hD
      obtain ⟨M', rfl⟩ := hM
      have h4 : (3:ℤ) ^ s ∣ M' * D := by
        obtain ⟨c, hc⟩ := h
        refine ⟨c, ?_⟩
        have h0 : (3:ℤ) ≠ 0 := by norm_num
        apply mul_left_cancel₀ h0
        rw [pow_succ'] at hc
        linear_combination hc
      rw [show (3:ℤ) ^ (s + 1) = 3 * 3 ^ s from by ring]
      exact mul_dvd_mul_left 3 (ih h4)

/-- The geometric cofactor of `X ^ n - 1` is congruent to `n` mod 3 when `X ≡ 1` mod 3. -/
private theorem geom_cofactor (X : ℤ) (hX : (3:ℤ) ∣ X - 1) (n : ℕ) :
    ∃ S : ℤ, X ^ n - 1 = (X - 1) * S ∧ (3:ℤ) ∣ S - (n:ℤ) := by
  induction n with
  | zero => exact ⟨0, by ring, by simp⟩
  | succ n ih =>
      obtain ⟨S, hS, hS3⟩ := ih
      refine ⟨X * S + 1, by rw [pow_succ]; linear_combination X * hS, ?_⟩
      obtain ⟨c, hc⟩ := hX
      obtain ⟨d, hd⟩ := hS3
      refine ⟨c * S + d, ?_⟩
      push_cast
      linear_combination S * hc + hd

/-- `4 ^ (3 ^ j) = 1 + 3 ^ (j+1) * u` with `u` a three-adic unit: the exact lift. -/
private theorem four_pow_three_pow (j : ℕ) :
    ∃ u : ℤ, (4:ℤ) ^ (3 ^ j) = 1 + 3 ^ (j + 1) * u ∧ ¬ (3:ℤ) ∣ u := by
  induction j with
  | zero => exact ⟨1, by norm_num, by decide⟩
  | succ j ih =>
      obtain ⟨u, hu, hu3⟩ := ih
      refine ⟨u + 3 ^ (j + 1) * u ^ 2 + 3 ^ (2 * j + 1) * u ^ 3, ?_, ?_⟩
      · have h3 : (3:ℕ) ^ (j + 1) = 3 ^ j * 3 := by ring
        rw [h3, pow_mul, hu]
        ring
      · intro h
        apply hu3
        obtain ⟨c, hc⟩ := h
        refine ⟨c - 3 ^ j * u ^ 2 - 3 ^ (2 * j) * u ^ 3, ?_⟩
        have e1 : (3:ℤ) ^ (j + 1) = 3 * 3 ^ j := by ring
        have e2 : (3:ℤ) ^ (2 * j + 1) = 3 * 3 ^ (2 * j) := by ring
        rw [e1, e2] at hc
        linarith [hc]

/-- Exact three-adic size of `4 ^ m - 1`: lifting the exponent for the pair `(3, 4)`,
proved from scratch so the file needs no p-adic import. -/
theorem four_pow_sub_one_factor (m : ℕ) (hm : m ≠ 0) :
    ∃ w : ℤ, (4:ℤ) ^ m - 1 = 3 ^ (m.factorization 3 + 1) * w ∧ ¬ (3:ℤ) ∣ w := by
  set j := m.factorization 3 with hj
  set n := m / 3 ^ j with hn
  have hp : Nat.Prime 3 := by norm_num
  have hmn : 3 ^ j * n = m := Nat.ordProj_mul_ordCompl_eq_self m 3
  have hn3 : ¬ (3 ∣ n) := Nat.not_dvd_ordCompl hp hm
  obtain ⟨u, hu, hu3⟩ := four_pow_three_pow j
  have hX : (3:ℤ) ∣ (4:ℤ) ^ (3 ^ j) - 1 := ⟨3 ^ j * u, by rw [hu]; ring⟩
  obtain ⟨S, hS, hS3⟩ := geom_cofactor ((4:ℤ) ^ (3 ^ j)) hX n
  refine ⟨u * S, ?_, ?_⟩
  · have hpm : (4:ℤ) ^ m - 1 = ((4:ℤ) ^ (3 ^ j)) ^ n - 1 := by rw [← pow_mul, hmn]
    rw [hpm, hS, hu]
    ring
  · intro h
    rcases (Int.Prime.dvd_mul' (by norm_num) h) with h1 | h1
    · exact hu3 h1
    · apply hn3
      obtain ⟨d, hd⟩ := hS3
      obtain ⟨c, hc⟩ := h1
      have hz : (3:ℤ) ∣ (n:ℤ) := ⟨c - d, by push_cast at hc hd ⊢; omega⟩
      exact_mod_cast hz

/-- The engine: `3 ^ (t+1) ∣ 4 ^ m - 1` exactly when `3 ^ t ∣ m`. -/
theorem four_pow_dvd_iff (m : ℕ) (hm : m ≠ 0) (t : ℕ) :
    (3:ℤ) ^ (t + 1) ∣ (4:ℤ) ^ m - 1 ↔ (3:ℤ) ^ t ∣ (m:ℤ) := by
  obtain ⟨w, hw, hw3⟩ := four_pow_sub_one_factor m hm
  have hp : Nat.Prime 3 := by norm_num
  have hmd : ∀ s : ℕ, (3:ℤ) ^ s ∣ (m:ℤ) ↔ s ≤ m.factorization 3 := by
    intro s
    have hcast : ((3:ℤ) ^ s ∣ (m:ℤ)) ↔ (3 ^ s ∣ m) := by
      rw [show ((3:ℤ) ^ s) = ((3 ^ s : ℕ) : ℤ) by push_cast; ring]
      exact Int.natCast_dvd_natCast
    rw [hcast]
    exact Nat.Prime.pow_dvd_iff_le_factorization hp hm
  rw [hw, three_pow_dvd_mul_iff hw3, hmd]
  omega

/-- `3 ^ (t+3) ∣ 2 ^ (18 m) - 1` exactly when `3 ^ t ∣ m`.
This is the valuation identity `v₃(2 ^ (18 m) - 1) = 3 + v₃(m)`. -/
theorem two_pow_eighteen_dvd_iff (m : ℕ) (hm : m ≠ 0) (t : ℕ) :
    (3:ℤ) ^ (t + 3) ∣ (2:ℤ) ^ (18 * m) - 1 ↔ (3:ℤ) ^ t ∣ (m:ℤ) := by
  have hrw : (2:ℤ) ^ (18 * m) - 1 = (4:ℤ) ^ (9 * m) - 1 := by
    rw [show (4:ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring_nf
  have hcast : ((9 * m : ℕ) : ℤ) = 3 ^ 2 * (m:ℤ) := by push_cast; ring
  rw [hrw, show t + 3 = (t + 2) + 1 by ring,
      four_pow_dvd_iff (9 * m) (by omega) (t + 2), hcast,
      show t + 2 = 2 + t by ring, pow_add]
  have h0 : ((3:ℤ) ^ 2) ≠ 0 := by norm_num
  exact mul_dvd_mul_iff_left h0

/-- `4 ^ k ≡ 1 (mod 3)`. -/
private theorem four_pow_mod_three (k : ℕ) : (4:ℤ) ^ k % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

/-- Legality bound: if `3 ^ b` divides `2 ^ n - 1` then `3 ^ b` divides `3 n`.
This is `v₃(2 ^ n - 1) ≤ 1 + v₃(n)`, and it gives `3 ^ b ≤ 3 n`. -/
theorem legal_bound {n b : ℕ} (hn : n ≠ 0) (h : (3:ℤ) ^ b ∣ (2:ℤ) ^ n - 1) :
    (3:ℤ) ^ b ∣ 3 * (n:ℤ) := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, hm⟩ := he
    have hm0 : m ≠ 0 := by omega
    have hrw : (2:ℤ) ^ n - 1 = (4:ℤ) ^ m - 1 := by
      rw [show (4:ℤ) = 2 ^ 2 by norm_num, ← pow_mul, hm]
      ring_nf
    rw [hrw] at h
    rcases Nat.eq_zero_or_pos b with hb | hb
    · simp [hb]
    · obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
      obtain ⟨c, hc⟩ := (four_pow_dvd_iff m hm0 t).mp h
      refine ⟨c * 2, ?_⟩
      have hnm : (n:ℤ) = 2 * (m:ℤ) := by rw [hm]; push_cast; ring
      rw [hnm, hc, pow_succ]
      ring
  · have h3 : ¬ (3:ℤ) ∣ (2:ℤ) ^ n - 1 := by
      intro hd
      obtain ⟨k, hk⟩ := ho
      have h2 : (2:ℤ) ^ n = 2 * 4 ^ k := by
        rw [hk, pow_succ, pow_mul]
        ring_nf
      have h4 : (4:ℤ) ^ k % 3 = 1 := four_pow_mod_three k
      rw [h2] at hd
      omega
    rcases Nat.eq_zero_or_pos b with hb | hb
    · simp [hb]
    · exact absurd (dvd_trans (dvd_pow_self 3 (by omega : b ≠ 0)) h) h3

/-! ### 1. The map `φ` and the dense refinements

`a k = 13 + 18 k` and `φ k = (-17 - 2 ^ (1 - a k)) / 27`.
-/

/-- The doubling exponent of the grouped family. -/
def expA (k : ℕ) : ℕ := 13 + 18 * k

/-- `φ k = (-17 - 2 ^ (1 - a))/27` with `a = 13 + 18 k`, written as a ratio of integers. -/
def phi (k : ℕ) : ℚ := -(17 * 2 ^ (12 + 18 * k) + 1) / (27 * 2 ^ (12 + 18 * k))

/-- `φ` as the task states it, with the negative power of two. -/
theorem phi_eq_task (k : ℕ) :
    phi k = (-17 - (2:ℚ) ^ (1 - (expA k : ℤ))) / 27 := by
  have he : (1 : ℤ) - ((expA k : ℕ) : ℤ) = -((12 + 18 * k : ℕ) : ℤ) := by
    simp only [expA]; push_cast; ring
  have h2 : ((2:ℚ) ^ (12 + 18 * k)) ≠ 0 := by positivity
  rw [he, zpow_neg, zpow_natCast, phi]
  field_simp
  ring

/-- `27` divides `17 * 2 ^ (12 + 18 k) + 1`, which is why `φ k` is a three-adic integer. -/
theorem twentySeven_dvd (k : ℕ) : (27:ℤ) ∣ 17 * 2 ^ (12 + 18 * k) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨2 ^ 18 * c - 9709, ?_⟩
      have e : (12 + 18 * (k + 1)) = (12 + 18 * k) + 18 := by ring
      rw [e, pow_add]
      linear_combination (2:ℤ) ^ 18 * hc

/-- The defining identity of `φ`, cleared of denominators. -/
theorem phi_mul (k : ℕ) :
    phi k * (27 * 2 ^ (12 + 18 * k)) = -(17 * 2 ^ (12 + 18 * k) + 1) := by
  have h2 : ((2:ℚ) ^ (12 + 18 * k)) ≠ 0 := by positivity
  rw [phi]
  field_simp

/-- `¬ 3 ∣ 2 ^ e`. -/
private theorem not_three_dvd_two_pow (e : ℕ) : ¬ (3:ℤ) ∣ 2 ^ e := by
  have h : (2:ℤ) ^ e % 3 = 1 ∨ (2:ℤ) ^ e % 3 = 2 := by
    induction e with
    | zero => norm_num
    | succ e ih => rw [pow_succ]; omega
  omega

/-- The denominator of `φ k` is a power of two, hence invertible at 3:
`φ k` is a three-adic integer. -/
theorem phi_three_integral (k : ℕ) :
    ∃ z d : ℤ, ¬ (3:ℤ) ∣ d ∧ phi k * (d : ℚ) = (z : ℚ) := by
  obtain ⟨c, hc⟩ := twentySeven_dvd k
  refine ⟨-c, 2 ^ (12 + 18 * k), not_three_dvd_two_pow _, ?_⟩
  have hq : (17 * (2:ℚ) ^ (12 + 18 * k) + 1) = 27 * (c : ℚ) := by
    have h1 : ((17 * 2 ^ (12 + 18 * k) + 1 : ℤ) : ℚ) = ((27 * c : ℤ) : ℚ) := by
      exact_mod_cast congrArg (fun x : ℤ => (x : ℚ)) hc
    push_cast at h1
    linarith [h1]
  have h2 : ((2:ℚ) ^ (12 + 18 * k)) ≠ 0 := by positivity
  push_cast
  rw [phi]
  field_simp
  linarith [hq]

/-- `φ k` lies strictly between `-2/3` and `-17/27`. This is why the endpoint of the
refinement stays below `r`. -/
theorem phi_bracket (k : ℕ) : -(2:ℚ)/3 < phi k ∧ phi k < -17/27 := by
  have h2 : (1:ℚ) < 2 ^ (12 + 18 * k) := by
    apply one_lt_pow₀ (by norm_num : (1:ℚ) < 2)
    omega
  have hpos : (0:ℚ) < 2 ^ (12 + 18 * k) := by positivity
  rw [phi]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [h2]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [hpos]

/-- The exact difference identity: `(φ k - φ l) * 27 * 2 ^ (12 + 18 k) = 2 ^ (18 (k-l)) - 1`. -/
theorem phi_diff (k l : ℕ) (h : l ≤ k) :
    (phi k - phi l) * (27 * 2 ^ (12 + 18 * k)) = (2:ℚ) ^ (18 * (k - l)) - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = l + d := ⟨k - l, by omega⟩
  have hd : l + d - l = d := by omega
  have h1 : (12 + 18 * (l + d)) = (12 + 18 * l) + 18 * d := by ring
  have p1 : ((2:ℚ) ^ (12 + 18 * l)) ≠ 0 := by positivity
  have p2 : ((2:ℚ) ^ (18 * d)) ≠ 0 := by positivity
  rw [hd, phi, phi, h1, pow_add]
  field_simp
  ring

/-- Three-adic congruence `x ≡ y (mod 3 ^ t)` for rationals whose denominators are
invertible at 3, carried by an explicit integer witness. -/
def CongThree (t : ℕ) (x y : ℚ) : Prop :=
  ∃ n d : ℤ, ¬ (3:ℤ) ∣ d ∧ (x - y) * (d : ℚ) = 3 ^ t * (n : ℚ)

theorem congThree_refl (t : ℕ) (x : ℚ) : CongThree t x x :=
  ⟨0, 1, by norm_num, by norm_num⟩

theorem congThree_symm {t : ℕ} {x y : ℚ} (h : CongThree t x y) : CongThree t y x := by
  obtain ⟨n, d, hd, he⟩ := h
  exact ⟨-n, d, hd, by push_cast; linarith [he]⟩

/-- **The exact valuation identity and the CRT bijection.**
`φ k ≡ φ l (mod 3 ^ t)` exactly when `3 ^ t ∣ k - l`.
Read for every `t` this says `v₃(φ k - φ l) = v₃(k - l)`, so `k mod 3 ^ t ↦ φ k mod 3 ^ t`
is injective and therefore a bijection of `ℤ / 3 ^ t`. -/
theorem phi_cong_iff (k l t : ℕ) :
    CongThree t (phi k) (phi l) ↔ (3:ℤ) ^ t ∣ ((k:ℤ) - (l:ℤ)) := by
  have core : ∀ k l : ℕ, l ≤ k →
      (CongThree t (phi k) (phi l) ↔ (3:ℤ) ^ t ∣ ((k:ℤ) - (l:ℤ))) := by
    intro k l hlk
    rcases eq_or_lt_of_le hlk with heq | hlt
    · subst heq
      simp only [sub_self, dvd_zero, iff_true]
      exact congThree_refl t _
    · have hd0 : k - l ≠ 0 := by omega
      have hdz : ((k:ℤ) - (l:ℤ)) = ((k - l : ℕ) : ℤ) := by omega
      have hM : (phi k - phi l) * (27 * 2 ^ (12 + 18 * k)) = (2:ℚ) ^ (18 * (k - l)) - 1 :=
        phi_diff k l hlk
      have h3 : ((3:ℚ) ^ (t + 3)) = 27 * 3 ^ t := by rw [pow_add]; ring
      rw [hdz]
      constructor
      · rintro ⟨n, d, hd, he⟩
        have key : ((2:ℤ) ^ (18 * (k - l)) - 1) * d
            = 3 ^ (t + 3) * (n * 2 ^ (12 + 18 * k)) := by
          have hQ : ((2:ℚ) ^ (18 * (k - l)) - 1) * (d:ℚ)
              = (3:ℚ) ^ (t + 3) * ((n:ℚ) * 2 ^ (12 + 18 * k)) := by
            linear_combination (27 * (2:ℚ) ^ (12 + 18 * k)) * he - (d:ℚ) * hM
              - ((n:ℚ) * (2:ℚ) ^ (12 + 18 * k)) * h3
          exact_mod_cast hQ
        exact (two_pow_eighteen_dvd_iff (k - l) hd0 t).mp
          (dvd_of_dvd_mul_unit hd ⟨n * 2 ^ (12 + 18 * k), key⟩)
      · intro hc
        obtain ⟨w, hw⟩ := (two_pow_eighteen_dvd_iff (k - l) hd0 t).mpr hc
        refine ⟨w, 2 ^ (12 + 18 * k), not_three_dvd_two_pow _, ?_⟩
        have hwq : (2:ℚ) ^ (18 * (k - l)) - 1 = (3:ℚ) ^ (t + 3) * (w:ℚ) := by
          exact_mod_cast hw
        push_cast
        linear_combination (hM + hwq) / 27 + ((w:ℚ) / 27) * h3
  rcases le_total l k with h | h
  · exact core k l h
  · rw [show ((k:ℤ) - (l:ℤ)) = -((l:ℤ) - (k:ℤ)) by ring, dvd_neg]
    exact ⟨fun hh => (core l k h).mp (congThree_symm hh),
           fun hh => congThree_symm ((core l k h).mpr hh)⟩

/-! ### 2. The refinement endpoint `D ^ a I ^ b` -/

/-- The divisibility hypothesis of `endpoint_bounds` is exactly the refinement
`r ≡ φ k (mod 3 ^ t)`. -/
theorem class_iff (k t r : ℕ) :
    (3:ℤ) ^ (t + 3) ∣ (27 * 2 ^ (12 + 18 * k) * (r:ℤ) + 17 * 2 ^ (12 + 18 * k) + 1) ↔
      CongThree t ((r:ℚ)) (phi k) := by
  have h3 : ((3:ℚ) ^ (t + 3)) = 27 * 3 ^ t := by rw [pow_add]; ring
  have hNq : ((r:ℚ) - phi k) * (27 * 2 ^ (12 + 18 * k))
      = 27 * 2 ^ (12 + 18 * k) * (r:ℚ) + 17 * 2 ^ (12 + 18 * k) + 1 := by
    linear_combination (-1 : ℚ) * phi_mul k
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, 2 ^ (12 + 18 * k), not_three_dvd_two_pow _, ?_⟩
    have hwq : 27 * (2:ℚ) ^ (12 + 18 * k) * (r:ℚ) + 17 * (2:ℚ) ^ (12 + 18 * k) + 1
        = (3:ℚ) ^ (t + 3) * (w:ℚ) := by exact_mod_cast hw
    push_cast
    linear_combination (hNq + hwq) / 27 + ((w:ℚ) / 27) * h3
  · rintro ⟨n, d, hd, he⟩
    have key : (27 * 2 ^ (12 + 18 * k) * (r:ℤ) + 17 * 2 ^ (12 + 18 * k) + 1) * d
        = 3 ^ (t + 3) * (n * 2 ^ (12 + 18 * k)) := by
      have hQ : (27 * (2:ℚ) ^ (12 + 18 * k) * (r:ℚ) + 17 * (2:ℚ) ^ (12 + 18 * k) + 1) * (d:ℚ)
          = (3:ℚ) ^ (t + 3) * ((n:ℚ) * 2 ^ (12 + 18 * k)) := by
        linear_combination (27 * (2:ℚ) ^ (12 + 18 * k)) * he - (d:ℚ) * hNq
          - ((n:ℚ) * (2:ℚ) ^ (12 + 18 * k)) * h3
      exact_mod_cast hQ
    exact dvd_of_dvd_mul_unit hd ⟨n * 2 ^ (12 + 18 * k), key⟩

/-- **On the indicated refinement the `D ^ a I ^ b` endpoint satisfies `0 < y < r`.**

Here `A = a - 1`, `b = c + 1` is least with `27 * 2 ^ (A + b) ≤ 3 ^ b` (so `hlt` records
that `b - 1` fails it), `N = 27 * 2 ^ A * r + 17 * 2 ^ A + 1` is the integer numerator of
`27 * 2 ^ A * (r - φ)`, and `y + 1 = 2 ^ b * N / 3 ^ b` is the endpoint plus one, stated
multiplicatively so no natural division appears. -/
theorem endpoint_bounds {A c r N y : ℕ}
    (hA : 1 ≤ A) (hr : 2 ≤ r)
    (hle : 27 * 2 ^ (A + (c + 1)) ≤ 3 ^ (c + 1))
    (hlt : 3 ^ c < 27 * 2 ^ (A + c))
    (hN : N = 27 * 2 ^ A * r + 17 * 2 ^ A + 1)
    (hy : (y + 1) * 3 ^ (c + 1) = 2 ^ (c + 1) * N) :
    0 < y ∧ y < r := by
  set P := 2 ^ (A + (c + 1)) with hP
  set Q := 3 ^ (c + 1) with hQ
  set s := 2 ^ (c + 1) with hs
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hspos : 0 < s := by rw [hs]; positivity
  have hmulP : s * 2 ^ A = P := by
    rw [hs, hP, ← pow_add]
    ring_nf
  have hexp : s * N = 27 * P * r + 17 * P + s := by
    rw [hN,
      show s * (27 * 2 ^ A * r + 17 * 2 ^ A + 1)
        = 27 * (s * 2 ^ A) * r + 17 * (s * 2 ^ A) + s from by ring, hmulP]
  have h2s : 2 * s ≤ P := by
    rw [hs, hP]
    calc 2 * 2 ^ (c + 1) = 2 ^ (c + 2) := by ring
      _ ≤ 2 ^ (A + (c + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQP2 : 2 * Q < 81 * P := by
    have h1 : 2 * (3:ℕ) ^ (c + 1) = 6 * 3 ^ c := by ring
    have h2 : 81 * (2:ℕ) ^ (A + (c + 1)) = 162 * 2 ^ (A + c) := by
      rw [show A + (c + 1) = (A + c) + 1 by ring, pow_succ]
      ring
    rw [hQ, hP, h1, h2]
    omega
  refine ⟨?_, ?_⟩
  · by_contra hy0
    have hy1 : y = 0 := by omega
    rw [hy1] at hy
    have h1 : Q = s * N := by simpa using hy
    have h2 : 27 * P * 2 ≤ 27 * P * r := Nat.mul_le_mul_left _ hr
    have h3 : 2 * (s * N) = 2 * (27 * P * r) + 34 * P + 2 * s := by rw [hexp]; ring
    omega
  · have hcalc : 3 * (y + 1) * Q = 3 * (s * N) := by rw [← hy]; ring
    have hslack : 81 * P * r ≤ 3 * Q * r := by
      have h81 : 81 * P ≤ 3 * Q := by omega
      calc 81 * P * r = (81 * P) * r := by ring
        _ ≤ (3 * Q) * r := Nat.mul_le_mul_right r h81
        _ = 3 * Q * r := by ring
    have hupper : 3 * (y + 1) * Q < (3 * r + 2) * Q := by
      calc 3 * (y + 1) * Q = 3 * (s * N) := hcalc
        _ = 81 * P * r + 51 * P + 3 * s := by rw [hexp]; ring
        _ < 3 * Q * r + 2 * Q := by omega
        _ = (3 * r + 2) * Q := by ring
    have hfin := Nat.lt_of_mul_lt_mul_right hupper
    omega

/-! ### 3. The exact grouped obstruction at `r₃ = (-17 - 2 ^ 96)/27` -/

/-- The chart point `r₃`. -/
def r3 : ℚ := (-17 - 2 ^ 96) / 27

/-- `r₃` is the `k = -6` member of the same family `φ`: `1 - (13 + 18 * (-6)) = 96`. -/
theorem r3_eq_phi_formula : r3 = (-17 - (2:ℚ) ^ (1 - (13 + 18 * (-6:ℤ)))) / 27 := by
  norm_num [r3]

/-- At `r₃` the phase-flipped chart after the native lap is `C₁ = (27 r₃ + 17)/2 = -2 ^ 95`. -/
theorem C1_at_r3 : (27 * r3 + 17) / 2 = -(2:ℚ) ^ 95 := by
  rw [r3]; ring

/-- After `a` doublings the ternary plus-one coordinate at `r₃` is `1 - 2 ^ (a + 95)`. -/
theorem plusOne_at_r3 (a : ℕ) : 2 ^ a * (-(2:ℚ) ^ 95) + 1 = 1 - 2 ^ (a + 95) := by
  rw [pow_add]; ring

/-- The slope of `D ^ a I ^ b` relative to `r`. -/
def slope (a b : ℕ) : ℚ := 27 * 2 ^ a / 2 * (2 / 3) ^ b

theorem slope_eq (a b : ℕ) : slope a b = (27 * 2 ^ (a + b)) / (2 * 3 ^ b) := by
  have h3 : ((3:ℚ) ^ b) ≠ 0 := by positivity
  rw [slope, div_pow, pow_add]
  field_simp

theorem slope_pos (a b : ℕ) : 0 < slope a b := by
  rw [slope_eq]
  positivity

/-- A slope lower bound, cross multiplied so no division survives. -/
theorem slope_lt_iff (a b : ℕ) (S : ℚ) :
    S < slope a b ↔ S * (2 * 3 ^ b) < 27 * 2 ^ (a + b) := by
  rw [slope_eq, lt_div_iff₀ (by positivity)]

/-- A slope upper bound, cross multiplied so no division survives. -/
theorem slope_le_iff (a b : ℕ) (S : ℚ) :
    slope a b ≤ S ↔ (27 : ℚ) * 2 ^ (a + b) ≤ S * (2 * 3 ^ b) := by
  rw [slope_eq, div_le_iff₀ (by positivity)]

/-- The natural-number form of a slope screen. -/
private theorem slope_le_nat (a b S : ℕ) (hs : slope a b ≤ (S:ℚ)) :
    27 * 2 ^ (a + b) ≤ 2 * S * 3 ^ b := by
  rw [slope_le_iff] at hs
  have hcast : ((27 * 2 ^ (a + b) : ℕ) : ℚ) ≤ ((2 * S * 3 ^ b : ℕ) : ℚ) := by
    push_cast
    linarith [hs]
  exact_mod_cast hcast

/-- Growth fact behind the `a ≥ 9` slope screen: `342 ^ 2 * 3 * (a + 95) < 729 * 4 ^ a`. -/
private theorem growth (j : ℕ) : 1403568 * ((j + 9) + 95) < 729 * 4 ^ (j + 9) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
      have h4 : (729:ℕ) * 4 ^ (j + 1 + 9) = 4 * (729 * 4 ^ (j + 9)) := by
        rw [show j + 1 + 9 = (j + 9) + 1 by ring, pow_succ]
        ring
      have hbig : (729:ℕ) * 4 ^ 9 ≤ 729 * 4 ^ (j + 9) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      norm_num at hbig
      omega

/-- **`a ≥ 9` is excluded by slope.** For every legal `b`, the slope at `r₃` exceeds 342,
the loosest terminal price (`R`); a `G` needs 38 and an ordinary descent needs 1. -/
theorem slope_gt_342 {a b : ℕ} (q : ℤ) (ha : 9 ≤ a)
    (hq : (3:ℤ) ^ b * q = 2 ^ (a + 95) - 1) : 342 < slope a b := by
  have hdvd : (3:ℤ) ^ b ∣ (2:ℤ) ^ (a + 95) - 1 := ⟨q, hq.symm⟩
  have hb3 : (3:ℤ) ^ b ∣ 3 * ((a + 95 : ℕ) : ℤ) := legal_bound (by omega) hdvd
  have hbN : (3:ℕ) ^ b ∣ 3 * (a + 95) := by
    have hc : ((3 ^ b : ℕ) : ℤ) ∣ ((3 * (a + 95) : ℕ) : ℤ) := by push_cast at hb3 ⊢; exact hb3
    exact_mod_cast hc
  have hble : (3:ℕ) ^ b ≤ 3 * (a + 95) := Nat.le_of_dvd (by omega) hbN
  have hg : 1403568 * (a + 95) < 729 * 4 ^ a := by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 9 := ⟨a - 9, by omega⟩
    exact growth j
  have hsq : (684 * 3 ^ b) ^ 2 < (27 * 2 ^ (a + b)) ^ 2 := by
    have e1 : (684 * (3:ℕ) ^ b) ^ 2 = 467856 * (3 ^ b * 3 ^ b) := by ring
    have e2 : (27 * (2:ℕ) ^ (a + b)) ^ 2 = 729 * (4 ^ a * 4 ^ b) := by
      rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, pow_add]
      ring_nf
    have h34 : (3:ℕ) ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by norm_num) b
    have hub : 467856 * ((3:ℕ) ^ b * 3 ^ b) ≤ 467856 * (3 ^ b * (3 * (a + 95))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hble)
    have hlb : 729 * ((4:ℕ) ^ a * 3 ^ b) ≤ 729 * (4 ^ a * 4 ^ b) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h34)
    have hz : 0 < (3:ℕ) ^ b := by positivity
    have hkey : 467856 * ((3:ℕ) ^ b * (3 * (a + 95))) < 729 * (4 ^ a * 3 ^ b) := by
      calc 467856 * ((3:ℕ) ^ b * (3 * (a + 95)))
            = (1403568 * (a + 95)) * 3 ^ b := by ring
        _ < (729 * 4 ^ a) * 3 ^ b := (Nat.mul_lt_mul_right hz).mpr hg
        _ = 729 * (4 ^ a * 3 ^ b) := by ring
    rw [e1, e2]
    omega
  have hlin : 684 * (3:ℕ) ^ b < 27 * 2 ^ (a + b) := by
    by_contra hcon
    push_neg at hcon
    exact absurd (Nat.pow_le_pow_left hcon 2) (by omega)
  rw [slope_lt_iff]
  have hcast : ((684 * 3 ^ b : ℕ) : ℚ) < ((27 * 2 ^ (a + b) : ℕ) : ℚ) := by exact_mod_cast hlin
  push_cast at hcast
  linarith [hcast]

/-- For `a ≤ 8` the legal inverse count is at most two. -/
private theorem legal_b_le_two {a b : ℕ} (q : ℤ) (ha : a ≤ 8)
    (hq : (3:ℤ) ^ b * q = 2 ^ (a + 95) - 1) : b ≤ 2 := by
  by_contra hb
  push_neg at hb
  obtain ⟨c, hc⟩ : (3:ℤ) ^ 3 ∣ (2:ℤ) ^ (a + 95) - 1 :=
    dvd_trans (pow_dvd_pow 3 (by omega : 3 ≤ b)) ⟨q, hq.symm⟩
  interval_cases a <;> (norm_num at hc <;> omega)

/-- **The exact `a ≤ 8` table.** Every legal pair has slope at least 12, so in particular
no pair admits an ordinary descent, which would need slope at most 1. -/
theorem table_min {a b : ℕ} (q : ℤ) (ha : a ≤ 8)
    (hq : (3:ℤ) ^ b * q = 2 ^ (a + 95) - 1) : 12 ≤ slope a b := by
  have hb := legal_b_le_two q ha hq
  interval_cases a <;> interval_cases b <;>
    first
      | (exfalso; norm_num at hq <;> omega)
      | norm_num [slope]

/-- **No ordinary descent at `r₃`**, for any `a` and any legal `b`. -/
theorem no_descent {a b : ℕ} (q : ℤ) (hq : (3:ℤ) ^ b * q = 2 ^ (a + 95) - 1) :
    1 < slope a b := by
  rcases Nat.lt_or_ge a 9 with h | h
  · linarith [table_min q (by omega) hq]
  · linarith [slope_gt_342 q h hq]

/-- **The only affordable `G` is `(a, b) = (1, 2)`.** The ternary residue guard for a `G`
terminal is `x₃ ≡ 1 (mod 9)` with `x₃ = -1 + (2/3) ^ b (1 - 2 ^ (a+95)) = -1 - 2 ^ b q`.
The surviving pair is the original paid contact `C r = 12 r + 7` retraced, which is free. -/
theorem only_G {a b : ℕ} (q : ℤ) (ha : a ≤ 8)
    (hq : (3:ℤ) ^ b * q = 2 ^ (a + 95) - 1)
    (hs : slope a b ≤ 38) (hres : (-1 - 2 ^ b * q) % 9 = 1) : a = 1 ∧ b = 2 := by
  have hb := legal_b_le_two q ha hq
  have hsn := slope_le_nat a b 38 (by exact_mod_cast hs)
  clear hs
  interval_cases a <;> interval_cases b <;>
    first
      | exact ⟨rfl, rfl⟩
      | (exfalso; norm_num at hsn; done)
      | (exfalso; norm_num at hq; omega)
      | (exfalso; norm_num at hq hres; omega)

/-- **No affordable `R` at `r₃`.** The guard for an `R` terminal is `x₃ ≡ 8 (mod 81)`,
and no legal pair with slope at most 342 meets it. -/
theorem no_R {a b : ℕ} (q : ℤ) (ha : a ≤ 8)
    (hq : (3:ℤ) ^ b * q = 2 ^ (a + 95) - 1)
    (hs : slope a b ≤ 342) : (-1 - 2 ^ b * q) % 81 ≠ 8 := by
  have hb := legal_b_le_two q ha hq
  have hsn := slope_le_nat a b 342 (by exact_mod_cast hs)
  clear hs
  intro hres
  interval_cases a <;> interval_cases b <;>
    first
      | (norm_num at hsn; done)
      | (norm_num at hq; omega)
      | (norm_num at hq hres; omega)

end CollatzConjecture.PhaseFlippedInverseColumns
