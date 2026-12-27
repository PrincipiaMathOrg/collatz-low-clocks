import Mathlib

namespace CdeaNecessaryWindow

/-- Block `A^a`: letter `A x = (x - 2) / 2`, applied `a` times. -/
def blockA (a : ℕ) (x : ℚ) : ℚ := (1 / 2 : ℚ) ^ a * x - 2 * (1 - (1 / 2 : ℚ) ^ a)

/-- Block `C^n`: letter `C x = (x + c) / 2`, applied `n` times. -/
def blockC (c : ℚ) (n : ℕ) (x : ℚ) : ℚ :=
  (1 / 2 : ℚ) ^ n * x + c * (1 - (1 / 2 : ℚ) ^ n)

/-- Block `D^d`: letter `D x = (3x + c) / 2`, applied `d` times. -/
def blockD (c : ℚ) (d : ℕ) (x : ℚ) : ℚ :=
  (3 / 2 : ℚ) ^ d * x + c * ((3 / 2 : ℚ) ^ d - 1)

/-- Block `E^s`: letter `E x = (3x - 2) / 2`, applied `s` times. -/
def blockE (s : ℕ) (x : ℚ) : ℚ :=
  (3 / 2 : ℚ) ^ s * x - 2 * ((3 / 2 : ℚ) ^ s - 1)

/-- `CDEA(s)`: counts `C = s + δ, D = d, E = s, A = a`, left to right from `0`. -/
def runCDEA (c : ℚ) (s a d δ : ℕ) : ℚ :=
  blockA a (blockE s (blockD c d (blockC c (s + δ) 0)))

/-- `ACDE(σ)`: counts `A = s+a-σ, C = σ+δ, D = s+d-σ, E = σ`. -/
def runACDEAt (c : ℚ) (s a d δ σ : ℕ) : ℚ :=
  blockE σ (blockD c (s + d - σ) (blockC c (σ + δ) (blockA (s + a - σ) 0)))

/-- `DEAC(σ)`: counts `D = s+d-σ, E = σ, A = s+a-σ, C = σ+δ`. -/
def runDEACAt (c : ℚ) (s a d δ σ : ℕ) : ℚ :=
  blockC c (σ + δ) (blockA (s + a - σ) (blockE σ (blockD c (s + d - σ) 0)))

/-- `EACD(σ)`: counts `E = σ, A = s+a-σ, C = σ+δ, D = s+d-σ`. -/
def runEACDAt (c : ℚ) (s a d δ σ : ℕ) : ℚ :=
  blockD c (s + d - σ) (blockC c (σ + δ) (blockA (s + a - σ) (blockE σ 0)))

/-- `v(c)` for `v = D^d E^s` (blocks left to right, applied to `c`). -/
def vOf (c : ℚ) (s d : ℕ) : ℚ := blockE s (blockD c d c)

/-- `v_s(c)` for `v_s = D^d E^s A^a` (blocks left to right, applied to `c`). -/
def vsOf (c : ℚ) (s a d : ℕ) : ℚ := blockA a (vOf c s d)

/-- Exact `ACDE(s)` gap formula. -/
theorem gap_acde (c : ℚ) (s a d δ : ℕ) :
    runACDEAt c s a d δ s - runCDEA c s a d δ =
      (1 - (1 / 2 : ℚ) ^ a) *
        ((vOf c s d + 2)
          - (2 + c) * (3 / 2 : ℚ) ^ (s + d) * (1 / 2 : ℚ) ^ (s + δ)) := by
  unfold runACDEAt runCDEA vOf blockA blockC blockD blockE
  rw [show s + d - s = d from by omega, show s + a - s = a from by omega,
    pow_add (3 / 2 : ℚ) s d]
  ring

/-- Exact `DEAC(s)` gap identity. -/
theorem gap_deac (c : ℚ) (s a d δ : ℕ) :
    runDEACAt c s a d δ s - runCDEA c s a d δ =
      (1 - (1 / 2 : ℚ) ^ (s + δ)) * (c - vsOf c s a d) := by
  unfold runDEACAt runCDEA vsOf vOf blockA blockC blockD blockE
  rw [show s + d - s = d from by omega, show s + a - s = a from by omega]
  ring

/-- (1), corrected form: the delegated statement omitted a lower bound on `c`
(it is false for `c < -2`, e.g. `s=1, a=1, d=0, δ=1, c=-9`).
For `-2 < c`, `a ≥ 1`, `s + δ ≥ 1`, if `CDEA(s)` strictly beats both
`ACDE(s)` and `DEAC(s)`, then `(3/2)^d > 2^(a+δ) * (4/3)^s`. -/
theorem necessary_of_beats {c : ℚ} {s a d δ : ℕ}
    (hc : -2 < c) (ha : 1 ≤ a) (hsδ : 1 ≤ s + δ)
    (hacde : runACDEAt c s a d δ s < runCDEA c s a d δ)
    (hdeac : runDEACAt c s a d δ s < runCDEA c s a d δ) :
    (2 : ℚ) ^ (a + δ) * (4 / 3 : ℚ) ^ s < (3 / 2 : ℚ) ^ d := by
  set U : ℚ := (3 / 2 : ℚ) ^ d with hUdef
  set V : ℚ := (3 / 2 : ℚ) ^ s with hVdef
  set X : ℚ := (1 / 2 : ℚ) ^ a with hXdef
  set t : ℚ := (1 / 2 : ℚ) ^ (s + δ) with htdef
  have hU : 0 < U := by positivity
  have hV : 0 < V := by positivity
  have hX : 0 < X := by positivity
  have ht : 0 < t := by positivity
  have hX1 : X < 1 := by
    rw [hXdef]
    calc (1 / 2 : ℚ) ^ a ≤ (1 / 2 : ℚ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ < 1 := by norm_num
  have ht1 : t < 1 := by
    rw [htdef]
    calc (1 / 2 : ℚ) ^ (s + δ) ≤ (1 / 2 : ℚ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hsδ
      _ < 1 := by norm_num
  -- ACDE win: v(c) + 2 < (2+c) V U t
  have hgapA := gap_acde c s a d δ
  simp only [← hXdef, ← htdef] at hgapA
  have h1 : vOf c s d + 2 < (2 + c) * V * U * t := by
    have hneg : (1 - X) *
        ((vOf c s d + 2) - (2 + c) * (3 / 2 : ℚ) ^ (s + d) * t) < 0 := by
      rw [← hgapA]; linarith
    have hlt : vOf c s d + 2 - (2 + c) * (3 / 2 : ℚ) ^ (s + d) * t < 0 := by
      rcases mul_neg_iff.mp hneg with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · linarith
    have heq : (2 + c) * (3 / 2 : ℚ) ^ (s + d) * t = (2 + c) * V * U * t := by
      rw [pow_add, hUdef, hVdef]; ring
    linarith
  -- DEAC win: c < v_s(c) = X (v(c) + 2) - 2
  have hgapD := gap_deac c s a d δ
  simp only [← htdef] at hgapD
  have h2 : c < vsOf c s a d := by
    have hneg : (1 - t) * (c - vsOf c s a d) < 0 := by
      rw [← hgapD]; linarith
    rcases mul_neg_iff.mp hneg with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith
  have hvs : vsOf c s a d = X * (vOf c s d + 2) - 2 := by
    unfold vsOf blockA; ring
  have h2' : c + 2 < X * (vOf c s d + 2) := by linarith
  have hc2' : (0 : ℚ) < c + 2 := by linarith
  have hcomb : c + 2 < X * ((2 + c) * V * U * t) :=
    lt_of_lt_of_le h2' (mul_le_mul_of_nonneg_left h1.le hX.le)
  have h1lt : (1 : ℚ) < U * (X * V * t) := by
    have h : (c + 2) * 1 < (c + 2) * (U * (X * V * t)) := by
      have heq : X * ((2 + c) * V * U * t) = (c + 2) * (U * (X * V * t)) := by ring
      rw [heq] at hcomb
      linarith
    exact lt_of_mul_lt_mul_left h hc2'.le
  -- X * V * t = (3/4)^s * (1/2)^(a+δ)
  have hprod : X * V * t = (3 / 4 : ℚ) ^ s * (1 / 2 : ℚ) ^ (a + δ) := by
    rw [hXdef, hVdef, htdef, pow_add (1 / 2 : ℚ) s δ,
      show (3 / 4 : ℚ) ^ s = (3 / 2 : ℚ) ^ s * (1 / 2 : ℚ) ^ s from by
        rw [← mul_pow]; norm_num,
      pow_add (1 / 2 : ℚ) a δ]
    ring
  rw [hprod] at h1lt
  have hpos : (0 : ℚ) < (3 / 4 : ℚ) ^ s * (1 / 2 : ℚ) ^ (a + δ) := by positivity
  have hgoal : (2 : ℚ) ^ (a + δ) * (4 / 3 : ℚ) ^ s
      = 1 / ((3 / 4 : ℚ) ^ s * (1 / 2 : ℚ) ^ (a + δ)) := by
    rw [show (4 / 3 : ℚ) ^ s = 1 / (3 / 4 : ℚ) ^ s from by
          rw [div_pow, div_pow]; norm_num,
      show (2 : ℚ) ^ (a + δ) = 1 / (1 / 2 : ℚ) ^ (a + δ) from by
          rw [div_pow]; norm_num]
    field_simp
  rw [hgoal, div_lt_iff₀ hpos]
  linarith [h1lt]

set_option maxHeartbeats 3200000 in
/-- (2) For `s = 4, a = 1` and `(3/2)^d > 16 * 2^δ`, with `U = (3/2)^d`,
every partner in `{ACDE, DEAC, EACD}` at every `σ ≤ 5` is strictly below
`CDEA(4)` exactly when `162 / (162U - 113) < c < 130 / (81 * (U - 1))`. -/
theorem window_iff {c : ℚ} {d δ : ℕ}
    (hUcond : 16 * (2 : ℚ) ^ δ < (3 / 2 : ℚ) ^ d) :
    (∀ σ : ℕ, σ ≤ 5 →
      runACDEAt c 4 1 d δ σ < runCDEA c 4 1 d δ ∧
      runDEACAt c 4 1 d δ σ < runCDEA c 4 1 d δ ∧
      runEACDAt c 4 1 d δ σ < runCDEA c 4 1 d δ) ↔
    162 / (162 * (3 / 2 : ℚ) ^ d - 113) < c ∧
      c < 130 / (81 * ((3 / 2 : ℚ) ^ d - 1)) := by
  have hU16 : (16 : ℚ) < (3 / 2 : ℚ) ^ d := by
    have h2δ : (1 : ℚ) ≤ (2 : ℚ) ^ δ := one_le_pow₀ (by norm_num)
    linarith
  have hd7 : 7 ≤ d := by
    by_contra h
    push Not at h
    have hle : (3 / 2 : ℚ) ^ d ≤ (3 / 2 : ℚ) ^ 6 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hle
    linarith
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 7 := ⟨d - 7, by omega⟩
  -- binding gap formulas
  have hDEAC4 : runDEACAt c 4 1 (d' + 7) δ 4 - runCDEA c 4 1 (d' + 7) δ
      = ((1 / 2 : ℚ) ^ δ - 16) *
          (162 * (3 / 2 : ℚ) ^ (d' + 7) * c - 113 * c - 162) / 512 := by
    unfold runDEACAt runCDEA blockA blockC blockD blockE
    norm_num [pow_add]
    ring
  have hACDE5 : runACDEAt c 4 1 (d' + 7) δ 5 - runCDEA c 4 1 (d' + 7) δ
      = (81 * ((3 / 2 : ℚ) ^ (d' + 7) - 1) * c - 130) / 16 := by
    unfold runACDEAt runCDEA blockA blockC blockD blockE
    rw [show (4 : ℕ) + (d' + 7) = d' + 11 from by omega,
      Nat.add_sub_assoc (by norm_num : 5 ≤ 11) d']
    norm_num [pow_add]
    ring
  set U : ℚ := (3 / 2 : ℚ) ^ (d' + 7) with hUdef
  set q : ℚ := (1 / 2 : ℚ) ^ δ with hqdef
  have hU : 0 < U := by positivity
  have hq : 0 < q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hqdef]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hUq : 16 < U * q := by
    have h2q : (2 : ℚ) ^ δ * q = 1 := by
      rw [hqdef, ← mul_pow]; norm_num
    have h := mul_lt_mul_of_pos_right hUcond hq
    rw [show 16 * (2 : ℚ) ^ δ * q = 16 from by
      have : 16 * (2 : ℚ) ^ δ * q = 16 * ((2 : ℚ) ^ δ * q) := by ring
      rw [this, h2q]; norm_num] at h
    exact h
  have hUeq : U = 2187 / 128 * (3 / 2 : ℚ) ^ d' := by
    rw [hUdef, pow_add]; norm_num; ring
  constructor
  · intro h
    have h4 := (h 4 (by norm_num)).2.1
    have h5 := (h 5 (by norm_num)).1
    have hlo' : 162 < (162 * U - 113) * c := by
      have hgap : ((q - 16) * (162 * U * c - 113 * c - 162)) / 512 < 0 := by
        rw [← hDEAC4]; linarith
      have hq16 : q - 16 < 0 := by linarith
      have hpos : 0 < 162 * U * c - 113 * c - 162 := by
        by_contra hcon
        push Not at hcon
        have hnonneg : 0 ≤ ((q - 16) * (162 * U * c - 113 * c - 162)) / 512 := by
          apply div_nonneg _ (by norm_num)
          exact mul_nonneg_of_nonpos_of_nonpos hq16.le hcon
        linarith
      linarith
    have hhi' : 81 * (U - 1) * c < 130 := by
      have hgap : (81 * (U - 1) * c - 130) / 16 < 0 := by
        rw [← hACDE5]; linarith
      linarith
    constructor
    · rw [div_lt_iff₀ (by linarith : (0 : ℚ) < 162 * U - 113)]
      linarith
    · rw [lt_div_iff₀ (by linarith : (0 : ℚ) < 81 * (U - 1))]
      linarith
  · intro h σ hσ
    have hlo' : 162 < (162 * U - 113) * c := by
      have := (div_lt_iff₀ (by linarith : (0 : ℚ) < 162 * U - 113)).mp h.1
      linarith
    have hhi' : 81 * (U - 1) * c < 130 := by
      have := (lt_div_iff₀ (by linarith : (0 : ℚ) < 81 * (U - 1))).mp h.2
      linarith
    have hc0 : 0 < c := by
      by_contra hcon
      push Not at hcon
      have : (162 * U - 113) * c ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hcon
      linarith
    interval_cases σ <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      simp only [runACDEAt, runDEACAt, runEACDAt, runCDEA, blockA, blockC, blockD, blockE] <;>
      rw [show (4 : ℕ) + (d' + 7) = d' + 11 from by omega,
        Nat.add_sub_assoc (by omega) d'] <;>
      norm_num [pow_add] <;>
      nlinarith [hlo', hhi', hU16, hUq, hq, hq1, hc0, hUeq,
        mul_pos (show (0 : ℚ) < U - 16 by linarith) hc0,
        mul_pos (show (0 : ℚ) < U * q - 16 by linarith) hc0,
        mul_nonneg (show (0 : ℚ) ≤ 1 - q by linarith) (mul_nonneg hU.le hc0.le),
        mul_pos hU hc0, mul_pos hU hq,
        mul_lt_mul_of_pos_right hlo' hq,
        mul_lt_mul_of_pos_right hhi' hq,
        mul_lt_mul_of_pos_right hlo' hU,
        mul_lt_mul_of_pos_right hhi' hU]

#print axioms gap_acde
#print axioms gap_deac
#print axioms necessary_of_beats
#print axioms window_iff

end CdeaNecessaryWindow
