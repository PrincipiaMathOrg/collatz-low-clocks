import Mathlib

namespace CdeaThrDeltaBound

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

/-- `CDEA(s)` at parameter `δ`: counts `C = s + δ, D = d, E = s, A = a`,
letters acting left to right from `0`. -/
def runCDEA (c : ℚ) (s a d δ : ℕ) : ℚ :=
  blockA a (blockE s (blockD c d (blockC c (s + δ) 0)))

/-- `ACDE(s)`, same counts, left to right from `0`. -/
def runACDE (c : ℚ) (s a d δ : ℕ) : ℚ :=
  blockE s (blockD c d (blockC c (s + δ) (blockA a 0)))

/-- `DEAC(s)`, same counts, left to right from `0`. -/
def runDEAC (c : ℚ) (s a d δ : ℕ) : ℚ :=
  blockC c (s + δ) (blockA a (blockE s (blockD c d 0)))

/-- `v(c)` for `v = D^d E^s` (blocks left to right, applied to `c`). -/
def vOf (c : ℚ) (s d : ℕ) : ℚ := blockE s (blockD c d c)

/-- `v_s(c)` for `v_s = D^d E^s A^a` (blocks left to right, applied to `c`). -/
def vsOf (c : ℚ) (s a d : ℕ) : ℚ := blockA a (vOf c s d)

/-- (i) If `a = 0`, the `ACDE(s)` word equals the `CDEA(s)` word,
so `CDEA(s)` does not strictly beat the `ACDE(s)` partner. -/
theorem acde_eq_cdea_of_a_eq_zero (c : ℚ) (s d δ : ℕ) :
    runACDE c s 0 d δ = runCDEA c s 0 d δ := by
  unfold runACDE runCDEA blockA
  norm_num

/-- (ii) Exact `ACDE(s)` gap formula:
`run(ACDE(s)) - run(CDEA(s)) =
  (1 - 2^{-a}) [(v(c) + 2) - (2 + c) (3/2)^{s+d} 2^{-(s+δ)}]`. -/
theorem gap_acde (c : ℚ) (s a d δ : ℕ) :
    runACDE c s a d δ - runCDEA c s a d δ =
      (1 - (1 / 2 : ℚ) ^ a) *
        ((vOf c s d + 2)
          - (2 + c) * (3 / 2 : ℚ) ^ (s + d) * (1 / 2 : ℚ) ^ (s + δ)) := by
  unfold runACDE runCDEA vOf blockA blockC blockD blockE
  rw [pow_add (3 / 2 : ℚ) s d]
  ring

/-- Exact `DEAC(s)` gap identity (sign is `δ`-free):
`run(DEAC(s)) - run(CDEA(s)) = (1 - 2^{-(s+δ)}) (c - v_s(c))`. -/
theorem gap_deac (c : ℚ) (s a d δ : ℕ) :
    runDEAC c s a d δ - runCDEA c s a d δ =
      (1 - (1 / 2 : ℚ) ^ (s + δ)) * (c - vsOf c s a d) := by
  unfold runDEAC runCDEA vsOf vOf blockA blockC blockD blockE
  ring

/-- Closed form `v(c) + 2 = 4 + (2cU - c - 2) V`
with `U = (3/2)^d`, `V = (3/2)^s`. -/
theorem vOf_add_two (c : ℚ) (s d : ℕ) :
    vOf c s d + 2 = 4 + (2 * c * (3 / 2 : ℚ) ^ d - c - 2) * (3 / 2 : ℚ) ^ s := by
  unfold vOf blockD blockE
  ring

/-- (iii) For `δ ≥ 1` and `0 < c < 2`, if `CDEA(s)` strictly beats
both `ACDE(s)` and `DEAC(s)`, then `c < 6 / (2^{δ+2} - 3)`. -/
theorem bound_of_beats {c : ℚ} {s a d δ : ℕ}
    (hδ : 1 ≤ δ) (hc0 : 0 < c) (hc2 : c < 2)
    (hacde : runACDE c s a d δ < runCDEA c s a d δ)
    (hdeac : runDEAC c s a d δ < runCDEA c s a d δ) :
    c < 6 / ((2 : ℚ) ^ (δ + 2) - 3) := by
  have ha : 1 ≤ a := by
    by_contra h
    interval_cases a
    rw [acde_eq_cdea_of_a_eq_zero] at hacde
    exact lt_irrefl _ hacde
  set U : ℚ := (3 / 2 : ℚ) ^ d with hUdef
  set V : ℚ := (3 / 2 : ℚ) ^ s with hVdef
  set X : ℚ := (1 / 2 : ℚ) ^ a with hXdef
  set t : ℚ := (1 / 2 : ℚ) ^ (s + δ) with htdef
  have hU : 0 < U := by positivity
  have hV : 0 < V := by positivity
  have hX : 0 < X := by positivity
  have ht : 0 < t := by positivity
  have hX1 : X ≤ 1 / 2 := by
    rw [hXdef]
    calc (1 / 2 : ℚ) ^ a ≤ (1 / 2 : ℚ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 1 / 2 := by norm_num
  -- ACDE win: v(c) + 2 < (2+c) V U t
  have hgapA := gap_acde c s a d δ
  simp only [← hXdef, ← htdef] at hgapA
  have h1 : vOf c s d + 2 < (2 + c) * V * U * t := by
    have hneg : (1 - X) *
        ((vOf c s d + 2) - (2 + c) * (3 / 2 : ℚ) ^ (s + d) * t) < 0 := by
      rw [← hgapA]; linarith
    have hfactor : (0 : ℚ) < 1 - X := by linarith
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
  have ht1 : t ≤ 1 / 2 := by
    rw [htdef]
    calc (1 / 2 : ℚ) ^ (s + δ) ≤ (1 / 2 : ℚ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have h2 : c < vsOf c s a d := by
    have hneg : (1 - t) * (c - vsOf c s a d) < 0 := by
      rw [← hgapD]; linarith
    rcases mul_neg_iff.mp hneg with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith
  have hvs : vsOf c s a d = X * (vOf c s d + 2) - 2 := by
    unfold vsOf blockA; ring
  have h2' : c + 2 < X * (vOf c s d + 2) := by linarith
  -- combine: 1 < U * (X * V * t)
  have hc2' : (0 : ℚ) < c + 2 := by linarith
  have hcomb : c + 2 < X * ((2 + c) * V * U * t) :=
    lt_of_lt_of_le h2' (mul_le_mul_of_nonneg_left h1.le hX.le)
  have h1lt : (1 : ℚ) < U * (X * V * t) := by
    have h : (c + 2) * 1 < (c + 2) * (U * (X * V * t)) := by
      have heq : X * ((2 + c) * V * U * t) = (c + 2) * (U * (X * V * t)) := by ring
      rw [heq] at hcomb
      linarith
    exact lt_of_mul_lt_mul_left h hc2'.le
  -- X * V * t ≤ (1/2)^{δ+1}
  have hVt : V * t ≤ (1 / 2 : ℚ) ^ δ := by
    have hVle : V ≤ (2 : ℚ) ^ s := by
      rw [hVdef]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) s
    have ht' : t = (1 / 2 : ℚ) ^ s * (1 / 2 : ℚ) ^ δ := by
      rw [htdef, pow_add]
    have h2s : (2 : ℚ) ^ s * (1 / 2 : ℚ) ^ s = 1 := by
      rw [← mul_pow]; norm_num
    calc V * t ≤ (2 : ℚ) ^ s * ((1 / 2 : ℚ) ^ s * (1 / 2 : ℚ) ^ δ) := by
          rw [ht']
          exact mul_le_mul_of_nonneg_right hVle (by positivity)
      _ = (1 / 2 : ℚ) ^ δ := by
          have : (2 : ℚ) ^ s * ((1 / 2 : ℚ) ^ s * (1 / 2 : ℚ) ^ δ)
              = ((2 : ℚ) ^ s * (1 / 2 : ℚ) ^ s) * (1 / 2 : ℚ) ^ δ := by ring
          rw [this, h2s, one_mul]
  have hXVt : X * V * t ≤ (1 / 2 : ℚ) ^ (δ + 1) := by
    have h : X * (V * t) ≤ (1 / 2) * (1 / 2 : ℚ) ^ δ :=
      mul_le_mul hX1 hVt (by positivity) (by norm_num)
    have heq1 : X * V * t = X * (V * t) := by ring
    have heq2 : (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ δ = (1 / 2 : ℚ) ^ (δ + 1) := by
      rw [pow_succ']
    linarith
  -- hence U > 2^{δ+1}
  have hUbig : (2 : ℚ) ^ (δ + 1) < U := by
    have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ (δ + 1) := by positivity
    have h : (1 : ℚ) < U * (1 / 2 : ℚ) ^ (δ + 1) :=
      lt_of_lt_of_le h1lt (mul_le_mul_of_nonneg_left hXVt hU.le)
    have heq : (1 / 2 : ℚ) ^ (δ + 1) = 1 / (2 : ℚ) ^ (δ + 1) := by
      rw [div_pow]; norm_num
    rw [heq] at h
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ (δ + 1) := by positivity
    have := (lt_div_iff₀ h2pos).mp (by
      have h' : (1 : ℚ) < U / (2 : ℚ) ^ (δ + 1) := by
        rw [div_eq_mul_one_div]; exact h
      exact h')
    linarith
  -- key inequality from h1 and v(c)+2 closed form, divided by U V
  have hv := vOf_add_two c s d
  simp only [← hUdef, ← hVdef] at hv
  have hA : 2 * c * U * V < (c + 2) * V + (c + 2) * U * V * t := by
    nlinarith [h1, hv]
  have hAdiv : 2 * c < (c + 2) / U + (c + 2) * t := by
    have hUVpos : (0 : ℚ) < U * V := mul_pos hU hV
    calc 2 * c = (2 * c * U * V) / (U * V) := by field_simp
      _ < ((c + 2) * V + (c + 2) * U * V * t) / (U * V) :=
          div_lt_div_of_pos_right hA hUVpos
      _ = (c + 2) / U + (c + 2) * t := by field_simp
  have htδ : t ≤ (1 / 2 : ℚ) ^ δ := by
    have : V * t ≤ (1 / 2 : ℚ) ^ δ := hVt
    have hV1 : (1 : ℚ) ≤ V := by
      rw [hVdef]
      exact one_le_pow₀ (by norm_num)
    nlinarith [this, ht, hV1]
  have hUinv : (c + 2) / U < (c + 2) / (2 : ℚ) ^ (δ + 1) :=
    div_lt_div_of_pos_left hc2' (by positivity) hUbig
  have hkey : c * (2 : ℚ) ^ (δ + 2) < 3 * (c + 2) := by
    have hpow : (2 : ℚ) ^ (δ + 2) = 2 * (2 : ℚ) ^ (δ + 1) := by
      rw [pow_succ]; ring
    have hhalf : (1 / 2 : ℚ) ^ δ = 2 / (2 : ℚ) ^ (δ + 1) := by
      rw [div_pow, pow_succ]
      field_simp
      ring
    have h3 : 2 * c < (c + 2) / (2 : ℚ) ^ (δ + 1) + (c + 2) * (2 / (2 : ℚ) ^ (δ + 1)) := by
      have h4 : (c + 2) * t ≤ (c + 2) * (2 / (2 : ℚ) ^ (δ + 1)) := by
        rw [← hhalf]
        exact mul_le_mul_of_nonneg_left htδ hc2'.le
      linarith
    have h5 : (2 * c) * (2 : ℚ) ^ (δ + 1) < 3 * (c + 2) := by
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (δ + 1) := by positivity
      have h := mul_lt_mul_of_pos_right h3 hpos
      have heq : ((c + 2) / (2 : ℚ) ^ (δ + 1)
          + (c + 2) * (2 / (2 : ℚ) ^ (δ + 1))) * (2 : ℚ) ^ (δ + 1)
          = 3 * (c + 2) := by field_simp; ring
      rw [heq] at h
      exact h
    rw [hpow]
    linarith
  -- solve for c
  have hden : (0 : ℚ) < (2 : ℚ) ^ (δ + 2) - 3 := by
    have h8 : (8 : ℚ) ≤ (2 : ℚ) ^ (δ + 2) := by
      calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
        _ ≤ (2 : ℚ) ^ (δ + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [lt_div_iff₀ hden]
  nlinarith [hkey]

#print axioms acde_eq_cdea_of_a_eq_zero
#print axioms gap_acde
#print axioms gap_deac
#print axioms vOf_add_two
#print axioms bound_of_beats

end CdeaThrDeltaBound
