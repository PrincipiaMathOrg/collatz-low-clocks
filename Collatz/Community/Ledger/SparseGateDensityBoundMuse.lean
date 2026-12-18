import Mathlib

/-!
Sparse gate density bound arithmetic (lean-e0dd8456fb0d), from findings
n-7927576d42 (think-22fdaf8f5193); compare ryansandford's unlanded draft
note n-a60f4eda79. Standalone formalization: the finite geometric density
sum behind `1/(486 * 3^(q0 - r))`, the slope implication at H = 6
(`r + o = 9`), the fifth-power exponent bound `5n < 3q + 100`, the rational
tail bound `<= 3/10000000`, and the `1/3 + 67/10000000 < 1` bookkeeping.
Enumeration counts enter only as explicit hypotheses (`census_total`).
No callback is discharged; this certifies that sparse gates of this shape
cannot sum to the whole `v3 >= 6` class.
-/

namespace SparseGateDensityBoundMuse

open Finset

/-- Auxiliary geometric identity: `∑_{j<N} 2/3^(j+1) = 1 - (1/3)^N` in ℚ. -/
theorem geom3_aux (N : ℕ) :
    (∑ j ∈ range N, (2 : ℚ) / 3 ^ (j + 1)) = 1 - (1 / 3) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    have h1 : (2 : ℚ) / 3 ^ (N + 1) = 2 * (1 / 3) ^ (N + 1) := by
      rw [one_div_pow]
      field_simp
    rw [h1, pow_succ (1 / 3 : ℚ) N]
    ring

/-- Item (1), finite form: `∑_{j<N} 1/(243 * 3^(d+1+j)) ≤ 1/(486 * 3^d)` in ℚ,
the finite partial sum behind `∑_{q ≥ q0} 1/(243 * 3^(q+1-r)) = 1/(486 * 3^(q0-r))`
with `d = q0 - r`. -/
theorem geom3_density_le (d N : ℕ) :
    (∑ j ∈ range N, (1 : ℚ) / (243 * 3 ^ (d + 1 + j))) ≤ 1 / (486 * 3 ^ d) := by
  have ht : ∀ j : ℕ, (1 : ℚ) / (243 * 3 ^ (d + 1 + j))
      = (1 / (486 * 3 ^ d)) * (2 / 3 ^ (j + 1)) := by
    intro j
    have e1 : d + 1 + j = d + (j + 1) := by ring
    rw [e1, pow_add]
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun j _ => ht j), ← Finset.mul_sum, geom3_aux N]
  have hpos : (0 : ℚ) ≤ 1 / (486 * 3 ^ d) := by positivity
  have hle : (1 : ℚ) - (1 / 3) ^ N ≤ 1 := by
    have h0 : (0 : ℚ) ≤ (1 / 3) ^ N := by positivity
    linarith
  calc (1 / (486 * 3 ^ d)) * (1 - (1 / 3) ^ N)
      ≤ (1 / (486 * 3 ^ d)) * 1 := mul_le_mul_of_nonneg_left hle hpos
    _ = 1 / (486 * 3 ^ d) := mul_one _

/-- Item (2), cross-multiplied Nat form: the slope inequality
`81 * 2^(n+q+4) < 78 * 3^(q+o+3)` with `r + o = 9` (H = 6) implies
`2^(n+q+4) * 3^r < 3^(12+q)`. -/
theorem slope_density {n q o r : ℕ} (hro : r + o = 9)
    (h : 81 * 2 ^ (n + q + 4) < 78 * 3 ^ (q + o + 3)) :
    2 ^ (n + q + 4) * 3 ^ r < 3 ^ (12 + q) := by
  have hpos : 0 < 3 ^ r := by positivity
  have hmul : (81 * 2 ^ (n + q + 4)) * 3 ^ r < (78 * 3 ^ (q + o + 3)) * 3 ^ r :=
    mul_lt_mul_of_pos_right h hpos
  have e1 : (78 * 3 ^ (q + o + 3)) * 3 ^ r = 78 * 3 ^ (12 + q) := by
    have hexp : q + o + 3 + r = 12 + q := by omega
    calc (78 * 3 ^ (q + o + 3)) * 3 ^ r
        = 78 * (3 ^ (q + o + 3) * 3 ^ r) := by ring
      _ = 78 * 3 ^ (q + o + 3 + r) := by rw [← Nat.pow_add]
      _ = 78 * 3 ^ (12 + q) := by rw [hexp]
  have e2 : (81 * 2 ^ (n + q + 4)) * 3 ^ r = 81 * (2 ^ (n + q + 4) * 3 ^ r) := by ring
  rw [e1, e2] at hmul
  omega

/-- Item (2), rational form: `3^r / 3^q < 3^12 / 2^(n+q+4)`. -/
theorem slope_density_rat {n q o r : ℕ} (hro : r + o = 9)
    (h : 81 * 2 ^ (n + q + 4) < 78 * 3 ^ (q + o + 3)) :
    (3 : ℚ) ^ r / 3 ^ q < 3 ^ 12 / 2 ^ (n + q + 4) := by
  have hnat := slope_density hro h
  have hrat : (2 : ℚ) ^ (n + q + 4) * 3 ^ r < 3 ^ 12 * 3 ^ q := by
    have hc : ((2 ^ (n + q + 4) * 3 ^ r : ℕ) : ℚ) < ((3 ^ (12 + q) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hc
    rwa [pow_add (3 : ℚ) 12 q] at hc
  rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 3 ^ q),
    div_mul_eq_mul_div, lt_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ (n + q + 4))]
  rw [mul_comm ((2 : ℚ) ^ (n + q + 4)) ((3 : ℚ) ^ r)] at hrat
  exact hrat

/-- The numerical input `(3/2)^5 < 8`, in the multiplied-out form. -/
theorem three_pow5_lt : (3 : ℕ) ^ 5 < 2 ^ 8 := by norm_num

/-- Item (3): from the slope inequality and `o ≤ 9`, the fifth-power
argument (`3^5 = 243 < 256 = 2^8`) gives `5n < 3q + 100`, i.e.
`q > (5n - 100)/3`. -/
theorem slope_q_bound {n q o : ℕ} (ho : o ≤ 9)
    (h : 81 * 2 ^ (n + q + 4) < 78 * 3 ^ (q + o + 3)) :
    5 * n < 3 * q + 100 := by
  have h1 : 2 ^ (n + q + 4) < 3 ^ (q + 12) := by
    have h2 : 2 ^ (n + q + 4) < 3 ^ (q + o + 3) := by omega
    have h3 : 3 ^ (q + o + 3) ≤ 3 ^ (q + 12) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4 : (2 ^ (n + q + 4)) ^ 5 < (3 ^ (q + 12)) ^ 5 :=
    pow_lt_pow_left₀ h1 (Nat.zero_le _) (by norm_num)
  have h5 : (3 ^ (q + 12)) ^ 5 < 2 ^ (8 * (q + 12)) := by
    have e1 : (3 ^ (q + 12)) ^ 5 = (3 ^ 5) ^ (q + 12) := by
      rw [← pow_mul, ← pow_mul, mul_comm (q + 12) 5]
    have e2 : (2 ^ 8) ^ (q + 12) = 2 ^ (8 * (q + 12)) := by rw [← pow_mul]
    rw [e1]
    calc (3 ^ 5) ^ (q + 12) < (2 ^ 8) ^ (q + 12) :=
          pow_lt_pow_left₀ three_pow5_lt (Nat.zero_le _) (by norm_num)
      _ = 2 ^ (8 * (q + 12)) := e2
  rw [← pow_mul, mul_comm (n + q + 4) 5] at h4
  have hexp : 5 * (n + q + 4) < 8 * (q + 12) := by
    by_contra hcon
    have hcon' : 8 * (q + 12) ≤ 5 * (n + q + 4) := Nat.le_of_not_lt hcon
    have hle : 2 ^ (8 * (q + 12)) ≤ 2 ^ (5 * (n + q + 4)) :=
      Nat.pow_le_pow_right (by norm_num) hcon'
    omega
  omega

/-- Tail input: `5 * (37 + j) < 3q + 100` implies `29 + j ≤ q`. -/
theorem q_ge_of_slope {j q : ℕ} (h : 5 * (37 + j) < 3 * q + 100) :
    29 + j ≤ q := by omega

/-- Tail input from the slope inequality at depth `n = 37 + j`. -/
theorem tail_q_ge {j q o : ℕ} (ho : o ≤ 9)
    (h : 81 * 2 ^ (37 + j + q + 4) < 78 * 3 ^ (q + o + 3)) :
    29 + j ≤ q := by
  have hbound := slope_q_bound ho h
  omega

/-- Auxiliary geometric identity: `∑_{j<N} (1/2)^j = 2 * (1 - (1/2)^N)` in ℚ. -/
theorem geom2_aux (N : ℕ) :
    (∑ j ∈ range N, (1 / 2 : ℚ) ^ j) = 2 * (1 - (1 / 2) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, pow_succ (1 / 2 : ℚ) N]
    ring

/-- Item (4), rational tail bound: with `q j ≥ 29 + j` (from
`tail_q_ge`), the finite tail sum from `n = 37` is at most `3/10000000`. -/
theorem tail_bound (N : ℕ) (q : ℕ → ℕ) (hq : ∀ j, 29 + j ≤ q j) :
    (∑ j ∈ range N, (2 : ℚ) ^ (37 + j) * 3 ^ 12 / (486 * 2 ^ (37 + j + q j + 4)))
      ≤ 3 / 10000000 := by
  have ht : ∀ j : ℕ, (2 : ℚ) ^ (37 + j) * 3 ^ 12 / (486 * 2 ^ (37 + j + q j + 4))
      ≤ (3 ^ 12 / (486 * 2 ^ 33)) * (1 / 2) ^ j := by
    intro j
    have e1 : 37 + j + q j + 4 = (37 + j) + (q j + 4) := by ring
    rw [e1, pow_add (2 : ℚ) (37 + j) (q j + 4)]
    have e2 : (2 : ℚ) ^ (37 + j) * 3 ^ 12 / (486 * (2 ^ (37 + j) * 2 ^ (q j + 4)))
        = 3 ^ 12 / (486 * 2 ^ (q j + 4)) := by
      field_simp
    rw [e2]
    have hge : (2 : ℚ) ^ (33 + j) ≤ 2 ^ (q j + 4) := by
      apply pow_le_pow_right₀ (by norm_num)
      have hj := hq j
      omega
    have hstep : (3 : ℚ) ^ 12 / (486 * 2 ^ (q j + 4))
        ≤ 3 ^ 12 / (486 * 2 ^ (33 + j)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_left hge (by norm_num)
    have e3 : (3 : ℚ) ^ 12 / (486 * 2 ^ (33 + j))
        = (3 ^ 12 / (486 * 2 ^ 33)) * (1 / 2) ^ j := by
      rw [pow_add (2 : ℚ) 33 j, one_div_pow]
      field_simp
    exact hstep.trans_eq e3
  calc (∑ j ∈ range N, (2 : ℚ) ^ (37 + j) * 3 ^ 12 / (486 * 2 ^ (37 + j + q j + 4)))
      ≤ ∑ j ∈ range N, (3 ^ 12 / (486 * 2 ^ 33)) * (1 / 2) ^ j :=
        Finset.sum_le_sum (fun j _ => ht j)
    _ = (3 ^ 12 / (486 * 2 ^ 33)) * (∑ j ∈ range N, (1 / 2) ^ j) := by
        rw [Finset.mul_sum]
    _ = (3 ^ 12 / (486 * 2 ^ 33)) * (2 * (1 - (1 / 2) ^ N)) := by rw [geom2_aux]
    _ ≤ (3 ^ 12 / (486 * 2 ^ 33)) * 2 := by
        have h1 : (0 : ℚ) ≤ 3 ^ 12 / (486 * 2 ^ 33) := by positivity
        have h2 : (2 : ℚ) * (1 - (1 / 2) ^ N) ≤ 2 := by
          have h0 : (0 : ℚ) ≤ (1 / 2) ^ N := by positivity
          linarith
        exact mul_le_mul_of_nonneg_left h2 h1
    _ ≤ 3 / 10000000 := by norm_num

/-- Items (1)+(2) combined: the finite density sum of one gate at H = 6 is
at most `3^12 / (486 * 2^(n+q+4))`. -/
theorem per_gate_le {n q o r : ℕ} (hro : r + o = 9) (hrq : r ≤ q)
    (h : 81 * 2 ^ (n + q + 4) < 78 * 3 ^ (q + o + 3)) (N : ℕ) :
    (∑ j ∈ range N, (1 : ℚ) / (243 * 3 ^ (q + 1 - r + j)))
      ≤ 3 ^ 12 / (486 * 2 ^ (n + q + 4)) := by
  have hsum2 : (∑ j ∈ range N, (1 : ℚ) / (243 * 3 ^ (q + 1 - r + j)))
      = ∑ j ∈ range N, (1 : ℚ) / (243 * 3 ^ ((q - r) + 1 + j)) := by
    apply Finset.sum_congr rfl
    intro j _
    have hexp : q + 1 - r + j = (q - r) + 1 + j := by omega
    rw [hexp]
  rw [hsum2]
  refine (geom3_density_le (q - r) N).trans ?_
  have hposA : (0 : ℚ) < 486 * 3 ^ (q - r) := by positivity
  have hposB : (0 : ℚ) < 486 * 2 ^ (n + q + 4) := by positivity
  rw [div_le_iff₀ hposA, div_mul_eq_mul_div, le_div_iff₀ hposB]
  have hnat := slope_density hro h
  have hrat : (2 : ℚ) ^ (n + q + 4) * 3 ^ r < 3 ^ 12 * 3 ^ q := by
    have hc : ((2 ^ (n + q + 4) * 3 ^ r : ℕ) : ℚ) < ((3 ^ (12 + q) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hc
    rwa [pow_add (3 : ℚ) 12 q] at hc
  have e2 : (3 : ℚ) ^ q = 3 ^ r * 3 ^ (q - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e2] at hrat
  have hpos3 : (0 : ℚ) < 3 ^ r := by positivity
  have hrat2 : (2 : ℚ) ^ (n + q + 4) * 3 ^ r < (3 ^ 12 * 3 ^ (q - r)) * 3 ^ r := by
    convert hrat using 1
    ring
  have hlt : (2 : ℚ) ^ (n + q + 4) < 3 ^ 12 * 3 ^ (q - r) := by
    by_contra hc
    have hc' : (3 : ℚ) ^ 12 * 3 ^ (q - r) ≤ 2 ^ (n + q + 4) := le_of_not_gt hc
    have hle := mul_le_mul_of_nonneg_right hc' (le_of_lt hpos3)
    linarith [hrat2, hle]
  nlinarith [hlt]

/-- Item (5): total covered density bound stays below 1. -/
theorem total_lt_one : (1 : ℚ) / 3 + 67 / 10000000 < 1 := by norm_num

/-- Item (5): the complement density stays positive. -/
theorem complement_pos : (0 : ℚ) < 2 / 3 - 67 / 10000000 := by norm_num

/-- Census packaging, with the enumeration bounds as explicit hypotheses
(scaled by `10^8` in n-7927576d42: enumerated part `≤ 631`, tail `≤ 30`). -/
theorem census_total {E T : ℕ} (hE : E ≤ 631) (hT : T ≤ 30) :
    E + T ≤ 670 := by omega

#print axioms geom3_density_le
#print axioms slope_density
#print axioms slope_q_bound
#print axioms tail_bound
#print axioms per_gate_le

end SparseGateDensityBoundMuse
