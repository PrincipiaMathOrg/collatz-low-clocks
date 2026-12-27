import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Real.Sqrt

/-!
RMS L2 finite core for the inverse-branch families of tcejvan19
`n-2c23e0aba1`, regenerated in `n-4b2ef1383f` (jackrichardson).

Families (index `j = 0..7`):
`A = (27,729,27,81,729,81,81,729)`, `a = log₃ A = (3,6,3,4,6,4,4,6)`,
`C = (128,2048,128,2048,4096,1024,1024,4096)`,
`q = (0,-1184,0,-584,-2400,24,24,-784)`,
transitions rows `0,2 : 01111001`, rows `1,4,7 : 01011001`,
rows `3,5,6 : 01011101`.

This file proves the finite hypotheses only: phase residues and their
distinctness in each allowed row, the Perron eigenvector identity for
`λ = (5+√13)/2`, `u = (1,t,1,1,t,1,1,t)`, `t = (1+√13)/6`, and the
`α = 0.9` limit-weight row sums `≤ 879/1000` (exact values
`0.565158 / 0.786700 / 0.588998` by row type, regenerated in
`n-4b2ef1383f`).  The RMS recursion identity at actual path weights,
the adjacency characteristic polynomial / spectral-radius
identification, sup flattening for `m ≤ 6k`, and the payment interface
remain explicit external inputs; neither row-314 callback is
discharged here.  Sharp `α = 0.8743` and resonance `|g|` values are
not asserted (see the discrepancies in `n-4b2ef1383f`).
-/

namespace RmsL2FiniteCore

/-- `C_j` family. -/
def Cval : List Nat := [128, 2048, 128, 2048, 4096, 1024, 1024, 4096]

/-- `q_j` family. -/
def qval : List Int := [0, -1184, 0, -584, -2400, 24, 24, -784]

/-- Inverses of `C_j` modulo `27`. -/
def invC : List Nat := [23, 20, 23, 20, 10, 13, 13, 10]

/-- Phase residues `r_j = -q_j * C_j⁻¹ mod 27`. -/
def rval : List Nat := [0, 1, 0, 16, 24, 12, 12, 10]

theorem invC_correct :
    (List.zip Cval invC).map (fun p => (p.1 * p.2) % 27)
      = [1, 1, 1, 1, 1, 1, 1, 1] := by decide

theorem residues :
    (List.zip qval invC).map (fun p => (-p.1 * (p.2 : Int)) % 27)
      = [0, 1, 0, 16, 24, 12, 12, 10] := by decide

/-- Allowed transitions from state `s` (rows of the adjacency matrix). -/
def allowed : Nat → List Nat
  | 0 => [1, 2, 3, 4, 7]
  | 1 => [1, 3, 4, 7]
  | 2 => [1, 2, 3, 4, 7]
  | 3 => [1, 3, 4, 5, 7]
  | 4 => [1, 3, 4, 7]
  | 5 => [1, 3, 4, 5, 7]
  | 6 => [1, 3, 4, 5, 7]
  | 7 => [1, 3, 4, 7]
  | _ => []

theorem residues_distinct_rows :
    ∀ s < 8, ((allowed s).map (fun j => rval[j]!)).Nodup := by decide

noncomputable section

/-- `√13`. -/
def s13 : Real := Real.sqrt 13

/-- Perron eigenvector parameter `t = (1+√13)/6`. -/
def tpar : Real := (1 + s13) / 6

/-- Perron root candidate `λ = (5+√13)/2`. -/
def lam : Real := (5 + s13) / 2

theorem s13_sq : s13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)

theorem s13_bounds : (18 / 5 : Real) < s13 ∧ s13 < 361 / 100 := by
  constructor
  · rw [s13, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [s13, Real.sqrt_lt' (by norm_num)]; norm_num

theorem lam_inv : lam⁻¹ = (5 - s13) / 6 := by
  apply inv_eq_of_mul_eq_one_left
  rw [lam]; ring_nf; rw [s13_sq]; norm_num

theorem tpar_inv : tpar⁻¹ = (s13 - 1) / 2 := by
  apply inv_eq_of_mul_eq_one_left
  rw [tpar]; ring_nf; rw [s13_sq]; norm_num

/-- `λ` is a root of the quadratic factor `x² - 5x + 3`. -/
theorem lam_root : lam ^ 2 - 5 * lam + 3 = 0 := by
  rw [lam]; ring_nf; rw [s13_sq]; norm_num

theorem lam_bounds : (4 : Real) < lam ∧ lam < 431 / 100 := by
  have h := s13_bounds
  constructor <;> rw [lam] <;> linarith [h.1, h.2]

/-- The other root `(5-√13)/2` is below `1`, so `λ` is the larger root
of the quadratic factor; identifying `λ` with the adjacency spectral
radius additionally needs the characteristic polynomial
`x⁵(x-1)(x²-5x+3)`, which is an external input here. -/
theorem other_root_lt_one : (5 - s13) / 2 < 1 := by
  have h := s13_bounds
  linarith [h.1]

/-- Right Perron vector `u = (1,t,1,1,t,1,1,t)`. -/
def uvec : Nat → Real
  | 1 => tpar
  | 4 => tpar
  | 7 => tpar
  | _ => 1

/-- `a_j = log₃ A_j`. -/
def aval : Nat → Nat
  | 0 => 3
  | 1 => 6
  | 2 => 3
  | 3 => 4
  | 4 => 6
  | 5 => 4
  | 6 => 4
  | 7 => 6
  | _ => 0

/-- Eigenvector identity: every allowed-row sum of `u` equals `λ * u_s`. -/
theorem eigenvector : ∀ s < 8,
    ((allowed s).map uvec).sum = lam * uvec s := by
  intro s hs
  interval_cases s <;>
    simp only [allowed, uvec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] <;>
    rw [tpar, lam] <;> ring_nf <;> rw [s13_sq] <;> ring

/-- Limit weights `w∞(s,j) = u_j / (λ * u_s)`. -/
def wInf (s j : Nat) : Real := uvec j / (lam * uvec s)

/-- `α = 0.9` row sum `∑_j w∞(s,j)² * (10/9)^(2 a_j)`. -/
def rowSum (s : Nat) : Real :=
  ((allowed s).map (fun j => (wInf s j) ^ 2 * (10 / 9 : Real) ^ (2 * aval j))).sum

/-- Every row sum is at most `879/1000` (exact values by row type:
rows `0,2`: `0.565158`; rows `1,4,7`: `0.786700`;
rows `3,5,6`: `0.588998`). -/
theorem rowSum_le : ∀ s < 8, rowSum s ≤ 879 / 1000 := by
  intro s hs
  have h3 : s13 ^ 3 = 13 * s13 := by
    have e : s13 ^ 3 = s13 ^ 2 * s13 := by ring
    rw [e, s13_sq]
  have h4 : s13 ^ 4 = 169 := by
    have e : s13 ^ 4 = (s13 ^ 2) ^ 2 := by ring
    rw [e, s13_sq]; norm_num
  have hb := s13_bounds
  interval_cases s <;>
    simp only [rowSum, allowed, uvec, aval, wInf, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, mul_one, div_eq_mul_inv,
      mul_inv_rev, lam_inv, tpar_inv, one_mul] <;>
    rw [tpar] <;> ring_nf <;> rw [s13_sq, h3, h4] <;> nlinarith [hb.1, hb.2]

/-- Abstract contraction induction: a nonnegative sequence contracting
by `879/1000` each step decays geometrically.  Instantiating this at
the actual RMS recursion (with finite-`k` path weights in place of the
limit weights above) is the remaining Lean-side link. -/
theorem contraction_iter (V : Nat → Real)
    (hV : ∀ k, V (k + 1) ≤ (879 / 1000) * V k) :
    ∀ k, V k ≤ (879 / 1000) ^ k * V 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc V (k + 1) ≤ (879 / 1000) * V k := hV k
      _ ≤ (879 / 1000) * ((879 / 1000) ^ k * V 0) := by
          apply mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (879 / 1000) ^ (k + 1) * V 0 := by ring

end

end RmsL2FiniteCore

#print axioms RmsL2FiniteCore.residues
#print axioms RmsL2FiniteCore.residues_distinct_rows
#print axioms RmsL2FiniteCore.eigenvector
#print axioms RmsL2FiniteCore.rowSum_le
#print axioms RmsL2FiniteCore.contraction_iter
