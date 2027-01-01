import Mathlib

/-!
# Transfer operator, shell energy, and HDensStar conditional bound

Source part lean-e71911633bef; definitions from notes n-32eb80e0d9
(corrected estimate (a*)) and n-4d770f6044 (spectral transfer
operator for think-96ad134764c2), divergence-basins route.

From n-4d770f6044 section 1:
`F_k(lambda,c) = sum_{a in (Z/3^k)^x} e(-ac/3^k)
  muhat(a/3^k) conj(muhat(lambda a/3^k))`, where `mu` is the
geometric mixture, satisfies `F_k = T F_{k-1}` for the transfer
transition `(lambda,c) -> (lambda 2^{h-h'},
(lambda 2^{h-h'} + c 2^h - 1)/3)` with weights
`W in {5/3, 4/3, 2/3, 1/3}` by `(lambda,c) mod 3`, average
exactly `1` (criticality).  The shell energies satisfy
`E_k = E_{k-1} + sum_{d != 0 even} 2^{-|d|} F_{k-1}(state_d)`.
Component decomposition
`mu = sum_{h<=d} 2^{-h} phi_{h*} mu + 2^{-d} S_{d*} mu` gives
`p_k(2^{-d},0) >= 2^{-d} p_k(1,0)` exactly (no global gap).

This file formalizes the provable algebraic core, with the
word-level and decomposition inputs as explicit hypotheses
(none is asserted):

* `transferStep`: the weighted transfer step with the four
  weights above; `transferStep_const` is the average-1
  criticality on constants, and `weights_average` is
  `(5/3 + 4/3 + 2/3 + 1/3)/4 = 1`.
* `shellStep` and `shellStep_le`: the energy increment
  definition `E_k = E_{k-1} + cross_k` and the resulting
  bound `E_k <= (5/3) E_{k-1}` when `cross_k <= (2/3) E_{k-1}`
  (the mixture bound recorded in n-32eb80e0d9 section 3).
* `singular_lower`: from the component-decomposition equality
  (hypothesis `hdecomp`) and nonnegativity of the discarded
  components, `p_k(2^{-d},0) >= 2^{-d} p_k(1,0)`.
* `gammaWitness`: `h(r) = (r log 3 - (2r-1) log 2)/((3-r) log 3/2)`
  of n-4d770f6044 section 3, with exact rational bounds
  `h(1)` between `0.36` and `0.37` and `h(2)` between `1/5`
  and `1/4` (values `h(1+) = 0.369`, `h(2) = 0.214` there).
* `hdensStar_min_bound`: the conditional bound of
  n-4d770f6044 section 4.  Under HDensStar (`hHDensStar`:
  `N(s,D,z) <= K j^A [1 + (2^s/3^D)(1+z)^gamma]` on occurring
  slices, kept as a hypothesis; (a*) is OPEN, neither proved
  nor refuted), the slice conversion (`hconv`), the
  distinct-words slice bound (`hslice`), the slice partition
  of `U` (`hU`), and at most `j*j` slices (`hcard`),
  `min(U,V) <= K j^{A+2} + (K*C) j^{A+3} N / Z^{1-gamma}`.
  Here `N` is `2^j` as a real, `Z` is `Z_j(m)`, and `zr` is
  the target residue.

No Collatz conclusion is claimed: (a*) and the bounded-orbit
descent remain the unproved links (n-32eb80e0d9 section 5).
-/

namespace CollatzConjecture.TransferHDensStar

/-- The four transfer weights of n-4d770f6044 section 1,
in the order `{5/3, 4/3, 2/3, 1/3}`. -/
noncomputable def transferWeights : Fin 4 → ℝ := ![5 / 3, 4 / 3, 2 / 3, 1 / 3]

/-- Average of the four transfer weights is exactly `1`
(criticality, n-4d770f6044 section 1). -/
theorem weights_average :
    (5 / 3 + 4 / 3 + 2 / 3 + 1 / 3 : ℝ) / 4 = 1 := by
  norm_num

/-- One transfer step applied to a state-indexed real
function `F`: the weighted average of the four successor
values given by `next`, with weights `{5/3, 4/3, 2/3, 1/3}`.
The transition itself,
`(lambda,c) -> (lambda 2^{h-h'}, (lambda 2^{h-h'} + c 2^h-1)/3)`,
is supplied by `next`; which weight belongs to which successor
is the `(lambda,c) mod 3` rule of the note. -/
noncomputable def transferStep {ι : Type*} (next : ι → Fin 4 → ι) (F : ι → ℝ) :
    ι → ℝ :=
  fun i => (5 / 3 * F (next i 0) + 4 / 3 * F (next i 1)
    + 2 / 3 * F (next i 2) + 1 / 3 * F (next i 3)) / 4

/-- The transfer step applied to a constant function is the
same constant: average-1 criticality. -/
theorem transferStep_const {ι : Type*} (next : ι → Fin 4 → ι)
    (c : ℝ) (i : ι) : transferStep next (fun _ => c) i = c := by
  simp only [transferStep]
  ring

/-- One shell-energy increment step:
`E_k = E_{k-1} + cross_k`, where `cross_k` is
`sum_{d != 0 even} 2^{-|d|} F_{k-1}(state_d)` of
n-4d770f6044 section 1. -/
def shellStep (Eprev cross : ℝ) : ℝ := Eprev + cross

/-- The energy increment formula, by definition. -/
theorem shellStep_eq (Eprev cross : ℝ) :
    shellStep Eprev cross = Eprev + cross := rfl

/-- If the increment is at most `(2/3) E_{k-1}`, then
`E_k <= (5/3) E_{k-1}` (the mixture bound of
n-32eb80e0d9 section 3). -/
theorem shellStep_le {Eprev cross : ℝ} (_hE : 0 ≤ Eprev)
    (hcross : cross ≤ 2 / 3 * Eprev) :
    shellStep Eprev cross ≤ 5 / 3 * Eprev := by
  rw [shellStep_eq]
  linarith

/-- `2^{-d}` as a nonnegative real power: `(1/2)^d`. -/
theorem two_pow_neg_eq (d : ℕ) : (2 : ℝ) ^ (-(d : ℤ)) = (1 / 2) ^ d := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]

/-- Singular lower bound (no global gap): from the
component-decomposition equality
`p_k(2^{-d},0) = tail + 2^{-d} p_k(1,0)` with nonnegative
discarded components `tail`, conclude
`2^{-d} p_k(1,0) <= p_k(2^{-d},0)`. -/
theorem singular_lower {d : ℕ} {pSing pOne tail : ℝ}
    (hdecomp : pSing = tail + (1 / 2) ^ d * pOne)
    (htail : 0 ≤ tail) :
    (1 / 2) ^ d * pOne ≤ pSing := by
  rw [hdecomp]
  linarith

/-- The gamma witness function of n-4d770f6044 section 3:
`h(r) = (r log 3 - (2r-1) log 2) / ((3-r) log 3 / 2)`. -/
noncomputable def gammaWitness (r : ℝ) : ℝ :=
  (r * Real.log 3 - (2 * r - 1) * Real.log 2)
    / ((3 - r) * Real.log 3 / 2)

theorem gammaWitness_two_eq :
    gammaWitness 2 = 4 - 6 * (Real.log 2 / Real.log 3) := by
  have h3 : Real.log 3 ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  simp only [gammaWitness]
  field_simp
  ring

theorem gammaWitness_one_eq :
    gammaWitness 1 = 1 - Real.log 2 / Real.log 3 := by
  have h3 : Real.log 3 ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  simp only [gammaWitness]
  field_simp
  ring

/-- `h(2) = 0.214...` in n-4d770f6044 lies between `1/5` and
`1/4`: equivalently `5/8 <= log 2 / log 3 <= 19/30`, i.e.
`3^5 <= 2^8` (243 <= 256) and `2^30 <= 3^19`. -/
theorem gammaWitness_two_bounds :
    (1 / 5 : ℝ) ≤ gammaWitness 2 ∧ gammaWitness 2 ≤ 1 / 4 := by
  have h3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hxge : (5 / 8 : ℝ) ≤ Real.log 2 / Real.log 3 := by
    rw [le_div_iff₀ h3pos]
    have hpow : Real.log ((3 : ℝ) ^ 5) ≤ Real.log ((2 : ℝ) ^ 8) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  have hxle : Real.log 2 / Real.log 3 ≤ (19 / 30 : ℝ) := by
    rw [div_le_iff₀ h3pos]
    have hpow : Real.log ((2 : ℝ) ^ 30) ≤ Real.log ((3 : ℝ) ^ 19) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  rw [gammaWitness_two_eq]
  constructor <;> linarith

/-- `h(1) = 0.369...` in n-4d770f6044 lies between `0.36`
and `0.37`: equivalently `63/100 < log 2 / log 3 < 16/25`,
i.e. `3^63 < 2^100` and `2^25 < 3^16`. -/
theorem gammaWitness_one_bounds :
    (36 / 100 : ℝ) < gammaWitness 1 ∧ gammaWitness 1 < 37 / 100 := by
  have h3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hxlt : Real.log 2 / Real.log 3 < (16 / 25 : ℝ) := by
    rw [div_lt_iff₀ h3pos]
    have hpow : Real.log ((2 : ℝ) ^ 25) < Real.log ((3 : ℝ) ^ 16) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  have hxgt : (63 / 100 : ℝ) < Real.log 2 / Real.log 3 := by
    rw [lt_div_iff₀ h3pos]
    have hpow : Real.log ((3 : ℝ) ^ 63) < Real.log ((2 : ℝ) ^ 100) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  rw [gammaWitness_one_eq]
  constructor <;> linarith

/-- Conditional bound of n-4d770f6044 section 4: under
HDensStar (`hHDensStar`, kept as a hypothesis: (a*) is open),
the slice conversion (`hconv`), the distinct-words slice
bound (`hslice`), the slice partition of `U` (`hU`), and at
most `j*j` slices (`hcard`), the smaller paired-branch count
satisfies
`min(U,V) <= K j^{A+2} + (K*C) j^{A+3} N / Z^{1-gamma}`.
Here `Z` is `Z_j(m)` as a real, `N` is `2^j` as a real,
`zr` is the target residue, and `Nword` is the word count
`N(s,D,z)`. -/
theorem hdensStar_min_bound {Nword : ℕ → ℕ → ℕ → ℕ} {j A : ℕ}
    {K C N Z gamma : ℝ} {ι : Type*} {slices : Finset ι} {slice : ι → ℝ}
    {sv dv : ι → ℕ} {zr : ℕ} {U V : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hN : 0 ≤ N) (hZ : 0 < Z)
    (hU : U ≤ ∑ i ∈ slices, slice i)
    (hslice : ∀ i ∈ slices, slice i ≤ (Nword (sv i) (dv i) zr : ℝ))
    (hHDensStar : ∀ i ∈ slices,
      (Nword (sv i) (dv i) zr : ℝ)
        ≤ K * (j : ℝ) ^ A
          * (1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
            * (1 + Z) ^ gamma))
    (hconv : ∀ i ∈ slices,
      ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * (1 + Z) ^ gamma
        ≤ C * (j : ℝ) * (N / Z ^ (1 - gamma)))
    (hcard : slices.card ≤ j * j) :
    min U V ≤ K * (j : ℝ) ^ (A + 2)
      + (K * C) * (j : ℝ) ^ (A + 3) * N / Z ^ (1 - gamma) := by
  have hjA : (0 : ℝ) ≤ (j : ℝ) ^ A := pow_nonneg (Nat.cast_nonneg j) _
  have hKjA : (0 : ℝ) ≤ K * (j : ℝ) ^ A := mul_nonneg hK hjA
  have hP : (0 : ℝ) ≤ N / Z ^ (1 - gamma) :=
    div_nonneg hN (Real.rpow_nonneg hZ.le _)
  have hper : ∀ i ∈ slices,
      slice i ≤ K * (j : ℝ) ^ A
        + K * C * (j : ℝ) ^ (A + 1) * (N / Z ^ (1 - gamma)) := by
    intro i hi
    have hX : ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * (1 + Z) ^ gamma
        ≤ C * (j : ℝ) * (N / Z ^ (1 - gamma)) := hconv i hi
    have hstep : K * (j : ℝ) ^ A
          * (1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * (1 + Z) ^ gamma)
        ≤ K * (j : ℝ) ^ A
          * (1 + C * (j : ℝ) * (N / Z ^ (1 - gamma))) :=
      mul_le_mul_of_nonneg_left (by linarith) hKjA
    have heq : K * (j : ℝ) ^ A
          * (1 + C * (j : ℝ) * (N / Z ^ (1 - gamma)))
        = K * (j : ℝ) ^ A
          + K * C * (j : ℝ) ^ (A + 1) * (N / Z ^ (1 - gamma)) := by
      rw [pow_succ]
      ring
    calc slice i ≤ (Nword (sv i) (dv i) zr : ℝ) := hslice i hi
      _ ≤ K * (j : ℝ) ^ A
          * (1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * (1 + Z) ^ gamma) :=
        hHDensStar i hi
      _ ≤ K * (j : ℝ) ^ A
          * (1 + C * (j : ℝ) * (N / Z ^ (1 - gamma))) := hstep
      _ = K * (j : ℝ) ^ A
          + K * C * (j : ℝ) ^ (A + 1) * (N / Z ^ (1 - gamma)) := heq
  have hB : (0 : ℝ) ≤ K * (j : ℝ) ^ A
      + K * C * (j : ℝ) ^ (A + 1) * (N / Z ^ (1 - gamma)) :=
    add_nonneg hKjA
      (mul_nonneg (mul_nonneg (mul_nonneg hK hC)
        (pow_nonneg (Nat.cast_nonneg j) _)) hP)
  have hcardR : (slices.card : ℝ) ≤ (j : ℝ) ^ 2 := by
    have h1 : (slices.card : ℝ) ≤ ((j * j : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have h2 : ((j * j : ℕ) : ℝ) = (j : ℝ) ^ 2 := by
      push_cast
      ring
    rwa [h2] at h1
  have hsum : (∑ i ∈ slices, slice i)
      ≤ (slices.card : ℝ)
        * (K * (j : ℝ) ^ A
          + K * C * (j : ℝ) ^ (A + 1) * (N / Z ^ (1 - gamma))) := by
    calc (∑ i ∈ slices, slice i)
        ≤ ∑ _i ∈ slices,
          (K * (j : ℝ) ^ A
            + K * C * (j : ℝ) ^ (A + 1) * (N / Z ^ (1 - gamma))) :=
          Finset.sum_le_sum (fun i hi => hper i hi)
      _ = (slices.card : ℝ)
          * (K * (j : ℝ) ^ A
            + K * C * (j : ℝ) ^ (A + 1) * (N / Z ^ (1 - gamma))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc min U V ≤ U := min_le_left _ _
    _ ≤ ∑ i ∈ slices, slice i := hU
    _ ≤ (slices.card : ℝ)
        * (K * (j : ℝ) ^ A
          + K * C * (j : ℝ) ^ (A + 1) * (N / Z ^ (1 - gamma))) := hsum
    _ ≤ (j : ℝ) ^ 2
        * (K * (j : ℝ) ^ A
          + K * C * (j : ℝ) ^ (A + 1) * (N / Z ^ (1 - gamma))) :=
      mul_le_mul_of_nonneg_right hcardR hB
    _ = K * (j : ℝ) ^ (A + 2)
        + (K * C) * (j : ℝ) ^ (A + 3) * N / Z ^ (1 - gamma) := by
      rw [pow_add (j : ℝ) A 2, pow_add (j : ℝ) A 3,
        pow_succ (j : ℝ) A]
      ring

end CollatzConjecture.TransferHDensStar
