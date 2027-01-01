import Mathlib

/-!
# WR normalisation, Holder shell consequence, peak crossing

Source part lean-e749aa4de26a; notes n-059213a8f1 (exact k8
certificate; peak-crossing route) and n-d7bf0f57d6 (WR
normalisation; Holder consequence), cross-linking
n-261bccccb6 and think-049f403f32a0.

What is proved here (all conditional on explicit hypotheses;
nothing below asserts the open inputs):

* `wr_excess_iff`: the WR bound in excess form
  `E <= C t^A z^{gamma0} S_q(z,D0)` is equivalent, for `z>0`,
  to the normalised form `E / z^{gamma0} <= C t^A S_q`.  This is
  the `alpha^q`-weighted excess normalisation of n-d7bf0f57d6
  (`q = 1 - gamma0`).
* `R_imp_WR`, `PE_imp_WR`: the pointwise bound R (resp. PE)
  at the same exponent implies WR whenever its right-hand
  side is dominated by the WR right-hand side.  The notes
  record that the converses are unavailable; no converse is
  claimed here.
* `shell_of_wr_cert`: WR plus the tilted bound
  `S_q <= 100 r^{D0}` plus the scale hypothesis
  `hscale` give the shell bound with exponent
  `gamma0 + log_3 r`.  This is the Holder interpolation
  consequence of n-d7bf0f57d6 (shell `gamma0.726` at
  `gamma0*`; the numeric value `0.726` itself is from the
  notes and is not recomputed here).
* `gamma_lt_one_of`, `gamma_half_cert_lt_one`: the shell
  exponent is `< 1` under `log r < (1-gamma0) log 3`; at
  `gamma0 = 1/2` with cert tilt `r = 1.43736` this holds
  because `r^2 < 3` (the conditional `gamma0.8305` of
  n-059213a8f1, here only `< 1` is formalized).
* `shell_le_of_gamma_le_one`: a shell bound at exponent
  `gamma <= 1` implies the linear bound (the `E_k = O(1)`
  consequence in linearised form).
* `crossing_not_R`: a single peak crossing
  `(3/2)^t <= PW_t(z)` together with the explicit
  growth-domination gap at that point refutes the pointwise
  R bound there.  The gap (coming from
  `3^{gamma0} < 3/2`, i.e. `gamma0 < log_3(3/2) = 0.36907`,
  with `z` at scale and `S_q` bounded) and the infinitude of
  crossings are OPEN hypotheses, kept explicit; neither is
  proved here.
* `min_bound_of_shell_gamma`: the conditional min bound at
  shell exponent `gamma`, with slice conversion, distinct
  words, partition and slice bounds as explicit hypotheses.

OPEN (not proved anywhere in this file): WR itself in either
form; the tilted bound `hS`; the scale hypothesis `hscale`;
the crossing gap `hgap`; infinitude of peak crossings
(descent/CRT input); the slice hypotheses.  Polynomial
all-residue bounds are false in general and are not asserted.
-/

namespace CollatzConjecture.WRNormalisationConditional

/-- WR normalisation equivalence: for `0 < z`, the excess form
`E <= C t^A z^{gamma0} S` holds iff the normalised form
`E / z^{gamma0} <= C t^A S` holds. -/
theorem wr_excess_iff {E C S z gamma0 : ℝ} {t : ℕ} {A : ℕ}
    (hz : (0 : ℝ) < z) :
    E ≤ C * (t : ℝ) ^ A * z ^ gamma0 * S
      ↔ E / z ^ gamma0 ≤ C * (t : ℝ) ^ A * S := by
  have hpos : (0 : ℝ) < z ^ gamma0 := Real.rpow_pos_of_pos hz gamma0
  have heq : (C * (t : ℝ) ^ A * S) * z ^ gamma0
      = C * (t : ℝ) ^ A * z ^ gamma0 * S := by ring
  constructor
  · intro h
    rw [div_le_iff₀ hpos, heq]
    exact h
  · intro h
    have h1 := (div_le_iff₀ hpos).mp h
    rwa [heq] at h1

/-- R implies WR, conditionally: if the pointwise R bound
holds with tilted sum `S'` dominated by the WR tilted sum
`S`, then the WR bound holds.  (n-d7bf0f57d6: R => WR;
converse unavailable, not claimed.) -/
theorem R_imp_WR {PW S' S : ℕ → ℕ → ℝ} {gamma0 C : ℝ} {A : ℕ}
    (hgamma0 : 0 ≤ gamma0) (hC : 0 ≤ C)
    (hR : ∀ t z D0, PW t z ≤ C * (t : ℝ) ^ A * (z : ℝ) ^ gamma0 * S' D0 z)
    (hSle : ∀ D0 z, S' D0 z ≤ S D0 z) :
    ∀ t z D0, PW t z ≤ C * (t : ℝ) ^ A * (z : ℝ) ^ gamma0 * S D0 z := by
  intro t z D0
  have hfac : (0 : ℝ) ≤ C * (t : ℝ) ^ A * (z : ℝ) ^ gamma0 :=
    mul_nonneg (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg t) A))
      (Real.rpow_nonneg (Nat.cast_nonneg z) gamma0)
  exact (hR t z D0).trans (mul_le_mul_of_nonneg_left (hSle D0 z) hfac)

/-- PE implies WR, conditionally: if the PE bound holds with
right-hand side dominated by the WR right-hand side, then WR
holds.  (n-d7bf0f57d6: PE => WR; WR strictly weaker than PE;
converse unavailable, not claimed.) -/
theorem PE_imp_WR {PW PE S : ℕ → ℕ → ℝ} {gamma0 C : ℝ} {A : ℕ}
    (hgamma0 : 0 ≤ gamma0) (hC : 0 ≤ C)
    (hPE : ∀ t z D0, PW t z ≤ C * (t : ℝ) ^ A * (z : ℝ) ^ gamma0 * PE D0 z)
    (hSle : ∀ D0 z, PE D0 z ≤ S D0 z) :
    ∀ t z D0, PW t z ≤ C * (t : ℝ) ^ A * (z : ℝ) ^ gamma0 * S D0 z := by
  intro t z D0
  have hfac : (0 : ℝ) ≤ C * (t : ℝ) ^ A * (z : ℝ) ^ gamma0 :=
    mul_nonneg (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg t) A))
      (Real.rpow_nonneg (Nat.cast_nonneg z) gamma0)
  exact (hPE t z D0).trans (mul_le_mul_of_nonneg_left (hSle D0 z) hfac)

/-- WR + cert tilted bound implies the shell bound at
exponent `gamma0 + log r / log 3`.  `PW t z` is the
`alpha`-weighted predecessor sum of n-d7bf0f57d6; `hWR` is
the WR_gamma0 hypothesis (OPEN, kept explicit); `S` is the
tilted sum `S_q`, bounded by `hS` (the cert/L2 input, kept
explicit); `hscale` is the depth-scale comparison
`r^{D0} <= (1+z)^{log_3 r}` (kept explicit). -/
theorem shell_of_wr_cert {PW S : ℕ → ℕ → ℝ} {gamma0 r C : ℝ} {A : ℕ}
    (hgamma0 : 0 ≤ gamma0) (hC : 0 ≤ C)
    (hWR : ∀ t z D0, PW t z ≤ C * (t : ℝ) ^ A * (z : ℝ) ^ gamma0 * S D0 z)
    (hS : ∀ D0 z, S D0 z ≤ 100 * r ^ D0)
    (hscale : ∀ (D0 : ℕ) z, r ^ D0 ≤ (1 + (z : ℝ)) ^ (Real.log r / Real.log 3)) :
    ∀ t z (D0 : ℕ), PW t z
      ≤ (100 * C) * (t : ℝ) ^ A
        * (1 + (z : ℝ)) ^ (gamma0 + Real.log r / Real.log 3) := by
  intro t z D0
  have hz0 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
  have h1z : (0 : ℝ) < 1 + (z : ℝ) := by linarith
  have htz : (0 : ℝ) ≤ C * (t : ℝ) ^ A :=
    mul_nonneg hC (pow_nonneg (Nat.cast_nonneg t) A)
  have hfac : (0 : ℝ) ≤ C * (t : ℝ) ^ A * (z : ℝ) ^ gamma0 :=
    mul_nonneg htz (Real.rpow_nonneg hz0 gamma0)
  have hsum : (1 + (z : ℝ)) ^ gamma0
        * (1 + (z : ℝ)) ^ (Real.log r / Real.log 3)
      = (1 + (z : ℝ)) ^ (gamma0 + Real.log r / Real.log 3) :=
    (Real.rpow_add h1z gamma0 (Real.log r / Real.log 3)).symm
  calc PW t z ≤ C * (t : ℝ) ^ A * (z : ℝ) ^ gamma0 * S D0 z := hWR t z D0
    _ ≤ C * (t : ℝ) ^ A * (z : ℝ) ^ gamma0 * (100 * r ^ D0) :=
      mul_le_mul_of_nonneg_left (hS D0 z) hfac
    _ ≤ C * (t : ℝ) ^ A * (z : ℝ) ^ gamma0
        * (100 * (1 + (z : ℝ)) ^ (Real.log r / Real.log 3)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hscale D0 z) (by norm_num)) hfac
    _ ≤ C * (t : ℝ) ^ A * (1 + (z : ℝ)) ^ gamma0
        * (100 * (1 + (z : ℝ)) ^ (Real.log r / Real.log 3)) := by
      apply mul_le_mul_of_nonneg_right _ _
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hz0 (by linarith) hgamma0) htz
      · exact mul_nonneg (by norm_num)
          (Real.rpow_nonneg h1z.le _)
    _ = (100 * C) * (t : ℝ) ^ A
        * (1 + (z : ℝ)) ^ (gamma0 + Real.log r / Real.log 3) := by
      rw [← hsum]
      ring

/-- The shell exponent from WR + cert is `< 1` exactly when
`log r < (1 - gamma0) log 3`. -/
theorem gamma_lt_one_of {gamma0 r : ℝ}
    (h : Real.log r < (1 - gamma0) * Real.log 3) :
    gamma0 + Real.log r / Real.log 3 < 1 := by
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h2 : Real.log r / Real.log 3 < 1 - gamma0 := (div_lt_iff₀ h3).mpr (by linarith)
  linarith

/-- At `gamma0 = 1/2` with the cert tilt factor
`r = 1.43736` of n-d7bf0f57d6, the shell exponent is `< 1`
(because `r^2 < 3`): this is the conditional `gamma`
of n-059213a8f1 (`0.8305` at `gamma0 = 1/2`), here only the
`< 1` conclusion is formalized. -/
theorem gamma_half_cert_lt_one :
    (1 / 2 : ℝ) + Real.log (143736 / 100000) / Real.log 3 < 1 := by
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h2 : (2 : ℝ) * Real.log (143736 / 100000 : ℝ) < Real.log 3 := by
    have hpow : Real.log ((143736 / 100000 : ℝ) ^ 2) < Real.log 3 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hpow
    push_cast at hpow
    exact hpow
  have h3' : Real.log (143736 / 100000 : ℝ) / Real.log 3 < 1 / 2 := by
    rw [div_lt_iff₀ h3]
    linarith
  linarith

/-- A shell bound at exponent `gamma <= 1` implies the
linear bound in `1 + z` (the `E_k = O(1)` consequence in
linearised form). -/
theorem shell_le_of_gamma_le_one {PW : ℕ → ℕ → ℝ} {C gamma : ℝ} {A : ℕ}
    (hC : 0 ≤ C) (hgamma : gamma ≤ 1)
    (hShell : ∀ t z, PW t z ≤ C * (t : ℝ) ^ A * (1 + (z : ℝ)) ^ gamma) :
    ∀ t z, PW t z ≤ C * (t : ℝ) ^ A * (1 + (z : ℝ)) := by
  intro t z
  have hfac : (0 : ℝ) ≤ C * (t : ℝ) ^ A :=
    mul_nonneg hC (pow_nonneg (Nat.cast_nonneg t) A)
  have hle : (1 + (z : ℝ)) ^ gamma ≤ 1 + (z : ℝ) := by
    have h1 : (1 : ℝ) ≤ 1 + (z : ℝ) := by
      have hz0 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
      linarith
    calc (1 + (z : ℝ)) ^ gamma ≤ (1 + (z : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 hgamma
      _ = 1 + (z : ℝ) := Real.rpow_one _
  exact (hShell t z).trans (mul_le_mul_of_nonneg_left hle hfac)

/-- Peak crossing refutes pointwise R at that point,
conditionally on the explicit growth gap `hgap`:
`C' t^A z^{gamma0} < (3/2)^t`.  The gap is the analytic
input from `3^{gamma0} < 3/2` (`gamma0 < 0.36907`,
n-059213a8f1); it is kept as a hypothesis and is NOT
proved here. -/
theorem crossing_not_R {PW : ℕ → ℕ → ℝ} {C' gamma0 : ℝ} {A : ℕ}
    {t z D0 : ℕ}
    (hlower : (3 / 2 : ℝ) ^ t ≤ PW t z)
    (hgap : C' * (t : ℝ) ^ A * (z : ℝ) ^ gamma0 < (3 / 2 : ℝ) ^ t)
    (hR : ∀ t z (D0 : ℕ), PW t z ≤ C' * (t : ℝ) ^ A * (z : ℝ) ^ gamma0) :
    False :=
  absurd (hlower.trans (hR t z D0)) (not_le.mpr hgap)
/-- Conditional min bound at shell exponent `gamma`:
under the mixture bound (`hNW`), the shell bound at
exponent `gamma` (`hShell`, hypothesis), the slice
conversion (`hconv`), the distinct-words slice bound
(`hslice`), the slice partition of `U` (`hU`), bounds
`s,D <= 10j` on slices (`hsb`), and at most `j*j` slices
(`hcard`),
`min(U,V) <= (C*10^A) j^{A+2}
  + ((C*10^A)*Cconv) j^{A+3} N / Z^{1-gamma}`.
Here `Z` is `Z_j(m)` as a real, `N` is `2^j` as a real,
`zr` is the target residue, `W` is the shell weight and
`Nword` is the word count `N(s,D,z)`. -/
theorem min_bound_of_shell_gamma {Nword : ℕ → ℕ → ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    {j A : ℕ} {C Cconv N Z gamma : ℝ} {ι : Type*}
    {slices : Finset ι} {slice : ι → ℝ} {sv dv : ι → ℕ} {zr : ℕ}
    {U V : ℝ}
    (hC : 0 ≤ C) (hCconv : 0 ≤ Cconv) (hN : 0 ≤ N) (hZ : 0 < Z)
    (hU : U ≤ ∑ i ∈ slices, slice i)
    (hslice : ∀ i ∈ slices, slice i ≤ (Nword (sv i) (dv i) zr : ℝ))
    (hsb : ∀ i ∈ slices, sv i ≤ 10 * j ∧ dv i ≤ 10 * j)
    (hNW : ∀ i ∈ slices,
      (Nword (sv i) (dv i) zr : ℝ)
        ≤ ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * W (dv i) zr)
    (hShell : ∀ D : ℕ,
      W D zr ≤ C * (D : ℝ) ^ A * (1 + Z) ^ gamma)
    (hconv : ∀ i ∈ slices,
      ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * (1 + Z) ^ gamma
        ≤ Cconv * (j : ℝ) * (N / Z ^ (1 - gamma)))
    (hcard : slices.card ≤ j * j) :
    min U V ≤ (C * (10 : ℝ) ^ A) * (j : ℝ) ^ (A + 2)
      + ((C * (10 : ℝ) ^ A) * Cconv) * (j : ℝ) ^ (A + 3) * N
        / Z ^ (1 - gamma) := by
  have h1Z : (0 : ℝ) ≤ (1 + Z) ^ gamma :=
    Real.rpow_nonneg (by linarith) _
  have hZg : (0 : ℝ) ≤ Z ^ (1 - gamma) :=
    Real.rpow_nonneg hZ.le _
  have hP : (0 : ℝ) ≤ N / Z ^ (1 - gamma) := div_nonneg hN hZg
  have hK0 : (0 : ℝ) ≤ C * (10 : ℝ) ^ A :=
    mul_nonneg hC (pow_nonneg (by norm_num) _)
  have hper : ∀ i ∈ slices,
      slice i ≤ (C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
        + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
          * (N / Z ^ (1 - gamma)) := by
    intro i hi
    have hb := hsb i hi
    have hfac : (0 : ℝ) ≤ (2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i) := by
      positivity
    have hX : (0 : ℝ)
        ≤ ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * (1 + Z) ^ gamma :=
      mul_nonneg hfac h1Z
    have hcast : (dv i : ℝ) ≤ 10 * (j : ℝ) := by
      have h1 : ((dv i : ℕ) : ℝ) ≤ ((10 * j : ℕ) : ℝ) := by
        exact_mod_cast hb.2
      push_cast at h1
      linarith
    have hpowA : (dv i : ℝ) ^ A ≤ (10 * (j : ℝ)) ^ A :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcast A
    have hDAmono : C * (dv i : ℝ) ^ A ≤ C * (10 * (j : ℝ)) ^ A :=
      mul_le_mul_of_nonneg_left hpowA hC
    have hCDA : (0 : ℝ) ≤ C * (dv i : ℝ) ^ A :=
      mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _)
    have hC10 : (0 : ℝ) ≤ C * (10 * (j : ℝ)) ^ A :=
      mul_nonneg hC (pow_nonneg (by positivity) _)
    have h1X : (0 : ℝ)
        ≤ 1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * (1 + Z) ^ gamma :=
      add_nonneg zero_le_one hX
    have hstep1 : ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * W (dv i) zr
        ≤ C * (dv i : ℝ) ^ A
          * (((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * (1 + Z) ^ gamma) := by
      have h1 := mul_le_mul_of_nonneg_left (hShell (dv i)) hfac
      have heq : ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
            * (C * (dv i : ℝ) ^ A * (1 + Z) ^ gamma)
          = C * (dv i : ℝ) ^ A
            * (((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
              * (1 + Z) ^ gamma) := by ring
      rwa [heq] at h1
    have hstep2 : C * (dv i : ℝ) ^ A
          * (((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * (1 + Z) ^ gamma)
        ≤ C * (10 * (j : ℝ)) ^ A
          * (1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
            * (1 + Z) ^ gamma) := by
      have h1 : C * (dv i : ℝ) ^ A
            * (((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * (1 + Z) ^ gamma)
          ≤ C * (dv i : ℝ) ^ A
            * (1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
              * (1 + Z) ^ gamma) :=
        mul_le_mul_of_nonneg_left (by linarith) hCDA
      exact h1.trans (mul_le_mul_of_nonneg_right hDAmono h1X)
    have hstep3 : C * (10 * (j : ℝ)) ^ A
          * (1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
            * (1 + Z) ^ gamma)
        ≤ C * (10 * (j : ℝ)) ^ A
          * (1 + Cconv * (j : ℝ) * (N / Z ^ (1 - gamma))) :=
      mul_le_mul_of_nonneg_left (by linarith [hconv i hi]) hC10
    have heq : C * (10 * (j : ℝ)) ^ A
          * (1 + Cconv * (j : ℝ) * (N / Z ^ (1 - gamma)))
        = (C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
          + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
            * (N / Z ^ (1 - gamma)) := by
      rw [mul_pow, pow_succ]
      ring
    calc slice i ≤ (Nword (sv i) (dv i) zr : ℝ) := hslice i hi
      _ ≤ ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * W (dv i) zr :=
        hNW i hi
      _ ≤ C * (dv i : ℝ) ^ A
          * (((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * (1 + Z) ^ gamma) :=
        hstep1
      _ ≤ C * (10 * (j : ℝ)) ^ A
          * (1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
            * (1 + Z) ^ gamma) := hstep2
      _ ≤ C * (10 * (j : ℝ)) ^ A
          * (1 + Cconv * (j : ℝ) * (N / Z ^ (1 - gamma))) := hstep3
      _ = (C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
          + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
            * (N / Z ^ (1 - gamma)) := heq
  have hB : (0 : ℝ) ≤ (C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
      + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
        * (N / Z ^ (1 - gamma)) :=
    add_nonneg
      (mul_nonneg hK0 (pow_nonneg (Nat.cast_nonneg j) _))
      (mul_nonneg (mul_nonneg (mul_nonneg hK0 hCconv)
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
        * ((C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
          + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
            * (N / Z ^ (1 - gamma))) := by
    calc (∑ i ∈ slices, slice i)
        ≤ ∑ _i ∈ slices,
          ((C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
            + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
              * (N / Z ^ (1 - gamma))) :=
          Finset.sum_le_sum (fun i hi => hper i hi)
      _ = (slices.card : ℝ)
          * ((C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
            + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
              * (N / Z ^ (1 - gamma))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc min U V ≤ U := min_le_left _ _
    _ ≤ ∑ i ∈ slices, slice i := hU
    _ ≤ (slices.card : ℝ)
        * ((C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
          + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
            * (N / Z ^ (1 - gamma))) := hsum
    _ ≤ (j : ℝ) ^ 2
        * ((C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
          + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
            * (N / Z ^ (1 - gamma))) :=
      mul_le_mul_of_nonneg_right hcardR hB
    _ = (C * (10 : ℝ) ^ A) * (j : ℝ) ^ (A + 2)
        + ((C * (10 : ℝ) ^ A) * Cconv) * (j : ℝ) ^ (A + 3) * N
          / Z ^ (1 - gamma) := by
      rw [pow_add (j : ℝ) A 2, pow_add (j : ℝ) A 3,
        pow_succ (j : ℝ) A]
      ring

end CollatzConjecture.WRNormalisationConditional
