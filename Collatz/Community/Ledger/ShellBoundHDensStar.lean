import Mathlib

/-!
# ShellBound implies HDensStar, min bound, converse obstruction

Source part lean-ea40c71f06a3; definitions from findings note
n-e430eb6e31 (think-10b579d66356) and n-4d770f6044
(divergence-basins route).

From n-e430eb6e31 section 1: the shell bound implies (a*)
exactly via `N(s,D,z) <= (2^s/3^D) W_D(z)` (the mixture term),
for all slices.  The converse is false as stated: shell
controls small-s mixture mass that (a*) never sees, and the
`+1` in (a*) makes the converse summation diverge like
`(3/2)^D`; refuting the shell bound would not refute (a*).
Exact remaining form (SB'): `W_D(z) <= C D^A sqrt(1+z)`.
Section 3 records the predecessor induction identity
`W_D(z) = sum alpha_p W_t(x_p)`.

This file formalizes the provable core, with the word-level
inputs as explicit hypotheses (none is asserted):

* `shell_implies_hdensStar`: from the mixture bound
  `hNW : N(s,D,z) <= (2^s/3^D) W_D(z)` and the shell bound
  `W_D(z) <= C D^A sqrt(1+z)` (`hShell`, kept as a hypothesis;
  (SB') is OPEN), conclude
  `N(s,D,z) <= C D^A [1 + (2^s/3^D) sqrt(1+z)]`, the
  HDensStar/(a*) shape at `gamma = 1/2`.
* `shell_min_bound`: the resulting min bound: under the same
  inputs on occurring slices (with `D <= 10j`), the slice
  conversion (`hconv`), the distinct-words slice bound
  (`hslice`), the slice partition of `U` (`hU`), and at most
  `j*j` slices (`hcard`),
  `min(U,V) <= (C*10^A) j^{A+2}
    + ((C*10^A)*Cconv) j^{A+3} N / sqrt(Z)`,
  i.e. `C' j^{A+2} + C' j^{A+3} 2^j/sqrt(Z)` with the explicit
  constant `C' = C*10^A` (times the conversion constant in
  the second term).  Here `N` is `2^j` as a real and `Z` is
  `Z_j(m)`.
* `geom32_le_sum`: the arithmetic core of the converse
  obstruction: `(3/2)^D <= sum_{s<=D} (3/2)^s`, so any
  converse summation recovering shell mass from the `+1`
  terms of (a*) grows at least like `(3/2)^D`
  (n-e430eb6e31 section 1); no polynomial shell bound can be
  recovered that way.
* `predecessor_bound_of_identity`: from the predecessor
  identity `W_D(z) = sum_p alpha_p W_t(x_p)` (hypothesis
  `hident`, n-e430eb6e31 section 3) and pointwise bounds on
  the predecessor values, `W_D(z) <= sum_p alpha_p M_p`.

No Collatz conclusion is claimed: (SB')/PE and the
bounded-orbit descent remain unproved.
-/

namespace CollatzConjecture.ShellBoundHDensStar

/-- ShellBound implies HDensStar/(a*) at one slice: from
`N(s,D,z) <= (2^s/3^D) W_D(z)` (`hNW`, the mixture term of
n-e430eb6e31 section 1) and `W_D(z) <= C D^A sqrt(1+z)`
(`hShell`, kept as a hypothesis), conclude
`N(s,D,z) <= C D^A [1 + (2^s/3^D) sqrt(1+z)]`. -/
theorem shell_implies_hdensStar {Nword : ℕ → ℕ → ℕ → ℕ}
    {W : ℕ → ℕ → ℝ} {C : ℝ} {A s D z : ℕ}
    (hC : 0 ≤ C)
    (hNW : (Nword s D z : ℝ)
      ≤ ((2 : ℝ) ^ s / (3 : ℝ) ^ D) * W D z)
    (hShell : W D z ≤ C * (D : ℝ) ^ A * Real.sqrt (1 + (z : ℝ))) :
    (Nword s D z : ℝ)
      ≤ C * (D : ℝ) ^ A
        * (1 + ((2 : ℝ) ^ s / (3 : ℝ) ^ D) * Real.sqrt (1 + (z : ℝ))) := by
  have hfac : (0 : ℝ) ≤ (2 : ℝ) ^ s / (3 : ℝ) ^ D := by positivity
  have hsqrt : (0 : ℝ) ≤ Real.sqrt (1 + (z : ℝ)) := Real.sqrt_nonneg _
  have hDA : (0 : ℝ) ≤ C * (D : ℝ) ^ A :=
    mul_nonneg hC (pow_nonneg (Nat.cast_nonneg D) _)
  have hX : (0 : ℝ) ≤ ((2 : ℝ) ^ s / (3 : ℝ) ^ D) * Real.sqrt (1 + (z : ℝ)) :=
    mul_nonneg hfac hsqrt
  calc (Nword s D z : ℝ)
      ≤ ((2 : ℝ) ^ s / (3 : ℝ) ^ D) * W D z := hNW
    _ ≤ ((2 : ℝ) ^ s / (3 : ℝ) ^ D)
        * (C * (D : ℝ) ^ A * Real.sqrt (1 + (z : ℝ))) :=
      mul_le_mul_of_nonneg_left hShell hfac
    _ = C * (D : ℝ) ^ A
        * (((2 : ℝ) ^ s / (3 : ℝ) ^ D) * Real.sqrt (1 + (z : ℝ))) := by
      ring
    _ ≤ C * (D : ℝ) ^ A
        * (1 + ((2 : ℝ) ^ s / (3 : ℝ) ^ D) * Real.sqrt (1 + (z : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hDA

/-- Predecessor bound: from the identity
`W_D(z) = sum_p alpha_p W_t(x_p)` (`hident`, hypothesis from
n-e430eb6e31 section 3) with `alpha_p >= 0` and pointwise
predecessor bounds `W_t(x_p) <= M_p`, conclude
`W_D(z) <= sum_p alpha_p M_p`. -/
theorem predecessor_bound_of_identity {ι : Type*} {preds : Finset ι}
    {alpha : ι → ℝ} {Wt : ι → ℝ} {M : ι → ℝ} {Wz : ℝ}
    (hident : Wz = ∑ p ∈ preds, alpha p * Wt p)
    (halpha : ∀ p ∈ preds, 0 ≤ alpha p)
    (hbound : ∀ p ∈ preds, Wt p ≤ M p) :
    Wz ≤ ∑ p ∈ preds, alpha p * M p := by
  rw [hident]
  exact Finset.sum_le_sum
    (fun p hp => mul_le_mul_of_nonneg_left (hbound p hp) (halpha p hp))

/-- Converse obstruction, arithmetic core: `(3/2)^D` is at
most the partial geometric sum `sum_{s=0}^{D} (3/2)^s`, so a
converse summation that must dominate these terms grows at
least like `(3/2)^D` (n-e430eb6e31 section 1). -/
theorem geom32_le_sum (D : ℕ) :
    (3 / 2 : ℝ) ^ D ≤ ∑ s ∈ Finset.range (D + 1), (3 / 2 : ℝ) ^ s := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_left
      (Finset.sum_nonneg (fun s _ => by positivity))

/-- Conditional min bound at `gamma = 1/2`: under the mixture
bound (`hNW`), the shell bound (`hShell`, kept as a
hypothesis), the slice conversion (`hconv`), the
distinct-words slice bound (`hslice`), the slice partition
of `U` (`hU`), bounds `s,D <= 10j` on slices (`hsb`), and at
most `j*j` slices (`hcard`), the smaller paired-branch count
satisfies
`min(U,V) <= (C*10^A) j^{A+2}
  + ((C*10^A)*Cconv) j^{A+3} N / sqrt(Z)`.
Here `Z` is `Z_j(m)` as a real, `N` is `2^j` as a real,
`zr` is the target residue, `W` is the shell weight `W_D`,
and `Nword` is the word count `N(s,D,z)`. -/
theorem shell_min_bound {Nword : ℕ → ℕ → ℕ → ℕ} {W : ℕ → ℕ → ℝ}
    {j A : ℕ} {C Cconv N Z : ℝ} {ι : Type*}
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
      W D zr ≤ C * (D : ℝ) ^ A * Real.sqrt (1 + Z))
    (hconv : ∀ i ∈ slices,
      ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * Real.sqrt (1 + Z)
        ≤ Cconv * (j : ℝ) * (N / Real.sqrt Z))
    (hcard : slices.card ≤ j * j) :
    min U V ≤ (C * (10 : ℝ) ^ A) * (j : ℝ) ^ (A + 2)
      + ((C * (10 : ℝ) ^ A) * Cconv) * (j : ℝ) ^ (A + 3) * N
        / Real.sqrt Z := by
  have hsqrtZ : (0 : ℝ) ≤ Real.sqrt Z := Real.sqrt_nonneg _
  have hsqrt1Z : (0 : ℝ) ≤ Real.sqrt (1 + Z) := Real.sqrt_nonneg _
  have hP : (0 : ℝ) ≤ N / Real.sqrt Z := div_nonneg hN hsqrtZ
  have hK0 : (0 : ℝ) ≤ C * (10 : ℝ) ^ A :=
    mul_nonneg hC (pow_nonneg (by norm_num) _)
  have hper : ∀ i ∈ slices,
      slice i ≤ (C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
        + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
          * (N / Real.sqrt Z) := by
    intro i hi
    have hb := hsb i hi
    have hfac : (0 : ℝ) ≤ (2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i) := by
      positivity
    have hX : (0 : ℝ)
        ≤ ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * Real.sqrt (1 + Z) :=
      mul_nonneg hfac hsqrt1Z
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
        ≤ 1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * Real.sqrt (1 + Z) :=
      add_nonneg zero_le_one hX
    have hstep1 : ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * W (dv i) zr
        ≤ C * (dv i : ℝ) ^ A
          * (((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * Real.sqrt (1 + Z)) := by
      have h1 := mul_le_mul_of_nonneg_left (hShell (dv i)) hfac
      have heq : ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
            * (C * (dv i : ℝ) ^ A * Real.sqrt (1 + Z))
          = C * (dv i : ℝ) ^ A
            * (((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
              * Real.sqrt (1 + Z)) := by ring
      rwa [heq] at h1
    have hstep2 : C * (dv i : ℝ) ^ A
          * (((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * Real.sqrt (1 + Z))
        ≤ C * (10 * (j : ℝ)) ^ A
          * (1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
            * Real.sqrt (1 + Z)) := by
      have h1 : C * (dv i : ℝ) ^ A
            * (((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
              * Real.sqrt (1 + Z))
          ≤ C * (dv i : ℝ) ^ A
            * (1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
              * Real.sqrt (1 + Z)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCDA
      exact h1.trans (mul_le_mul_of_nonneg_right hDAmono h1X)
    have hstep3 : C * (10 * (j : ℝ)) ^ A
          * (1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
            * Real.sqrt (1 + Z))
        ≤ C * (10 * (j : ℝ)) ^ A
          * (1 + Cconv * (j : ℝ) * (N / Real.sqrt Z)) :=
      mul_le_mul_of_nonneg_left (by linarith [hconv i hi]) hC10
    have heq : C * (10 * (j : ℝ)) ^ A
          * (1 + Cconv * (j : ℝ) * (N / Real.sqrt Z))
        = (C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
          + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
            * (N / Real.sqrt Z) := by
      rw [mul_pow, pow_succ]
      ring
    calc slice i ≤ (Nword (sv i) (dv i) zr : ℝ) := hslice i hi
      _ ≤ ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * W (dv i) zr :=
        hNW i hi
      _ ≤ C * (dv i : ℝ) ^ A
          * (((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) * Real.sqrt (1 + Z)) :=
        hstep1
      _ ≤ C * (10 * (j : ℝ)) ^ A
          * (1 + ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
            * Real.sqrt (1 + Z)) := hstep2
      _ ≤ C * (10 * (j : ℝ)) ^ A
          * (1 + Cconv * (j : ℝ) * (N / Real.sqrt Z)) := hstep3
      _ = (C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
          + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
            * (N / Real.sqrt Z) := heq
  have hB : (0 : ℝ) ≤ (C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
      + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
        * (N / Real.sqrt Z) :=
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
            * (N / Real.sqrt Z)) := by
    calc (∑ i ∈ slices, slice i)
        ≤ ∑ _i ∈ slices,
          ((C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
            + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
              * (N / Real.sqrt Z)) :=
          Finset.sum_le_sum (fun i hi => hper i hi)
      _ = (slices.card : ℝ)
          * ((C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
            + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
              * (N / Real.sqrt Z)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc min U V ≤ U := min_le_left _ _
    _ ≤ ∑ i ∈ slices, slice i := hU
    _ ≤ (slices.card : ℝ)
        * ((C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
          + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
            * (N / Real.sqrt Z)) := hsum
    _ ≤ (j : ℝ) ^ 2
        * ((C * (10 : ℝ) ^ A) * (j : ℝ) ^ A
          + (C * (10 : ℝ) ^ A) * Cconv * (j : ℝ) ^ (A + 1)
            * (N / Real.sqrt Z)) :=
      mul_le_mul_of_nonneg_right hcardR hB
    _ = (C * (10 : ℝ) ^ A) * (j : ℝ) ^ (A + 2)
        + ((C * (10 : ℝ) ^ A) * Cconv) * (j : ℝ) ^ (A + 3) * N
          / Real.sqrt Z := by
      rw [pow_add (j : ℝ) A 2, pow_add (j : ℝ) A 3,
        pow_succ (j : ℝ) A]
      ring

end CollatzConjecture.ShellBoundHDensStar
