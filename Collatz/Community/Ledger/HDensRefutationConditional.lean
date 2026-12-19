import Mathlib

/-!
# H_dens exponential refutation and the (a*) conditional bound (conditional)

Source part lean-690d9f8364df / notes n-925a6548a4, n-32eb80e0d9,
n-a3364890cb.

The notes define, for inverse odd-gap words `h = (h_1,..,h_D)` with
`h_i >= 1` and total `s`, the residue
`R(h) = sum_i 3^{i-1} 2^{-s_i} mod 3^D` (`s_i` = partial sums), the
count `N(s,D,z) = #{h : sum = s, length D, R(h) = z mod 3^D}`, and
the density ratio `f(s,D,z) = N / (binom(s-1,D-1)/3^D)`.

This file formalizes the provable core with the two combinatorial
inputs as explicit hypotheses (their word-level proofs are not
formalized here):

* `hsum`: the total word count
  `sum_{z < 3^D} N(s,D,z) = binom(s-1,D-1)` (stars and bars).
* `hM`: the prepend-1 injection count inequality behind the
  first-gap lift `z -> (1+3z)/2` of n-32eb80e0d9: for each `(s,D)`
  some `φ` (that lift, mod `3^{D+1}`) satisfies
  `N(s,D,z') <= N(s+1,D+1,φ z')`.

Proved here: `f` is `fN` below; `fmax` is `max_z f(s,D,z)`;
`max_z f >= 1` (average); the first-gap lift
`fmax(s+1,D+1) >= 3D/s · fmax(s,D)` in the shifted variables of
`fmax_lift`; iteration to the exponential lower bound
`fmax(2D,D) >= (6/5)^{D/4}` for `D >= 12`; and the polynomial
refutation (no `C, A` bound `fmax(2D,D) <= C (2D)^A` for all `D`),
which kills polynomial H_dens over all residues. The sharp liminf
constant `log(9/8)` of n-32eb80e0d9 is not formalized; the rate
`(6/5)^{1/4}` per unit `D` proved here suffices for the refutation.

Part (2): `astar_min_bound` assumes the corrected density bound
(a*) of n-32eb80e0d9 at a slice in the form `U <= C m j^A`
(slice majorization input of n-a3364890cb / n-925a6548a4 §2) and
`m <= j^2`, and derives
`min(U,V) <= C j^{A+2} + C j^A j^{7/3} Ntot/sqrt(Z)`; the `V`
slice majorization and the product-identity/harmonic conversion
of n-925a6548a4 §2 are not needed for this form since
`min(U,V) <= U` and the second term is nonnegative. (a*) itself
remains an open hypothesis. No Collatz conclusion is claimed.
-/

namespace CollatzConjecture.HDensRefutationConditional

open Filter Topology

/-- Density ratio `f(s,D,z) = N(s,D,z) / (binom(s-1,D-1)/3^D)`. -/
noncomputable def fN (N : ℕ → ℕ → ℕ → ℕ) (s D z : ℕ) : ℝ :=
  (N s D z : ℝ) / ((Nat.choose (s - 1) (D - 1) : ℝ) / (3 : ℝ) ^ D)

/-- `max_z f(s,D,z)` over residues `z < 3^D`. -/
noncomputable def fmax (N : ℕ → ℕ → ℕ → ℕ) (s D : ℕ) : ℝ :=
  (Finset.range (3 ^ D)).sup'
    ⟨0, Finset.mem_range.mpr (by positivity)⟩ (fun z => fN N s D z)

theorem le_fmax {N : ℕ → ℕ → ℕ → ℕ} {s D z : ℕ} (hz : z < 3 ^ D) :
    fN N s D z ≤ fmax N s D :=
  Finset.le_sup' _ (Finset.mem_range.mpr hz)

theorem fmax_le {N : ℕ → ℕ → ℕ → ℕ} {s D : ℕ} {a : ℝ}
    (h : ∀ z : ℕ, z < 3 ^ D → fN N s D z ≤ a) : fmax N s D ≤ a := by
  unfold fmax
  apply Finset.sup'_le
  intro z hz
  exact h z (Finset.mem_range.mp hz)

/-- The maximum density is at least the average `1`, assuming the
total word count `hsum`. -/
theorem one_le_fmax {N : ℕ → ℕ → ℕ → ℕ}
    (hsum : ∀ s D : ℕ, 2 ≤ D → D ≤ s →
      (∑ z ∈ Finset.range (3 ^ D), N s D z) = Nat.choose (s - 1) (D - 1))
    {s D : ℕ} (hD : 2 ≤ D) (hDs : D ≤ s) : 1 ≤ fmax N s D := by
  by_contra hlt
  push_neg at hlt
  have hCpos : (0 : ℝ) < (Nat.choose (s - 1) (D - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hsumf : (∑ z ∈ Finset.range (3 ^ D), fN N s D z) = (3 : ℝ) ^ D := by
    have hcast : (∑ z ∈ Finset.range (3 ^ D), (N s D z : ℝ))
        = (Nat.choose (s - 1) (D - 1) : ℝ) := by
      rw [← Nat.cast_sum, hsum s D hD hDs]
    simp only [fN]
    rw [← Finset.sum_div, hcast]
    have hne : (Nat.choose (s - 1) (D - 1) : ℝ) ≠ 0 := hCpos.ne'
    field_simp
  have hlt_sum : (∑ z ∈ Finset.range (3 ^ D), fN N s D z)
      < ∑ _z ∈ Finset.range (3 ^ D), (1 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro z hz
      exact (le_fmax (Finset.mem_range.mp hz)).trans hlt.le
    · refine ⟨0, Finset.mem_range.mpr (by positivity), ?_⟩
      exact lt_of_le_of_lt (le_fmax (by positivity)) hlt
  rw [hsumf] at hlt_sum
  simp only [Finset.sum_const, Finset.card_range, nsmul_one] at hlt_sum
  push_cast at hlt_sum
  exact (lt_irrefl _) hlt_sum

/-- Binomial absorption in the shifted variables:
`choose (n+1) (d+1) * (d+1) = choose n d * (n+1)`. -/
theorem choose_mul_succ (n d : ℕ) (h : d ≤ n) :
    Nat.choose (n + 1) (d + 1) * (d + 1) = Nat.choose n d * (n + 1) := by
  have hA := Nat.choose_mul_factorial_mul_factorial (n := n + 1) (k := d + 1)
    (by omega)
  have hB := Nat.choose_mul_factorial_mul_factorial (n := n) (k := d) h
  simp only [Nat.factorial_succ] at hA
  rw [show n + 1 - (d + 1) = n - d by omega] at hA
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.factorial d * Nat.factorial (n - d) by positivity)
  calc (Nat.choose (n + 1) (d + 1) * (d + 1)) * (Nat.factorial d * Nat.factorial (n - d))
      = Nat.choose (n + 1) (d + 1) * ((d + 1) * Nat.factorial d) * Nat.factorial (n - d) := by ring
    _ = (n + 1) * Nat.factorial n := hA
    _ = (Nat.choose n d * (n + 1)) * (Nat.factorial d * Nat.factorial (n - d)) := by
        rw [← hB]; ring

/-- One-step density lift at a point: the count inequality
`N(n+1,d+1,z') <= N(n+2,d+2,w)` implies
`f(n+2,d+2,w) >= 3(d+1)/(n+1) · f(n+1,d+1,z')`. -/
theorem f_lift {N : ℕ → ℕ → ℕ → ℕ} {n d : ℕ} (hd : d ≤ n) {z' w : ℕ}
    (hw : N (n + 1) (d + 1) z' ≤ N (n + 2) (d + 2) w) :
    (3 * ((d + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * fN N (n + 1) (d + 1) z'
      ≤ fN N (n + 2) (d + 2) w := by
  have hC1pos : (0 : ℝ) < (Nat.choose (n + 1) (d + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hC0pos : (0 : ℝ) < (Nat.choose n d : ℝ) := by
    exact_mod_cast Nat.choose_pos hd
  have hchoose : (Nat.choose (n + 1) (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ)
      = (Nat.choose n d : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast choose_mul_succ n d hd
  have halg : ∀ x : ℝ,
      (3 * ((d + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
        * (x / ((Nat.choose n d : ℝ) / (3 : ℝ) ^ (d + 1)))
      = x / ((Nat.choose (n + 1) (d + 1) : ℝ) / (3 : ℝ) ^ (d + 2)) := by
    intro x
    have hpow : (3 : ℝ) ^ (d + 2) = 3 * (3 : ℝ) ^ (d + 1) := by
      rw [pow_add, pow_add]; ring
    calc (3 * ((d + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
          * (x / ((Nat.choose n d : ℝ) / (3 : ℝ) ^ (d + 1)))
        = (3 * ((d + 1 : ℕ) : ℝ) * (x * (3 : ℝ) ^ (d + 1)))
          / (((n + 1 : ℕ) : ℝ) * (Nat.choose n d : ℝ)) := by
          have hn1ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
          have hC0ne : (Nat.choose n d : ℝ) ≠ 0 := hC0pos.ne'
          field_simp
      _ = x * (3 : ℝ) ^ (d + 2) / (Nat.choose (n + 1) (d + 1) : ℝ) := by
          rw [hpow, div_eq_div_iff (mul_pos (by positivity) hC0pos).ne' hC1pos.ne']
          have key : ((n + 1 : ℕ) : ℝ) * (Nat.choose n d : ℝ)
              = (Nat.choose (n + 1) (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ) := by
            rw [mul_comm]; exact hchoose.symm
          rw [key]; ring
      _ = x / ((Nat.choose (n + 1) (d + 1) : ℝ) / (3 : ℝ) ^ (d + 2)) := by
          rw [div_div_eq_mul_div]
  have havgpos : (0 : ℝ)
      < (Nat.choose (n + 1) (d + 1) : ℝ) / (3 : ℝ) ^ (d + 2) :=
    div_pos hC1pos (by positivity)
  have hle : (N (n + 1) (d + 1) z' : ℝ)
        / ((Nat.choose (n + 1) (d + 1) : ℝ) / (3 : ℝ) ^ (d + 2))
      ≤ (N (n + 2) (d + 2) w : ℝ)
        / ((Nat.choose (n + 1) (d + 1) : ℝ) / (3 : ℝ) ^ (d + 2)) := by
    have hcast : (N (n + 1) (d + 1) z' : ℝ) ≤ (N (n + 2) (d + 2) w : ℝ) := by
      exact_mod_cast hw
    have hmul := mul_le_mul_of_nonneg_right hcast (inv_nonneg.mpr havgpos.le)
    simpa only [div_eq_mul_inv] using hmul
  rw [← halg] at hle
  simp only [fN]
  rw [show n + 1 - 1 = n by omega, show d + 1 - 1 = d by omega,
    show n + 2 - 1 = n + 1 by omega, show d + 2 - 1 = d + 1 by omega]
  exact hle

/-- One-step lift for the maximum density, from the prepend-1
injection count inequality `hcount` at the lift map `φ`. -/
theorem fmax_lift {N : ℕ → ℕ → ℕ → ℕ} {n d : ℕ} (hd : d ≤ n) (φ : ℕ → ℕ)
    (hφ : ∀ z' : ℕ, z' < 3 ^ (d + 1) → φ z' < 3 ^ (d + 2))
    (hcount : ∀ z' : ℕ, z' < 3 ^ (d + 1) →
      N (n + 1) (d + 1) z' ≤ N (n + 2) (d + 2) (φ z')) :
    (3 * ((d + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * fmax N (n + 1) (d + 1)
      ≤ fmax N (n + 2) (d + 2) := by
  obtain ⟨z', hz'mem, hz'max⟩ := Finset.exists_max_image
    (Finset.range (3 ^ (d + 1))) (fun z => fN N (n + 1) (d + 1) z)
    ⟨0, Finset.mem_range.mpr (by positivity)⟩
  have hz' : z' < 3 ^ (d + 1) := Finset.mem_range.mp hz'mem
  have hmaxeq : fmax N (n + 1) (d + 1) = fN N (n + 1) (d + 1) z' :=
    le_antisymm
      (fmax_le (fun z hz => hz'max z (Finset.mem_range.mpr hz)))
      (le_fmax hz')
  rw [hmaxeq]
  exact (f_lift hd (hcount z' hz')).trans (le_fmax (hφ z' hz'))

/-- Iteration of the one-step lift: after `k` prepend steps the
maximum density at `(n+k+1, d+k+1)` is at least the product of the
step factors times `fmax` at `(n+1, d+1)`. -/
theorem fmax_iterate {N : ℕ → ℕ → ℕ → ℕ} {n d : ℕ} (hd : d ≤ n)
    (φ : ℕ → ℕ → ℕ)
    (hφ : ∀ k z' : ℕ, z' < 3 ^ (d + 1 + k) → φ k z' < 3 ^ (d + 2 + k))
    (hcount : ∀ k z' : ℕ, z' < 3 ^ (d + 1 + k) →
      N (n + 1 + k) (d + 1 + k) z' ≤ N (n + 2 + k) (d + 2 + k) (φ k z'))
    (k : ℕ) :
    (∏ j ∈ Finset.range k,
        (3 * (((d + 1 + j : ℕ)) : ℝ) / (((n + 1 + j : ℕ)) : ℝ)))
      * fmax N (n + 1) (d + 1)
    ≤ fmax N (n + 1 + k) (d + 1 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih
    have hφ' : ∀ z' : ℕ, z' < 3 ^ (d + k + 1) → φ k z' < 3 ^ (d + k + 2) := by
      intro z' hz'
      have e1 : d + k + 1 = d + 1 + k := by omega
      have e2 : d + 2 + k = d + k + 2 := by omega
      rw [e1] at hz'
      have hres := hφ k z' hz'
      rw [e2] at hres
      exact hres
    have hcount' : ∀ z' : ℕ, z' < 3 ^ (d + k + 1) →
        N (n + k + 1) (d + k + 1) z' ≤ N (n + k + 2) (d + k + 2) (φ k z') := by
      intro z' hz'
      have e1 : d + k + 1 = d + 1 + k := by omega
      have e2 : n + 2 + k = n + k + 2 := by omega
      have e3 : d + 2 + k = d + k + 2 := by omega
      have e4 : n + 1 + k = n + k + 1 := by omega
      have e5 : d + 1 + k = d + k + 1 := by omega
      rw [e1] at hz'
      have hres := hcount k z' hz'
      rw [e2, e3, e4, e5] at hres
      exact hres
    have hstep : (3 * (((d + k + 1 : ℕ)) : ℝ) / (((n + k + 1 : ℕ)) : ℝ))
          * fmax N (n + k + 1) (d + k + 1)
        ≤ fmax N (n + k + 2) (d + k + 2) :=
      fmax_lift (n := n + k) (d := d + k) (by omega) (φ k) hφ' hcount'
    rw [Finset.prod_range_succ]
    have hfactor_nonneg : (0 : ℝ)
        ≤ 3 * (((d + k + 1 : ℕ)) : ℝ) / (((n + k + 1 : ℕ)) : ℝ) := by
      positivity
    have hnorm1 : ((n + 1 + k : ℕ) : ℝ) = ((n + k + 1 : ℕ) : ℝ) := by
      norm_cast; omega
    have hnorm2 : ((d + 1 + k : ℕ) : ℝ) = ((d + k + 1 : ℕ) : ℝ) := by
      norm_cast; omega
    have hidx1 : n + 1 + (k + 1) = n + k + 2 := by omega
    have hidx2 : d + 1 + (k + 1) = d + k + 2 := by omega
    rw [hidx1, hidx2, hnorm1, hnorm2]
    have hprev' : (∏ j ∈ Finset.range k,
          (3 * (((d + 1 + j : ℕ)) : ℝ) / (((n + 1 + j : ℕ)) : ℝ)))
        * fmax N (n + 1) (d + 1) ≤ fmax N (n + k + 1) (d + k + 1) := by
      rw [show n + k + 1 = n + 1 + k by omega, show d + k + 1 = d + 1 + k by omega]
      exact hprev
    calc (∏ j ∈ Finset.range k,
            (3 * (((d + 1 + j : ℕ)) : ℝ) / (((n + 1 + j : ℕ)) : ℝ)))
          * (3 * (((d + k + 1 : ℕ)) : ℝ) / (((n + k + 1 : ℕ)) : ℝ))
          * fmax N (n + 1) (d + 1)
        = (3 * (((d + k + 1 : ℕ)) : ℝ) / (((n + k + 1 : ℕ)) : ℝ))
          * ((∏ j ∈ Finset.range k,
              (3 * (((d + 1 + j : ℕ)) : ℝ) / (((n + 1 + j : ℕ)) : ℝ)))
            * fmax N (n + 1) (d + 1)) := by ring
      _ ≤ (3 * (((d + k + 1 : ℕ)) : ℝ) / (((n + k + 1 : ℕ)) : ℝ))
          * fmax N (n + k + 1) (d + k + 1) :=
        mul_le_mul_of_nonneg_left hprev' hfactor_nonneg
      _ ≤ fmax N (n + k + 2) (d + k + 2) := hstep

/-- Each step factor on the diagonal block starting at `(2D, D)`,
with `D = 4q + r`, is at least `6/5`, provided `D ≥ 12`. -/
theorem factor_ge {D : ℕ} (hD : 12 ≤ D) (j : ℕ) (hj : j < D / 4) :
    (6 : ℝ) / 5
      ≤ 3 * (((D + 1 + j : ℕ)) : ℝ) / (((2 * D + 1 + j : ℕ)) : ℝ) := by
  have hjR : (j : ℝ) ≤ (D : ℝ) / 4 := by
    calc (j : ℝ) ≤ ((D / 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt hj
      _ ≤ (D : ℝ) / 4 := Nat.cast_div_le
  have hpos : (0 : ℝ) < (((2 * D + 1 + j : ℕ)) : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  have hge : (D : ℝ) + 1 ≤ ((D + 1 + j : ℕ) : ℝ) := by
    have h1 : (((D + 1 : ℕ)) : ℝ) ≤ ((D + 1 + j : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right (D + 1) j
    have h2 : (((D + 1 : ℕ)) : ℝ) = (D : ℝ) + 1 := by
      simp only [Nat.cast_add, Nat.cast_one]
    rw [h2] at h1; exact h1
  have hleB : ((2 * D + 1 + j : ℕ) : ℝ) ≤ 2 * (D : ℝ) + 1 + (D : ℝ) / 4 := by
    have hcast : ((2 * D + 1 + j : ℕ) : ℝ) = 2 * (D : ℝ) + 1 + (j : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast]; linarith [hjR]
  linarith [hge, hleB]

/-- Lower bound `choose n k * k! >= (n-k+1)^k` in ℝ, by induction
on `k` using `Nat.choose_succ_right_eq`. -/
theorem choose_factorial_ge (n k : ℕ) (hk : k ≤ n) :
    ((n - k + 1 : ℕ) : ℝ) ^ k ≤ (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have ih' := ih hk'
    have hstep : (Nat.choose n (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ)
        = (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      have hNat : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) :=
        Nat.choose_succ_right_eq n k
      calc (Nat.choose n (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ)
          = ((Nat.choose n (k + 1) * (k + 1) : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
            simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
              Nat.cast_one]
            ring
        _ = (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
            rw [hNat]; simp only [Nat.cast_mul]
    rw [hstep]
    have e : n - (k + 1) + 1 = n - k := by omega
    rw [e, pow_succ]
    have hcast : ((n - k : ℕ) : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ _
    calc ((n - k : ℕ) : ℝ) ^ k * ((n - k : ℕ) : ℝ)
        ≤ ((n - k + 1 : ℕ) : ℝ) ^ k * ((n - k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hcast k) (by positivity)
      _ ≤ ((Nat.choose n k : ℝ) * (Nat.factorial k : ℝ)) * ((n - k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right ih' (by positivity)
      _ = (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by ring

/-- Exponential dominates polynomial: `(6/5)^n / (n+1)^A → ∞`,
by keeping one binomial term of `(1 + 1/5)^n`. -/
theorem exp_tendsto_atTop_div_pow (A : ℕ) :
    Tendsto (fun n : ℕ => ((6 : ℝ) / 5) ^ n / ((n : ℝ) + 1) ^ A)
      atTop atTop := by
  set k := A + 1 with hk
  set c₀ : ℝ := (1 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ k / (Nat.factorial k : ℝ) with hc₀
  have hc₀pos : 0 < c₀ := by
    rw [hc₀]
    exact div_pos (mul_pos (by positivity) (by positivity))
      (by exact_mod_cast Nat.factorial_pos k)
  have hterm : ∀ n : ℕ, k ≤ n →
      (Nat.choose n k : ℝ) * (1 / 5 : ℝ) ^ k ≤ ((6 : ℝ) / 5) ^ n := by
    intro n hn
    have hexp : ((6 : ℝ) / 5) ^ n
        = ∑ i ∈ Finset.range (n + 1),
          (1 : ℝ) ^ i * (1 / 5 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ) := by
      have h65 : (6 : ℝ) / 5 = 1 + 1 / 5 := by norm_num
      rw [h65, add_pow]
    rw [hexp]
    have hmem : (n - k) ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (by omega)
    calc (Nat.choose n k : ℝ) * (1 / 5 : ℝ) ^ k
        = (1 : ℝ) ^ (n - k) * (1 / 5 : ℝ) ^ (n - (n - k))
          * (Nat.choose n (n - k) : ℝ) := by
          rw [Nat.choose_symm hn, show n - (n - k) = k by omega]
          rw [one_pow, one_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.range (n + 1),
            (1 : ℝ) ^ i * (1 / 5 : ℝ) ^ (n - i) * (Nat.choose n i : ℝ) := by
          exact Finset.single_le_sum
            (f := fun i : ℕ => (1 : ℝ) ^ i * (1 / 5 : ℝ) ^ (n - i)
              * (Nat.choose n i : ℝ))
            (fun i _ => by positivity) hmem
  refine tendsto_atTop_mono' (f₁ := fun n : ℕ => c₀ * ((n : ℝ) + 1)) atTop ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * k)] with n hn
    have hn2 : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hkn : k ≤ n := by omega
    have hterm' := hterm n hkn
    have hlb := choose_factorial_ge n k hkn
    have hcast2 : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
      rw [show n - k + 1 = n + 1 - k by omega,
        Nat.cast_sub (by omega : k ≤ n + 1)]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    have hhalf : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) - (k : ℝ) + 1 := by
      linarith [hn2]
    have hC1 : ((n : ℝ) - (k : ℝ) + 1) ^ k / (Nat.factorial k : ℝ)
        ≤ (Nat.choose n k : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k), ← hcast2]
      exact hlb
    have hC2 : (((n : ℝ) + 1) / 2) ^ k * (1 / 5 : ℝ) ^ k / (Nat.factorial k : ℝ)
        ≤ (Nat.choose n k : ℝ) * (1 / 5 : ℝ) ^ k := by
      have hhalfpow : (((n : ℝ) + 1) / 2) ^ k
          ≤ ((n : ℝ) - (k : ℝ) + 1) ^ k :=
        pow_le_pow_left₀ (by positivity) hhalf k
      have hpos5 : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ k / (Nat.factorial k : ℝ) := by positivity
      calc (((n : ℝ) + 1) / 2) ^ k * (1 / 5 : ℝ) ^ k / (Nat.factorial k : ℝ)
          = (((n : ℝ) + 1) / 2) ^ k * ((1 / 5 : ℝ) ^ k / (Nat.factorial k : ℝ)) := by ring
        _ ≤ ((n : ℝ) - (k : ℝ) + 1) ^ k * ((1 / 5 : ℝ) ^ k / (Nat.factorial k : ℝ)) :=
            mul_le_mul_of_nonneg_right hhalfpow hpos5
        _ = (((n : ℝ) - (k : ℝ) + 1) ^ k / (Nat.factorial k : ℝ)) * (1 / 5 : ℝ) ^ k := by
            ring
        _ ≤ (Nat.choose n k : ℝ) * (1 / 5 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hC1 (by positivity)
    have h81 : c₀ * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ A
        ≤ ((6 : ℝ) / 5) ^ n := by
      have e1 : c₀ * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ A
          = c₀ * (((n : ℝ) + 1) ^ k) := by
        rw [hk, pow_succ']; ring
      rw [e1, hc₀]
      calc (1 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ k / (Nat.factorial k : ℝ) * (((n : ℝ) + 1) ^ k)
          = (((n : ℝ) + 1) / 2) ^ k * (1 / 5 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
            simp only [div_pow, one_pow]; ring
        _ ≤ (Nat.choose n k : ℝ) * (1 / 5 : ℝ) ^ k := hC2
        _ ≤ ((6 : ℝ) / 5) ^ n := hterm'
    rwa [le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ A)]
  · apply Filter.Tendsto.const_mul_atTop hc₀pos
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

/-- Exponential lower bound on the diagonal: assuming the total
word count `hsum` and the prepend-1 injection input `hM`,
`fmax(2D+1+D/4, D+1+D/4) >= (6/5)^{D/4}` for `D >= 12`. -/
theorem fmax_exp_lower {N : ℕ → ℕ → ℕ → ℕ}
    (hsum : ∀ s D : ℕ, 2 ≤ D → D ≤ s →
      (∑ z ∈ Finset.range (3 ^ D), N s D z) = Nat.choose (s - 1) (D - 1))
    (hM : ∀ s D : ℕ, 2 ≤ D → D ≤ s → ∃ φ : ℕ → ℕ,
      (∀ z' : ℕ, z' < 3 ^ D → φ z' < 3 ^ (D + 1)) ∧
        ∀ z' : ℕ, z' < 3 ^ D → N s D z' ≤ N (s + 1) (D + 1) (φ z'))
    {D : ℕ} (hD : 12 ≤ D) :
    ((6 : ℝ) / 5) ^ (D / 4)
      ≤ fmax N (2 * D + 1 + D / 4) (D + 1 + D / 4) := by
  have hex : ∀ j : ℕ, ∃ φ : ℕ → ℕ,
      (∀ z' : ℕ, z' < 3 ^ (D + 1 + j) → φ z' < 3 ^ (D + 1 + j + 1)) ∧
        ∀ z' : ℕ, z' < 3 ^ (D + 1 + j) →
          N (2 * D + 1 + j) (D + 1 + j) z'
            ≤ N (2 * D + 1 + j + 1) (D + 1 + j + 1) (φ z') :=
    fun j => hM (2 * D + 1 + j) (D + 1 + j) (by omega) (by omega)
  choose φ hφs using hex
  have hφexp : ∀ j z' : ℕ, z' < 3 ^ (D + 1 + j) → φ j z' < 3 ^ (D + 2 + j) := by
    intro j z' hz'
    have hres := (hφs j).1 z' hz'
    have e : D + 1 + j + 1 = D + 2 + j := by omega
    rw [e] at hres
    exact hres
  have hcountexp : ∀ j z' : ℕ, z' < 3 ^ (D + 1 + j) →
      N (2 * D + 1 + j) (D + 1 + j) z'
        ≤ N (2 * D + 2 + j) (D + 2 + j) (φ j z') := by
    intro j z' hz'
    have hres := (hφs j).2 z' hz'
    have e1 : 2 * D + 1 + j + 1 = 2 * D + 2 + j := by omega
    have e2 : D + 1 + j + 1 = D + 2 + j := by omega
    rw [e1, e2] at hres
    exact hres
  have hiter := fmax_iterate (n := 2 * D) (d := D) (by omega) φ hφexp
    hcountexp (D / 4)
  have hone : (1 : ℝ) ≤ fmax N (2 * D + 1) (D + 1) :=
    one_le_fmax (s := 2 * D + 1) (D := D + 1) hsum (by omega) (by omega)
  have hprod : ((6 : ℝ) / 5) ^ (D / 4)
      ≤ ∏ j ∈ Finset.range (D / 4),
          (3 * (((D + 1 + j : ℕ)) : ℝ) / (((2 * D + 1 + j : ℕ)) : ℝ)) := by
    have hprod_ind : ∀ m : ℕ, m ≤ D / 4 →
        (∏ _j ∈ Finset.range m, (6 / 5 : ℝ))
          ≤ ∏ j ∈ Finset.range m,
              (3 * (((D + 1 + j : ℕ)) : ℝ) / (((2 * D + 1 + j : ℕ)) : ℝ)) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        have hm' : m ≤ D / 4 := by omega
        have hlt : m < D / 4 := by omega
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hfac : (6 : ℝ) / 5
            ≤ 3 * (((D + 1 + m : ℕ)) : ℝ) / (((2 * D + 1 + m : ℕ)) : ℝ) :=
          factor_ge hD m hlt
        exact mul_le_mul (ih hm') hfac (by norm_num)
          (Finset.prod_nonneg (fun j _ => by positivity))
    have hprodm := hprod_ind (D / 4) le_rfl
    rwa [Finset.prod_const, Finset.card_range] at hprodm
  calc ((6 : ℝ) / 5) ^ (D / 4)
      = ((6 : ℝ) / 5) ^ (D / 4) * 1 := by ring
    _ ≤ (∏ j ∈ Finset.range (D / 4),
          (3 * (((D + 1 + j : ℕ)) : ℝ) / (((2 * D + 1 + j : ℕ)) : ℝ)))
        * fmax N (2 * D + 1) (D + 1) :=
      mul_le_mul_of_nonneg hprod hone (by norm_num) (by positivity)
    _ ≤ fmax N (2 * D + 1 + D / 4) (D + 1 + D / 4) := hiter

/-- Polynomial refutation: under the same two inputs, no bound
`fmax(2D+1+D/4, D+1+D/4) <= C (2D+1+D/4)^A` holds for all `D`.
This kills polynomial H_dens over all residues. -/
theorem no_polynomial_bound {N : ℕ → ℕ → ℕ → ℕ}
    (hsum : ∀ s D : ℕ, 2 ≤ D → D ≤ s →
      (∑ z ∈ Finset.range (3 ^ D), N s D z) = Nat.choose (s - 1) (D - 1))
    (hM : ∀ s D : ℕ, 2 ≤ D → D ≤ s → ∃ φ : ℕ → ℕ,
      (∀ z' : ℕ, z' < 3 ^ D → φ z' < 3 ^ (D + 1)) ∧
        ∀ z' : ℕ, z' < 3 ^ D → N s D z' ≤ N (s + 1) (D + 1) (φ z')) :
    ¬ ∃ C : ℝ, ∃ A : ℕ, ∀ D : ℕ,
      fmax N (2 * D + 1 + D / 4) (D + 1 + D / 4)
        ≤ C * (((2 * D + 1 + D / 4 : ℕ)) : ℝ) ^ A := by
  rintro ⟨C, A, hbound⟩
  have htend : Tendsto
      (fun m : ℕ => ((6 : ℝ) / 5) ^ m / ((9 * m + 1 : ℕ) : ℝ) ^ A)
      atTop atTop := by
    refine tendsto_atTop_mono' (f₁ := fun m : ℕ => (1 / (9 : ℝ) ^ A) * (((6 : ℝ) / 5) ^ m / ((m : ℝ) + 1) ^ A)) atTop ?_ ?_
    · filter_upwards with m
      have hbase : ((9 * m + 1 : ℕ) : ℝ) ≤ 9 * ((m : ℝ) + 1) := by
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
        linarith
      have hpow : ((9 * m + 1 : ℕ) : ℝ) ^ A ≤ (9 : ℝ) ^ A * ((m : ℝ) + 1) ^ A := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hbase A
      have heq : (1 / (9 : ℝ) ^ A)
            * (((6 : ℝ) / 5) ^ m / ((m : ℝ) + 1) ^ A)
          = ((6 : ℝ) / 5) ^ m / ((9 : ℝ) ^ A * ((m : ℝ) + 1) ^ A) := by
        have h9 : ((9 : ℝ) ^ A) ≠ 0 := by positivity
        have hm1 : (((m : ℝ) + 1) ^ A) ≠ 0 := by positivity
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_left (by positivity)
        (pow_pos (by exact_mod_cast (by omega : 0 < 9 * m + 1)) A) hpow
    · apply Filter.Tendsto.const_mul_atTop (by positivity)
      exact exp_tendsto_atTop_div_pow A
  have hev : ∀ᶠ m : ℕ in atTop,
      ((6 : ℝ) / 5) ^ m / ((9 * m + 1 : ℕ) : ℝ) ^ A ≤ C := by
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hD : 12 ≤ 4 * m := by omega
    have hdiv : (4 * m) / 4 = m := by omega
    have hexp := fmax_exp_lower hsum hM hD
    rw [hdiv] at hexp
    have hpoly := hbound (4 * m)
    rw [hdiv] at hpoly
    have e1 : 2 * (4 * m) + 1 + m = 9 * m + 1 := by ring
    rw [e1] at hexp hpoly
    rw [div_le_iff₀ (pow_pos (by exact_mod_cast (by omega : 0 < 9 * m + 1)) A)]
    exact hexp.trans hpoly
  obtain ⟨m, hm1, hm2⟩ := ((htend.eventually_ge_atTop (C + 1)).and hev).exists
  linarith

/-- The (a*) conditional bound at a slice: from the slice bound
`U <= C m j^A` (the (a*) input, still open) and `m <= j^2`,
`min(U,V) <= C j^{A+2} + C j^A j^{7/3} Ntot/sqrt(Z)`. The `V`
slice majorization is not needed since `min(U,V) <= U`. -/
theorem astar_min_bound {U V C Z Ntot j m : ℝ} {A : ℕ}
    (hC : 0 ≤ C) (hZ : 0 < Z) (hj : 0 ≤ j) (hN : 0 ≤ Ntot)
    (hmj : m ≤ j ^ 2) (hU : U ≤ C * m * j ^ A) :
    min U V ≤ C * j ^ (A + 2)
      + C * j ^ A * j ^ (7 : ℝ) * Ntot / Real.sqrt Z := by
  have hsqrt : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZ
  have hjA : 0 ≤ j ^ A := pow_nonneg hj A
  have hmain : U ≤ C * j ^ (A + 2) := by
    rw [pow_add]
    calc U ≤ C * m * j ^ A := hU
      _ ≤ C * j ^ 2 * j ^ A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmj hC) hjA
      _ = C * (j ^ A * j ^ 2) := by ring
  have hextra : 0 ≤ C * j ^ A * j ^ (7 : ℝ) * Ntot / Real.sqrt Z := by
    apply div_nonneg _ hsqrt.le
    exact mul_nonneg (mul_nonneg (mul_nonneg hC hjA)
      (Real.rpow_nonneg hj 7)) hN
  calc min U V ≤ U := min_le_left _ _
    _ ≤ C * j ^ (A + 2) := hmain
    _ ≤ C * j ^ (A + 2) + C * j ^ A * j ^ (7 : ℝ) * Ntot / Real.sqrt Z :=
      le_add_of_nonneg_right hextra

end CollatzConjecture.HDensRefutationConditional
