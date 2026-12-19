import Mathlib

/-!
# H_dens conditional bound and averaged decay (conditional)

Source part lean-387effed31a2; definitions from notes n-a3364890cb
and n-925a6548a4 (divergence-basins route, two branches A).

Setup of the notes: `T` is the shortcut map, `N = 2^j`, the two
starting progressions are `p(q) = 10021 + 13122 q` and
`4 p(q') + 1` below `N`, and for an odd surviving minimum `m`
(with `b = (2^e m - 1)/3`, `c = 4b + 1`) the counts
`U_j(m,e)` and `V_j(m,e+2)` count starts whose first arrival at
`m` is at a shortcut time `4.8j < t <= 4.84j`, all earlier values
strictly above `m`.  The orbit maximum is
`Z_j(m) = max_{0<=tau<=5j} T^tau m`.  For inverse odd-gap words
the count `N(s,D,z)` is the number of words of total gap `s`
and length `D` with residue `z mod 3^D`, with average
`binom(s-1,D-1)/3^D` over residues.

This file formalizes the provable algebraic core of
n-925a6548a4 sections 2 and 3, with the word-level inputs as
explicit hypotheses (none is asserted):

* `hHdens`: hypothesis H_dens(K,j) of n-925a6548a4 section 1,
  at the target residue `zr` (the reduction of `Z_j(m)`):
  `Nword s D zr <= K * binom(s-1,D-1)/3^D` for `s,D <= 10j`.
  H_dens at orbit-maximum targets is OPEN; the all-residue
  polynomial version is false (n-32eb80e0d9), so it is kept as
  a hypothesis throughout.
* `hconv`: the product-identity/harmonic conversion of
  section 2 for slice parameters, in divided form
  `2^s/3^D <= C * j * (N/Z)`: this packages
  `2^s = (n/z) prod (3+1/x_i)`, `n <= N`, distinctness of the
  `x_i`, and the harmonic bound `sum 1/x_i <= log j + O(1)`,
  with `C` absorbing the exponential of the `O(1)`.
* `hslice`, `hU`: distinct slice starts give distinct inverse
  words to the earliest maximum, and the slices partition
  the `U` count (section 2).
* `hcard`: the number of slices is at most `j*j` (the arrival
  window `(4.8j,4.84j]` times the odd-step range).

Proved here: `binom(a,b) <= 2^a`; the needed `2^(s-1) <= 2^s`;
the conditional bound
`min(U,V) <= C * K * j^3 * N / Z` and its `N/m` form for
`m <= Z`; the progression count `q <= N/13122` for starts
`p(q) < N`, hence a finite set of such starts has cardinal
`<= N/13122 + 1`; and the unconditional averaged decay
`sum min(U,V) <= N/13122 + 1` from the partition hypothesis
`sum U <= (number of progression starts)` (section 3 of
n-925a6548a4).  The bounded-orbit case `Z_j(m) < j^{A+4}` of
section 5 remains open and is not addressed here.  No
Collatz conclusion is claimed.
-/

namespace CollatzConjecture.HDensConditionalBound

/-- Binomial coefficients are at most the full row sum `2^a`,
by induction on `a` using Pascal's rule. -/
theorem choose_le_two_pow (a b : ℕ) : Nat.choose a b ≤ 2 ^ a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      have h0 : Nat.choose 0 (b + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [h0]
      simp
  | succ a ih =>
    cases b with
    | zero =>
      rw [Nat.choose_zero_right]
      have hpos : 0 < 2 ^ (a + 1) := pow_pos (by norm_num) _
      omega
    | succ b =>
      rw [Nat.choose_succ_succ]
      have h1 := ih b
      have h2 := ih b.succ
      have hpow : (2 : ℕ) ^ (a + 1) = 2 ^ a + 2 ^ a := by
        rw [pow_succ]
        ring
      omega

/-- `2^(s-1) <= 2^s` over the reals. -/
theorem two_pow_pred_le (s : ℕ) : (2 : ℝ) ^ (s - 1) ≤ (2 : ℝ) ^ s := by
  cases s with
  | zero => simp
  | succ s' =>
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ s' := by positivity
    simp only [Nat.add_sub_cancel, pow_succ]
    linarith

/-- A start `p(q) = 10021 + 13122 q` below `Nn` has
`q <= Nn / 13122` over the reals. -/
theorem progression_starts_le (q Nn : ℕ) (hq : 10021 + 13122 * q < Nn) :
    (q : ℝ) ≤ (Nn : ℝ) / 13122 := by
  have h1 : ((10021 + 13122 * q : ℕ) : ℝ) < (Nn : ℝ) := by
    exact_mod_cast hq
  push_cast at h1
  linarith

/-- A finite set of naturals all at most `X` (real) has
cardinal at most `X + 1`. -/
theorem card_le_of_forall_le {Q : Finset ℕ} {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ q ∈ Q, (q : ℝ) ≤ X) : (Q.card : ℝ) ≤ X + 1 := by
  have hsub : Q ⊆ Finset.range (Nat.floor X + 1) := by
    intro q hq
    rw [Finset.mem_range]
    have hle : q ≤ Nat.floor X := Nat.le_floor (h q hq)
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hfloor : ((Nat.floor X : ℕ) : ℝ) ≤ X := Nat.floor_le hX
  have hcardR : (Q.card : ℝ) ≤ ((Nat.floor X + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  push_cast at hcardR
  linarith

/-- Conditional bound (1) of n-925a6548a4 section 2, in the
`j^3 * N / Z` form: under H_dens (`hHdens`), the slice
conversion (`hconv`), the distinct-words slice bound
(`hslice`), the slice partition of `U` (`hU`), and at most
`j*j` slices (`hcard`), the smaller paired-branch count
satisfies `min(U,V) <= C * K * j^3 * N / Z`.  Here `Z` is
`Z_j(m)` as a real, `N` is `2^j` as a real, `zr` is the
target residue, and `Nword` is the word count `N(s,D,z)`. -/
theorem hdens_min_bound {Nword : ℕ → ℕ → ℕ → ℕ} {j : ℕ}
    {K C N Z : ℝ} {ι : Type*} {slices : Finset ι} {slice : ι → ℝ}
    {sv dv : ι → ℕ} {zr : ℕ} {U V : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hN : 0 ≤ N) (hZ : 0 < Z)
    (hU : U ≤ ∑ i ∈ slices, slice i)
    (hslice : ∀ i ∈ slices, slice i ≤ (Nword (sv i) (dv i) zr : ℝ))
    (hsb : ∀ i ∈ slices, sv i ≤ 10 * j ∧ dv i ≤ 10 * j)
    (hHdens : ∀ s D : ℕ, s ≤ 10 * j → D ≤ 10 * j →
      (Nword s D zr : ℝ)
        ≤ K * (Nat.choose (s - 1) (D - 1) : ℝ) / (3 : ℝ) ^ D)
    (hconv : ∀ i ∈ slices,
      (2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i) ≤ C * (j : ℝ) * (N / Z))
    (hcard : slices.card ≤ j * j) :
    min U V ≤ C * K * (j : ℝ) ^ 3 * N / Z := by
  have hper : ∀ i ∈ slices, slice i ≤ C * K * (j : ℝ) * (N / Z) := by
    intro i hi
    have hb := hsb i hi
    have hbinom : (Nat.choose (sv i - 1) (dv i - 1) : ℝ)
        ≤ (2 : ℝ) ^ (sv i) := by
      have h1 : (Nat.choose (sv i - 1) (dv i - 1) : ℝ)
          ≤ (2 : ℝ) ^ (sv i - 1) := by
        exact_mod_cast choose_le_two_pow (sv i - 1) (dv i - 1)
      exact h1.trans (two_pow_pred_le (sv i))
    have hle3 : K * (Nat.choose (sv i - 1) (dv i - 1) : ℝ)
          / (3 : ℝ) ^ (dv i)
        ≤ K * ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) := by
      have hsquare := mul_le_mul_of_nonneg_left hbinom hK
      have hmul := mul_le_mul_of_nonneg_right hsquare
        (inv_nonneg.mpr (pow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (dv i)))
      have heq1 : K * (Nat.choose (sv i - 1) (dv i - 1) : ℝ)
            / (3 : ℝ) ^ (dv i)
          = (K * (Nat.choose (sv i - 1) (dv i - 1) : ℝ))
            * ((3 : ℝ) ^ (dv i))⁻¹ := by
        rw [div_eq_mul_inv]
      have heq2 : K * ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i))
          = (K * (2 : ℝ) ^ (sv i)) * ((3 : ℝ) ^ (dv i))⁻¹ := by
        rw [div_eq_mul_inv]
        ring
      rw [heq1, heq2]
      exact hmul
    calc slice i ≤ (Nword (sv i) (dv i) zr : ℝ) := hslice i hi
      _ ≤ K * (Nat.choose (sv i - 1) (dv i - 1) : ℝ)
            / (3 : ℝ) ^ (dv i) := hHdens _ _ hb.1 hb.2
      _ ≤ K * ((2 : ℝ) ^ (sv i) / (3 : ℝ) ^ (dv i)) := hle3
      _ ≤ K * (C * (j : ℝ) * (N / Z)) :=
        mul_le_mul_of_nonneg_left (hconv i hi) hK
      _ = C * K * (j : ℝ) * (N / Z) := by ring
  have hNZ : 0 ≤ N / Z := div_nonneg hN hZ.le
  have hnonneg : 0 ≤ C * K * (j : ℝ) * (N / Z) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hK) (Nat.cast_nonneg j)) hNZ
  have hcardR : (slices.card : ℝ) ≤ (j : ℝ) ^ 2 := by
    have h1 : (slices.card : ℝ) ≤ ((j * j : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have h2 : ((j * j : ℕ) : ℝ) = (j : ℝ) ^ 2 := by
      push_cast
      ring
    rwa [h2] at h1
  have hsum : (∑ i ∈ slices, slice i)
      ≤ (slices.card : ℝ) * (C * K * (j : ℝ) * (N / Z)) := by
    calc (∑ i ∈ slices, slice i)
        ≤ ∑ _i ∈ slices, C * K * (j : ℝ) * (N / Z) :=
          Finset.sum_le_sum (fun i hi => hper i hi)
      _ = (slices.card : ℝ) * (C * K * (j : ℝ) * (N / Z)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc min U V ≤ U := min_le_left _ _
    _ ≤ ∑ i ∈ slices, slice i := hU
    _ ≤ (slices.card : ℝ) * (C * K * (j : ℝ) * (N / Z)) := hsum
    _ ≤ (j : ℝ) ^ 2 * (C * K * (j : ℝ) * (N / Z)) :=
      mul_le_mul_of_nonneg_right hcardR hnonneg
    _ = C * K * (j : ℝ) ^ 3 * N / Z := by ring

/-- The `N / m` form with `m <= Z`: from the `N / Z` bound to
the `N / m` bound of n-925a6548a4 section 2. -/
theorem min_bound_m_of_Z {U V C K jR N Z m : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hjR : 0 ≤ jR) (hN : 0 ≤ N)
    (hm : 0 < m) (hmZ : m ≤ Z)
    (hmain : min U V ≤ C * K * jR ^ 3 * N / Z) :
    min U V ≤ C * K * jR ^ 3 * N / m := by
  have hdiv : N / Z ≤ N / m := div_le_div_of_nonneg_left hN hm hmZ
  have hnonneg : 0 ≤ C * K * jR ^ 3 :=
    mul_nonneg (mul_nonneg hC hK) (pow_nonneg hjR 3)
  calc min U V ≤ C * K * jR ^ 3 * N / Z := hmain
    _ = (C * K * jR ^ 3) * (N / Z) := by ring
    _ ≤ (C * K * jR ^ 3) * (N / m) :=
      mul_le_mul_of_nonneg_left hdiv hnonneg
    _ = C * K * jR ^ 3 * N / m := by ring

/-- Unconditional averaged decay (2) of n-925a6548a4
section 3: if the `U` counts over cells `(m,e)` are bounded
by the number of progression starts `p(q) < Nn` (`hpart`,
the unique-first-entrance partition input), then
`sum min(U,V) <= Nn / 13122 + 1`, with `Nn = 2^j`. -/
theorem averaged_decay {ι : Type*} {cells : Finset ι} {U V : ι → ℝ}
    {Q : Finset ℕ} {Nn : ℕ}
    (hpart : ∑ i ∈ cells, U i ≤ (Q.card : ℝ))
    (hQ : ∀ q ∈ Q, 10021 + 13122 * q < Nn) :
    ∑ i ∈ cells, min (U i) (V i) ≤ (Nn : ℝ) / 13122 + 1 := by
  have hcardQ : (Q.card : ℝ) ≤ (Nn : ℝ) / 13122 + 1 := by
    apply card_le_of_forall_le
    · positivity
    · intro q hq
      exact progression_starts_le q Nn (hQ q hq)
  calc (∑ i ∈ cells, min (U i) (V i))
      ≤ ∑ i ∈ cells, U i :=
        Finset.sum_le_sum (fun i _ => min_le_left _ _)
    _ ≤ (Q.card : ℝ) := hpart
    _ ≤ (Nn : ℝ) / 13122 + 1 := hcardQ

end CollatzConjecture.HDensConditionalBound
