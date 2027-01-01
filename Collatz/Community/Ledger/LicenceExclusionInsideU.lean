import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# (a)-(c) exclusion inside the present licensed set `U` (abstract core)

Formalizes jackrichardson's note `n-242acd09b4`, as corrected by
`n-18cf260975`, abstractly.  This is verification/formalization of that
argument, not a new mechanism, and it discharges neither row-314
callback.  Per the correction, integer ball centres exist; the retracted
small-denominator approximation claim is *not* formalized.  The valid
obstructions are:

* (a) measure: a ball contained in `U = ⋃ⱼ ball(rⱼ, lⱼ)`,
  `lⱼ = L + 2Pj`, has precision at least `L`, since
  `μ(U) ≤ 3⁻ᴸ/(1-3⁻²ᴾ) < 3⁻⁽ᴸ⁻¹⁾`; and a family of sub-balls of `U`
  covering a ball `B_d` forces `μ(U ∩ B_d) = μ(B_d)`, so overlapping /
  non-isometric balls cannot beat measure (c).
* (b) the closed-form centre `F(j) = (A·2^(aⱼ-200)-1)/(3^156·2^(aⱼ-200))`
  with `A = 7·2^199 - 3^130·2416530168453` odd has denominator divisible
  by the full `2^(aⱼ-200)` in lowest terms (odd numerator).
* (c) sigma irrationality core: `γ^σ = K` with `γ = 2⁻ᴾ` and `K` an odd
  integer, `|K| > 1`, has no rational `σ = p/q`: raising to `q` would
  give `2^(-Pp) = K^q`, impossible by size (`p ≥ 0`) or parity (`p < 0`).

Connection to Collatz: with `U` the present licensed set for the
adjacent-licence coupling (RC) and `Q h` read as `Q (82 + 288 * h)` at
`Row314ResidualBuyerRank.rank`, this excludes small-precision,
small-denominator-closed-form, and overlapping-ball bypasses of (RC)
inside `U`, isolating direct `Q(B)` input or a genuinely new licensed
set with its own transfer theorem.  Remaining explicit links:
identification of `μ`/balls/`U` with the actual 3-adic licence family
(Haar measure, centres `rⱼ = F(j) + 3^(lⱼ-23)·unit`, `aⱼ = a₀ + Pj`),
the equation `γ^σ = 1 - M·2^(a₀-200)` for the actual `σ`, (RC) itself,
direct `Q(B)` or a new licensed set with transfer, and both callbacks.
Neither callback is discharged and Collatz is not proved.
-/

namespace LicenceExclusionInsideU

/-- The measure bound is strictly below the next coarser ball measure. -/
theorem measure_bound_lt {L P : ℕ} (hL : 1 ≤ L) (hP : 1 ≤ P) :
    (3 : ℝ) ^ (-(L : ℤ)) / (1 - (3 : ℝ) ^ (-(2 * P : ℤ)))
      < (3 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) := by
  set x : ℝ := (3 : ℝ) ^ (-(2 * P : ℤ)) with hx
  have hxpos : 0 < x := zpow_pos (by norm_num) _
  have hxle : x ≤ 1 / 9 := by
    rw [hx, zpow_neg, show (2 * (P : ℤ)) = ((2 * P : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ) < (3:ℝ) ^ (2 * P))]
    have h9 : (9 : ℝ) ≤ (3 : ℝ) ^ (2 * P) := by
      calc (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
      _ ≤ (3 : ℝ) ^ (2 * P) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hRHS : (3 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) = 3 * (3 : ℝ) ^ (-(L : ℤ)) := by
    have : -((L - 1 : ℕ) : ℤ) = -(L : ℤ) + 1 := by
      rw [Nat.cast_sub hL]; simp; ring
    rw [this, zpow_add₀ (by norm_num : (3:ℝ) ≠ 0), zpow_one]; ring
  rw [hRHS, div_lt_iff₀ (by linarith : (0:ℝ) < 1 - x)]
  have hpos : 0 < (3 : ℝ) ^ (-(L : ℤ)) := zpow_pos (by norm_num) _
  nlinarith [hxle, hpos]

/-- Finite partial sums of ball measures are below the same bound. -/
theorem sum_ball_measure_le {L P N : ℕ} (hP : 1 ≤ P) :
    ∑ j ∈ Finset.range N, (3 : ℝ) ^ (-((L + 2 * P * j : ℕ) : ℤ))
      ≤ (3 : ℝ) ^ (-(L : ℤ)) / (1 - (3 : ℝ) ^ (-(2 * P : ℤ))) := by
  set x : ℝ := (3 : ℝ) ^ (-(2 * P : ℤ)) with hx
  have hxpos : 0 < x := zpow_pos (by norm_num) _
  have hxlt : x < 1 := by
    rw [hx]
    apply zpow_lt_one_of_neg₀ (by norm_num) (by
      have : (0:ℤ) < 2 * P := by exact_mod_cast (by omega : 0 < 2 * P)
      omega)
  have hterm : ∀ j : ℕ, (3 : ℝ) ^ (-((L + 2 * P * j : ℕ) : ℤ))
      = (3 : ℝ) ^ (-(L : ℤ)) * x ^ j := by
    intro j
    rw [hx, ← zpow_natCast, ← zpow_mul]
    rw [← zpow_add₀ (by norm_num : (3:ℝ) ≠ 0)]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum,
    geom_sum_eq (ne_of_lt hxlt) N]
  have hpos : 0 < (3 : ℝ) ^ (-(L : ℤ)) := zpow_pos (by norm_num) _
  have h1x : (0:ℝ) < 1 - x := by linarith
  rw [le_div_iff₀ h1x]
  have hgeom : (x ^ N - 1) / (x - 1) * (1 - x) = 1 - x ^ N := by
    have hx1 : x - 1 ≠ 0 := by linarith
    field_simp
    ring
  calc (3 : ℝ) ^ (-(L : ℤ)) * ((x ^ N - 1) / (x - 1)) * (1 - x)
      = (3 : ℝ) ^ (-(L : ℤ)) * (1 - x ^ N) := by
        rw [mul_assoc, hgeom]
    _ ≤ (3 : ℝ) ^ (-(L : ℤ)) := by
        have : (0:ℝ) ≤ x ^ N := pow_nonneg hxpos.le N
        nlinarith

/-- (a) Any ball contained in `U` has precision at least `L`, given the
measure bound for `U` and monotonicity of `μ`. -/
theorem precision_ge_of_subset {α : Type*} {μ : Set α → ℝ}
    (hmono : ∀ s t : Set α, s ⊆ t → μ s ≤ μ t)
    {U B' : Set α} {L P L' : ℕ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hμU : μ U ≤ (3 : ℝ) ^ (-(L : ℤ)) / (1 - (3 : ℝ) ^ (-(2 * P : ℤ))))
    (hsub : B' ⊆ U) (hball : μ B' = (3 : ℝ) ^ (-(L' : ℤ))) :
    L ≤ L' := by
  by_contra h
  push Not at h
  have hle : (3 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) ≤ (3 : ℝ) ^ (-(L' : ℤ)) := by
    apply zpow_le_zpow_right₀ (by norm_num)
    have : L' ≤ L - 1 := by omega
    have hcast : (L' : ℤ) ≤ ((L - 1 : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have h1 : μ B' ≤ μ U := hmono B' U hsub
  have h2 := measure_bound_lt hL hP
  rw [hball] at h1
  linarith

/-- (c) A family of sub-balls of `U` covering `B_d` forces
`μ(U ∩ B_d) = μ(B_d)`: overlapping balls cannot beat measure. -/
theorem measure_inter_eq_of_cover {α ι : Type*} {μ : Set α → ℝ}
    {U Bd : Set α} {B : ι → Set α} (hsub : ∀ i, B i ⊆ U)
    (hcover : Bd ⊆ ⋃ i, B i) : μ (U ∩ Bd) = μ Bd := by
  have hBdU : Bd ⊆ U := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hy)
    exact hsub i hi
  rw [Set.inter_eq_right.mpr hBdU]

/-- Contrapositive form: if `μ(U ∩ B_d) < μ(B_d)`, no family of
sub-balls of `U` covers `B_d`. -/
theorem no_cover_of_measure_lt {α ι : Type*} {μ : Set α → ℝ}
    {U Bd : Set α} {B : ι → Set α} (hsub : ∀ i, B i ⊆ U)
    (hlt : μ (U ∩ Bd) < μ Bd) : ¬ Bd ⊆ ⋃ i, B i := by
  intro hcover
  rw [measure_inter_eq_of_cover (μ := μ) hsub hcover] at hlt
  exact lt_irrefl _ hlt

/-- The constant `A` of the closed form is odd. -/
theorem A_odd : Odd (7 * 2 ^ 199 - 3 ^ 130 * 2416530168453 : ℤ) := by
  apply Even.sub_odd
  · exact Even.mul_left (by decide : Even (2 ^ 199 : ℤ)) 7
  · exact Odd.mul (Odd.pow (by decide : Odd (3 : ℤ))) (by decide)

/-- `A ≡ 2 (mod 3)`, as used for `M ≡ 1 (mod 3)`. -/
theorem A_mod_three :
    (7 * 2 ^ 199 - 3 ^ 130 * 2416530168453 : ℤ) % 3 = 2 := by
  norm_num [Int.sub_emod, Int.mul_emod]

/-- The numerator `A·2^e - 1` is odd for `e ≥ 1` when `A` is odd. -/
theorem numerator_odd {A : ℤ} (_hA : Odd A) {e : ℕ} (he : 1 ≤ e) :
    Odd (A * 2 ^ e - 1) := by
  apply Even.sub_odd _ (by decide : Odd (1 : ℤ))
  obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [hk, pow_succ]
  exact Even.mul_left (even_two.mul_left _) _

/-- The closed-form centre with exponent `e = aⱼ - 200`. -/
def F (A : ℤ) (e : ℕ) : ℚ :=
  ((A * 2 ^ e - 1 : ℤ) : ℚ) / ((3 ^ 156 * 2 ^ e : ℕ) : ℚ)

/-- (b) In lowest terms, the denominator of `F A e` is divisible by the
full `2^e`: no factor of 2 cancels against the odd numerator. -/
theorem two_pow_dvd_den {A : ℤ} (hA : Odd A) {e : ℕ} (he : 1 ≤ e) :
    2 ^ e ∣ (F A e).den := by
  set q : ℚ := F A e with hq
  have hD : ((3 ^ 156 * 2 ^ e : ℕ) : ℚ) ≠ 0 := by positivity
  have hden : ((q.den : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast q.den_ne_zero
  have heq : (q.num : ℚ) * ((3 ^ 156 * 2 ^ e : ℕ) : ℚ)
      = ((A * 2 ^ e - 1 : ℤ) : ℚ) * (q.den : ℚ) := by
    have h := q.num_div_den
    rw [hq, F] at h
    exact (div_eq_div_iff hden hD).mp h
  have heqZ : q.num * (3 ^ 156 * 2 ^ e : ℤ)
      = (A * 2 ^ e - 1) * (q.den : ℤ) := by
    exact_mod_cast heq
  have hdvd : (2 ^ e : ℤ) ∣ (A * 2 ^ e - 1) * (q.den : ℤ) := by
    refine ⟨q.num * 3 ^ 156, ?_⟩
    rw [← heqZ]
    ring
  have hdvdN : 2 ^ e ∣ (A * 2 ^ e - 1).natAbs * q.den := by
    have hdvd' : ((2 ^ e : ℕ) : ℤ) ∣ (q.den : ℤ) * (A * 2 ^ e - 1) := by
      rw [mul_comm] at hdvd
      exact hdvd
    have h := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd')
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at h
    exact h
  have hcop : Nat.Coprime (2 ^ e) (A * 2 ^ e - 1).natAbs := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]
    have hodd := numerator_odd hA he
    rwa [← Int.natAbs_odd] at hodd
  exact hcop.dvd_of_dvd_mul_left hdvdN

/-- (b) at the actual index: `e = a - 200` with `a ≥ 201`. -/
theorem two_pow_dvd_den_of_a {A : ℤ} (hA : Odd A) {a : ℕ} (ha : 201 ≤ a) :
    2 ^ (a - 200) ∣ (F A (a - 200)).den :=
  two_pow_dvd_den hA (by omega)

/-- `K = 1 - M·2^e` is an odd integer with `|K| ≥ 3` for `M ≠ 0`,
`e ≥ 2`. -/
theorem K_odd_and_abs {M : ℤ} (hM : M ≠ 0) {e : ℕ} (he : 2 ≤ e) :
    Odd (1 - M * 2 ^ e) ∧ 3 ≤ |1 - M * 2 ^ e| := by
  constructor
  · apply Odd.sub_even (by decide : Odd (1 : ℤ))
    obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [hk, pow_succ]
    exact Even.mul_left (even_two.mul_left _) _
  · have h1 : (4 : ℤ) ≤ |M * 2 ^ e| := by
      rw [abs_mul]
      have hM1 : (1 : ℤ) ≤ |M| := Int.one_le_abs hM
      have h2 : (4 : ℤ) ≤ |(2 : ℤ) ^ e| := by
        rw [abs_pow]
        simp only [abs_two]
        calc (4 : ℤ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ e := by
            apply pow_le_pow_right₀ (by norm_num) he
      nlinarith [abs_nonneg M, abs_nonneg ((2:ℤ) ^ e)]
    have h2 := abs_sub_abs_le_abs_sub (M * 2 ^ e) 1
    simp only [abs_one] at h2
    have h3 : |1 - M * 2 ^ e| = |M * 2 ^ e - 1| := by
      rw [← abs_neg]; congr 1; ring
    omega

/-- (c) Sigma irrationality core: `2^(-Pp) = K^q` is impossible for
`P ≥ 1`, `K` odd with `|K| > 1`, `q ≥ 1`.  Hence `γ^σ = K`,
`γ = 2⁻ᴾ`, has no rational solution `σ = p/q`. -/
theorem no_rational_sigma_core {P : ℕ} (hP : 1 ≤ P) {K : ℤ}
    (hKodd : Odd K) (hK : 1 < |K|) (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    (2 : ℚ) ^ (-(P : ℤ) * p) ≠ (K : ℚ) ^ q := by
  intro h
  by_cases hp : 0 ≤ p
  · -- size: LHS ≤ 1 < |K|^q = |RHS|
    have hLHS : (2 : ℚ) ^ (-(P : ℤ) * p) ≤ 1 := by
      apply zpow_le_one_of_nonpos₀ (by norm_num)
      have hP' : (0:ℤ) ≤ P := by exact_mod_cast Nat.zero_le P
      nlinarith [mul_nonneg hP' hp]
    have hRHS : (1 : ℚ) < |(K : ℚ) ^ q| := by
      rw [abs_pow]
      have hK2 : (2 : ℚ) ≤ |(K : ℚ)| := by
        have : (2 : ℤ) ≤ |K| := hK
        have hcast : ((2 : ℤ) : ℚ) ≤ ((|K| : ℤ) : ℚ) := by exact_mod_cast this
        push_cast at hcast
        exact hcast
      calc (1 : ℚ) < 2 := by norm_num
      _ = (2 : ℚ) ^ 1 := by norm_num
      _ ≤ |(K : ℚ)| ^ 1 := by
          simpa using hK2
      _ ≤ |(K : ℚ)| ^ q :=
          pow_le_pow_right₀ (by linarith) hq
    have habs : |(2 : ℚ) ^ (-(P : ℤ) * p)| = (2 : ℚ) ^ (-(P : ℤ) * p) :=
      abs_of_pos (zpow_pos (by norm_num) _)
    rw [h] at habs
    linarith
  · -- parity: LHS is an even integer power, RHS an odd integer power
    push Not at hp
    have hexp : -(P : ℤ) * p = ((P * (-p).toNat : ℕ) : ℤ) := by
      have hto : ((-p).toNat : ℤ) = -p :=
        Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ -p)
      push_cast
      rw [hto]
      ring
    rw [hexp, zpow_natCast] at h
    have hZ : ((2 ^ (P * (-p).toNat) : ℕ) : ℤ) = K ^ q := by
      have hcast : (((2 ^ (P * (-p).toNat) : ℕ) : ℤ) : ℚ)
          = ((K ^ q : ℤ) : ℚ) := by
        push_cast
        exact h
      exact_mod_cast hcast
    have heven : Even (((2 ^ (P * (-p).toNat) : ℕ) : ℤ)) := by
      rw [Int.even_natCast]
      obtain ⟨k, hk⟩ : ∃ k, P * (-p).toNat = k + 1 := by
        refine ⟨P * (-p).toNat - 1, ?_⟩
        have h1 : 1 ≤ (-p).toNat := by
          have hto : ((-p).toNat : ℤ) = -p :=
            Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ -p)
          omega
        have h2 : 1 ≤ P * (-p).toNat :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        omega
      rw [hk, pow_succ]
      exact Even.mul_left even_two _
    rw [hZ] at heven
    exact (Int.not_even_iff_odd.mpr (hKodd.pow)) heven

#print axioms measure_bound_lt
#print axioms sum_ball_measure_le
#print axioms precision_ge_of_subset
#print axioms measure_inter_eq_of_cover
#print axioms no_cover_of_measure_lt
#print axioms A_odd
#print axioms A_mod_three
#print axioms numerator_odd
#print axioms two_pow_dvd_den
#print axioms two_pow_dvd_den_of_a
#print axioms K_odd_and_abs
#print axioms no_rational_sigma_core

end LicenceExclusionInsideU
