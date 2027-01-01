import Mathlib

namespace CollatzConjecture.FullPeriodPhiMean

open Finset Complex

/-- The primitive `3^N`-th root of unity `exp(2πi / 3^N)`. -/
noncomputable def omega (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (3 ^ N : ℂ))

lemma omega_ne_zero (N : ℕ) : omega N ≠ 0 :=
  Complex.exp_ne_zero _

lemma three_pow_ne_zero_complex (N : ℕ) : (3 ^ N : ℂ) ≠ 0 := by
  norm_num

lemma omega_pow (N : ℕ) : omega N ^ (3 ^ N) = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  have hQ : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_complex N
  have : ((3 ^ N : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (3 ^ N : ℂ))
      = 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_two_pi_mul_I]

lemma omega_zpow_eq_one_iff (N : ℕ) (k : ℤ) :
    omega N ^ k = 1 ↔ ((3 ^ N : ℕ) : ℤ) ∣ k := by
  have hQ : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_complex N
  have hQℤ : ((3 ^ N : ℕ) : ℤ) ≠ 0 := by positivity
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hexp : omega N ^ k
      = Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I / (3 ^ N : ℂ))) := by
    rw [omega, ← Complex.exp_int_mul]
  rw [hexp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hcast : (k : ℂ) = (n : ℂ) * (3 ^ N : ℂ) := by
      apply mul_right_cancel₀ h2pi
      calc (k : ℂ) * (2 * Real.pi * Complex.I)
          = ((k : ℂ) * (2 * Real.pi * Complex.I / (3 ^ N : ℂ))) * (3 ^ N : ℂ) := by
            rw [mul_assoc (k : ℂ) (2 * Real.pi * Complex.I / (3 ^ N : ℂ)) (3 ^ N : ℂ), div_mul_cancel₀ _ hQ]
        _ = ((n : ℂ) * (2 * Real.pi * Complex.I)) * (3 ^ N : ℂ) := by rw [hn]
        _ = ((n : ℂ) * (3 ^ N : ℂ)) * (2 * Real.pi * Complex.I) := by ring
    have hℤ : k = n * ((3 ^ N : ℕ) : ℤ) := by exact_mod_cast hcast
    exact ⟨n, by rw [hℤ]; ring⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    have hQ' : (((3 ^ N : ℕ) : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hQℤ
    push_cast
    field_simp

lemma sum_range_pow_omega (N : ℕ) (e : ℤ) :
    (∑ m ∈ Finset.range (3 ^ N), (omega N ^ e) ^ m)
      = if ((3 ^ N : ℕ) : ℤ) ∣ e then (3 ^ N : ℂ) else 0 := by
  have hQ : (0 : ℤ) < ((3 ^ N : ℕ) : ℤ) := by positivity
  have hpow : (omega N ^ e) ^ (3 ^ N) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm e (((3 ^ N : ℕ) : ℤ)), zpow_mul,
      zpow_natCast, omega_pow, one_zpow]
  by_cases h1 : omega N ^ e = 1
  · rw [if_pos ((omega_zpow_eq_one_iff N e).mp h1)]
    simp [h1]
  · rw [if_neg (fun hd => h1 ((omega_zpow_eq_one_iff N e).mpr hd))]
    have hgeom := geom_sum_mul (omega N ^ e) (3 ^ N)
    rw [hpow] at hgeom
    have hne : omega N ^ e - 1 ≠ 0 := sub_ne_zero.mpr h1
    have h0 : (∑ i ∈ Finset.range (3 ^ N), (omega N ^ e) ^ i) * (omega N ^ e - 1) = 0 := by
      rw [hgeom]
      exact sub_self 1
    exact (mul_eq_zero.mp h0).resolve_right hne

/-- Balanced-ternary uniqueness: if `∑ j < t, ε j * 3^j = 0` with every
`ε j ∈ {-1, 0, 1}`, then every `ε j = 0`. -/
lemma eq_zero_of_sum_int_eq_zero :
    ∀ (t : ℕ) (ε : ℕ → ℤ),
      (∀ j < t, ε j = 0 ∨ ε j = 1 ∨ ε j = -1) →
      (∑ j ∈ Finset.range t, ε j * 3 ^ j) = 0 → ∀ j < t, ε j = 0 := by
  intro t
  induction t with
  | zero =>
      intro ε _ _ j hj
      exact absurd hj (Nat.not_lt_zero j)
  | succ t ih =>
      intro ε hε hsum j hj
      have hsplit : ε 0 + 3 * (∑ j ∈ Finset.range t, ε (j + 1) * 3 ^ j) = 0 := by
        have h1 := Finset.sum_range_succ' (fun j => ε j * (3 : ℤ) ^ j) t
        rw [hsum] at h1
        simp only [pow_zero, mul_one] at h1
        have h2 : (∑ j ∈ Finset.range t, ε (j + 1) * (3 : ℤ) ^ (j + 1))
            = 3 * (∑ j ∈ Finset.range t, ε (j + 1) * 3 ^ j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        omega
      have hε0 := hε 0 (Nat.succ_pos t)
      have hdvd : (3 : ℤ) ∣ ε 0 := ⟨-(∑ j ∈ Finset.range t, ε (j + 1) * 3 ^ j), by omega⟩
      have hε0z : ε 0 = 0 := by
        rcases hε0 with h | h | h <;> omega
      have htail : (∑ j ∈ Finset.range t, ε (j + 1) * 3 ^ j) = 0 := by omega
      have htailε : ∀ j < t, ε (j + 1) = 0 ∨ ε (j + 1) = 1 ∨ ε (j + 1) = -1 :=
        fun j hj => hε (j + 1) (by omega)
      cases j with
      | zero => exact hε0z
      | succ j =>
          have hj' : j < t := by omega
          have := ih (fun j => ε (j + 1)) htailε htail j hj'
          exact this

/-- `cos²(πk/3^N)` as `(1 + (ω^k + ω^{-k})/2)/2`, for `ω = exp(2πi/3^N)`. -/
lemma cos_sq_exp (N k : ℕ) :
    (((Real.cos (Real.pi * (k : ℝ) / ((3 ^ N : ℕ) : ℝ))) ^ 2 : ℝ) : ℂ)
      = (1 + (omega N ^ (k : ℤ) + omega N ^ (-(k : ℤ))) / 2) / 2 := by
  have hQℂ : ((3 ^ N : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero N (by norm_num))
  have hreal : (Real.cos (Real.pi * (k : ℝ) / ((3 ^ N : ℕ) : ℝ))) ^ 2
      = (1 + Real.cos (2 * (Real.pi * (k : ℝ) / ((3 ^ N : ℕ) : ℝ)))) / 2 := by
    have h := Real.cos_two_mul (Real.pi * (k : ℝ) / ((3 ^ N : ℕ) : ℝ))
    linarith
  set y : ℂ := ((2 * (Real.pi * (k : ℝ) / ((3 ^ N : ℕ) : ℝ)) : ℝ) : ℂ) with hy
  have e1 : Complex.exp (y * Complex.I) = omega N ^ (k : ℤ) := by
    rw [omega, ← Complex.exp_int_mul]
    congr 1
    simp only [hy]
    push_cast
    field_simp
  have e2 : Complex.exp (-y * Complex.I) = omega N ^ (-(k : ℤ)) := by
    rw [omega, ← Complex.exp_int_mul]
    congr 1
    simp only [hy]
    push_cast
    field_simp
  have hcos : ((Real.cos (2 * (Real.pi * (k : ℝ) / ((3 ^ N : ℕ) : ℝ))) : ℝ) : ℂ)
      = (omega N ^ (k : ℤ) + omega N ^ (-(k : ℤ))) / 2 := by
    have h1 := Complex.exp_mul_I y
    have h2 := Complex.exp_mul_I (-y)
    rw [Complex.cos_neg, Complex.sin_neg] at h2
    have hycos : Complex.cos y
        = ((Real.cos (2 * (Real.pi * (k : ℝ) / ((3 ^ N : ℕ) : ℝ))) : ℝ) : ℂ) := by
      rw [hy]
      exact (Complex.ofReal_cos _).symm
    have hsum : Complex.exp (y * Complex.I) + Complex.exp (-y * Complex.I)
        = 2 * Complex.cos y := by
      rw [h1, h2]
      ring
    rw [← hycos, ← e1, ← e2, hsum]
    ring
  rw [hreal]
  push_cast
  have hZ : Complex.cos (2 * ((Real.pi : ℂ) * (k : ℂ) / (3 : ℂ) ^ N))
      = ((Real.cos (2 * (Real.pi * (k : ℝ) / ((3 ^ N : ℕ) : ℝ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos]
    congr 1
    push_cast
    ring
  rw [hZ, hcos]

lemma prod_omega_zpow (N : ℕ) (A : Finset ℕ) (k : ℕ → ℤ) :
    ∏ j ∈ A, omega N ^ k j = omega N ^ (∑ j ∈ A, k j) := by
  have hfac : ∀ j ∈ A, omega N ^ k j
      = Complex.exp ((k j : ℂ) * (2 * Real.pi * Complex.I / (3 ^ N : ℂ))) := by
    intro j _
    rw [omega, ← Complex.exp_int_mul]
  rw [Finset.prod_congr rfl hfac, ← Complex.exp_sum, omega, ← Complex.exp_int_mul,
    Int.cast_sum, Finset.sum_mul]

lemma sum_exp_factor (m u : ℕ) (A : Finset ℕ) :
    (∑ j ∈ A, ((m * 3 ^ j * u : ℕ) : ℤ))
      = (m : ℤ) * (u : ℤ) * (∑ j ∈ A, (3 : ℤ) ^ j) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)

lemma abs_sum_exp_lt (N t : ℕ) (ht : t ≤ N) (A T : Finset ℕ)
    (hT : T ⊆ A) (hA : A ⊆ Finset.range t) :
    |(∑ j ∈ T, (3 : ℤ) ^ j) - (∑ j ∈ A \ T, (3 : ℤ) ^ j)|
      < ((3 ^ N : ℕ) : ℤ) := by
  have hsum_range : 2 * (∑ j ∈ Finset.range t, (3 : ℤ) ^ j) = 3 ^ t - 1 := by
    have h := geom_sum_mul (3 : ℤ) t
    have h2 : (3 : ℤ) - 1 = 2 := by norm_num
    rw [h2] at h
    linarith
  have hA_bound : (∑ j ∈ A, (3 : ℤ) ^ j) ≤ ∑ j ∈ Finset.range t, (3 : ℤ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hA (fun j _ _ => by positivity)
  have hT_bound : (∑ j ∈ T, (3 : ℤ) ^ j) ≤ ∑ j ∈ A, (3 : ℤ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hT (fun j _ _ => by positivity)
  have hAT_bound : (∑ j ∈ A \ T, (3 : ℤ) ^ j) ≤ ∑ j ∈ A, (3 : ℤ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun j _ _ => by positivity)
  have hpos : (0 : ℤ) ≤ ∑ j ∈ T, (3 : ℤ) ^ j :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have hpos2 : (0 : ℤ) ≤ ∑ j ∈ A \ T, (3 : ℤ) ^ j :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have h3t : (0 : ℤ) < 3 ^ t := by positivity
  have hpow : (3 : ℤ) ^ t ≤ ((3 ^ N : ℕ) : ℤ) := by
    have h1 : (3 : ℤ) ^ t ≤ (3 : ℤ) ^ N := pow_le_pow_right₀ (by norm_num) ht
    have h2 : ((3 ^ N : ℕ) : ℤ) = (3 : ℤ) ^ N := by norm_cast
    omega
  rw [abs_lt]
  constructor <;> linarith

lemma prod_one_add (N t m u : ℕ) :
    ∏ j ∈ Finset.range t,
        (1 + (omega N ^ ((m * 3 ^ j * u : ℕ) : ℤ)
              + omega N ^ (-((m * 3 ^ j * u : ℕ) : ℤ))) / 2)
      = ∑ S ∈ (Finset.range t).powerset,
          (1 / 2 : ℂ) ^ ((Finset.range t \ S).card) *
            ∑ T ∈ (Finset.range t \ S).powerset,
              omega N ^ ((m : ℤ) * (u : ℤ) *
                ((∑ j ∈ T, (3 : ℤ) ^ j)
                  - (∑ j ∈ (Finset.range t \ S) \ T, (3 : ℤ) ^ j))) := by
  have h1 := Finset.prod_add (fun _ : ℕ => (1 : ℂ))
    (fun j => (omega N ^ ((m * 3 ^ j * u : ℕ) : ℤ)
      + omega N ^ (-((m * 3 ^ j * u : ℕ) : ℤ))) / 2) (Finset.range t)
  rw [h1]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_const_one, one_mul]
  have h3 : (∏ j ∈ Finset.range t \ S,
        (omega N ^ ((m * 3 ^ j * u : ℕ) : ℤ)
          + omega N ^ (-((m * 3 ^ j * u : ℕ) : ℤ))))
      = ∑ T ∈ (Finset.range t \ S).powerset,
          omega N ^ ((m : ℤ) * (u : ℤ) *
            ((∑ j ∈ T, (3 : ℤ) ^ j)
              - (∑ j ∈ (Finset.range t \ S) \ T, (3 : ℤ) ^ j))) := by
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro T _
    rw [prod_omega_zpow, prod_omega_zpow, ← zpow_add₀ (omega_ne_zero N)]
    congr 1
    rw [sum_exp_factor, Finset.sum_neg_distrib, sum_exp_factor]
    ring
  have hfac : ∀ j ∈ Finset.range t \ S,
      (omega N ^ ((m * 3 ^ j * u : ℕ) : ℤ)
          + omega N ^ (-((m * 3 ^ j * u : ℕ) : ℤ))) / 2
        = (omega N ^ ((m * 3 ^ j * u : ℕ) : ℤ)
            + omega N ^ (-((m * 3 ^ j * u : ℕ) : ℤ))) * (1 / 2) := by
    intro j _
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, h3]
  ring

theorem sum_cos_sq (N t u : ℕ) (ht : t ≤ N) (hu : Nat.Coprime u (3 ^ N)) :
    ∑ m ∈ Finset.range (3 ^ N), ∏ j ∈ Finset.range t,
        (((Real.cos (Real.pi * ((m * 3 ^ j * u : ℕ) : ℝ)
          / ((3 ^ N : ℕ) : ℝ))) ^ 2 : ℝ) : ℂ)
      = ((3 ^ N : ℕ) : ℂ) / (2 : ℂ) ^ t := by
  have hvanish : ∀ (S T : Finset ℕ), S ⊆ Finset.range t
      → T ⊆ Finset.range t \ S → (S ≠ Finset.range t ∨ T ≠ ∅) →
      ¬ (((3 ^ N : ℕ) : ℤ) ∣ (u : ℤ) *
        ((∑ j ∈ T, (3 : ℤ) ^ j)
          - (∑ j ∈ (Finset.range t \ S) \ T, (3 : ℤ) ^ j))) := by
    intro S T hS hT hne hdvd
    set A := Finset.range t \ S with hAdef
    set E0 : ℤ := (∑ j ∈ T, (3 : ℤ) ^ j) - (∑ j ∈ A \ T, (3 : ℤ) ^ j) with hE0def
    have hAsub : A ⊆ Finset.range t := Finset.sdiff_subset
    have hcop : IsCoprime (((3 ^ N : ℕ) : ℤ)) (u : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hu.symm
    have hdvdE : ((3 ^ N : ℕ) : ℤ) ∣ E0 := hcop.dvd_of_dvd_mul_left hdvd
    have hbound : |E0| < ((3 ^ N : ℕ) : ℤ) := by
      have h := abs_sum_exp_lt N t ht A T hT hAsub
      rwa [← hE0def] at h
    have hE0 : E0 = 0 := by
      obtain ⟨c, hc⟩ := hdvdE
      by_contra hc0
      have hnat : E0.natAbs = (3 ^ N) * c.natAbs := by
        rw [hc]
        simp [Int.natAbs_mul]
      have hlt : E0.natAbs < 3 ^ N := by
        have h1 : ((E0.natAbs : ℕ) : ℤ) < ((3 ^ N : ℕ) : ℤ) := by
          simpa using hbound
        exact_mod_cast h1
      have hcpos : 0 < c.natAbs := by
        apply Int.natAbs_pos.mpr
        intro hcz
        apply hc0
        rw [hc, hcz]
        simp
      have hge : (3 : ℕ) ^ N ≤ (3 : ℕ) ^ N * c.natAbs := by
        nth_rewrite 1 [← mul_one ((3 : ℕ) ^ N)]
        gcongr
        exact hcpos
      omega
    set ε : ℕ → ℤ := fun j => if j ∈ T then 1 else if j ∈ A then -1 else 0 with hεdef
    have hεmem : ∀ j < t, ε j = 0 ∨ ε j = 1 ∨ ε j = -1 := by
      intro j _
      by_cases hjT : j ∈ T
      · simp [hεdef, hjT]
      · by_cases hjA : j ∈ A
        · simp [hεdef, hjT, hjA]
        · simp [hεdef, hjT, hjA]
    have hεsum : (∑ j ∈ Finset.range t, ε j * 3 ^ j) = E0 := by
      have hsub : (∑ j ∈ Finset.range t, ε j * 3 ^ j) = ∑ j ∈ A, ε j * 3 ^ j := by
        apply Eq.symm
        apply Finset.sum_subset hAsub
        intro j _ hjA
        have hjT : j ∉ T := fun hjT => hjA (hT hjT)
        simp [hεdef, hjT, hjA]
      rw [hsub, hE0def]
      have hsplit := Finset.sum_sdiff (f := fun j => ε j * (3 : ℤ) ^ j) hT
      have hTsum : ∑ j ∈ T, ε j * 3 ^ j = ∑ j ∈ T, (3 : ℤ) ^ j := by
        apply Finset.sum_congr rfl
        intro j hjT
        simp only [hεdef, if_pos hjT, one_mul]
      have hATsum : ∑ j ∈ A \ T, ε j * 3 ^ j = -∑ j ∈ A \ T, (3 : ℤ) ^ j := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_sdiff.mp hj
        simp only [hεdef, if_neg hj'.2, if_pos hj'.1, neg_mul, one_mul]
      linarith [hsplit, hTsum, hATsum]
    have hε0 : ∀ j < t, ε j = 0 :=
      eq_zero_of_sum_int_eq_zero t ε hεmem (by rw [hεsum]; exact hE0)
    have hlt_of_mem_A : ∀ j ∈ A, j < t := by
      intro j hj
      exact Finset.mem_range.mp (hAsub hj)
    have hTempty : T = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hjT
      have hjA : j ∈ A := hT hjT
      have hz := hε0 j (hlt_of_mem_A j hjA)
      simp [hεdef, hjT] at hz
    have hATempty : A \ T = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      have hj' := Finset.mem_sdiff.mp hj
      have hz := hε0 j (hlt_of_mem_A j hj'.1)
      simp [hεdef, hj'.2, hj'.1] at hz
    have hAempty : A = ∅ := by
      rw [hTempty] at hATempty
      simpa using hATempty
    have hSeq : S = Finset.range t := by
      have h1 : Finset.range t \ S = ∅ := hAempty
      have h2 : Finset.range t ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp h1
      exact Finset.Subset.antisymm hS h2
    rcases hne with h | h
    · exact h hSeq
    · exact h hTempty
  have hAfac : ∀ m : ℕ, (∏ j ∈ Finset.range t,
        (((Real.cos (Real.pi * ((m * 3 ^ j * u : ℕ) : ℝ)
          / ((3 ^ N : ℕ) : ℝ))) ^ 2 : ℝ) : ℂ))
      = (∏ j ∈ Finset.range t,
          (1 + (omega N ^ ((m * 3 ^ j * u : ℕ) : ℤ)
            + omega N ^ (-((m * 3 ^ j * u : ℕ) : ℤ))) / 2)) / (2 : ℂ) ^ t := by
    intro m
    rw [Finset.prod_congr rfl (fun j _ => cos_sq_exp N (m * 3 ^ j * u)),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  calc ∑ m ∈ Finset.range (3 ^ N), ∏ j ∈ Finset.range t,
          (((Real.cos (Real.pi * ((m * 3 ^ j * u : ℕ) : ℝ)
            / ((3 ^ N : ℕ) : ℝ))) ^ 2 : ℝ) : ℂ)
      = (∑ m ∈ Finset.range (3 ^ N), ∏ j ∈ Finset.range t,
          (1 + (omega N ^ ((m * 3 ^ j * u : ℕ) : ℤ)
            + omega N ^ (-((m * 3 ^ j * u : ℕ) : ℤ))) / 2)) / (2 : ℂ) ^ t := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun m _ => hAfac m)
    _ = (∑ m ∈ Finset.range (3 ^ N), ∑ S ∈ (Finset.range t).powerset,
          (1 / 2 : ℂ) ^ ((Finset.range t \ S).card) *
            ∑ T ∈ (Finset.range t \ S).powerset,
              omega N ^ ((m : ℤ) * (u : ℤ) *
                ((∑ j ∈ T, (3 : ℤ) ^ j)
                  - (∑ j ∈ (Finset.range t \ S) \ T, (3 : ℤ) ^ j))))
          / (2 : ℂ) ^ t := by
        congr 1
        exact Finset.sum_congr rfl (fun m _ => prod_one_add N t m u)
    _ = (∑ S ∈ (Finset.range t).powerset, (1 / 2 : ℂ) ^ ((Finset.range t \ S).card) *
          ∑ T ∈ (Finset.range t \ S).powerset,
            ∑ m ∈ Finset.range (3 ^ N),
              omega N ^ ((m : ℤ) * (u : ℤ) *
                ((∑ j ∈ T, (3 : ℤ) ^ j)
                  - (∑ j ∈ (Finset.range t \ S) \ T, (3 : ℤ) ^ j))))
          / (2 : ℂ) ^ t := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S _
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
    _ = (∑ S ∈ (Finset.range t).powerset, (1 / 2 : ℂ) ^ ((Finset.range t \ S).card) *
          ∑ T ∈ (Finset.range t \ S).powerset,
            (if ((3 ^ N : ℕ) : ℤ) ∣ (u : ℤ) *
                ((∑ j ∈ T, (3 : ℤ) ^ j)
                  - (∑ j ∈ (Finset.range t \ S) \ T, (3 : ℤ) ^ j))
              then (3 ^ N : ℂ) else 0)) / (2 : ℂ) ^ t := by
        congr 1
        apply Finset.sum_congr rfl
        intro S _
        congr 1
        apply Finset.sum_congr rfl
        intro T _
        have hterm : ∀ m ∈ Finset.range (3 ^ N),
            omega N ^ ((m : ℤ) * (u : ℤ) *
                ((∑ j ∈ T, (3 : ℤ) ^ j)
                  - (∑ j ∈ (Finset.range t \ S) \ T, (3 : ℤ) ^ j)))
              = (omega N ^ ((u : ℤ) *
                  ((∑ j ∈ T, (3 : ℤ) ^ j)
                    - (∑ j ∈ (Finset.range t \ S) \ T, (3 : ℤ) ^ j)))) ^ m := by
          intro m _
          rw [← zpow_natCast (a := omega N ^ ((u : ℤ) *
              ((∑ j ∈ T, (3 : ℤ) ^ j)
                - (∑ j ∈ (Finset.range t \ S) \ T, (3 : ℤ) ^ j)))) (n := m),
            ← zpow_mul]
          congr 1
          ring
        rw [Finset.sum_congr rfl hterm]
        exact sum_range_pow_omega N _
    _ = ((3 ^ N : ℕ) : ℂ) / (2 : ℂ) ^ t := by
        congr 1
        rw [Finset.sum_eq_single (Finset.range t)]
        · simp [Finset.sdiff_self]
        · intro S hS hSne
          have hSsub : S ⊆ Finset.range t := Finset.mem_powerset.mp hS
          have hz : (∑ T ∈ (Finset.range t \ S).powerset,
                (if ((3 ^ N : ℕ) : ℤ) ∣ (u : ℤ) *
                    ((∑ j ∈ T, (3 : ℤ) ^ j)
                      - (∑ j ∈ (Finset.range t \ S) \ T, (3 : ℤ) ^ j))
                  then (3 ^ N : ℂ) else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro T hT
            have hTsub : T ⊆ Finset.range t \ S := Finset.mem_powerset.mp hT
            rw [if_neg (hvanish S T hSsub hTsub (Or.inl hSne))]
          rw [hz, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_powerset_self _) hmem

theorem mean_cos_sq (N t u : ℕ) (ht : t ≤ N) (hu : Nat.Coprime u (3 ^ N)) :
    (∑ m ∈ Finset.range (3 ^ N), ∏ j ∈ Finset.range t,
        (Real.cos (Real.pi * ((m * 3 ^ j * u : ℕ) : ℝ)
          / ((3 ^ N : ℕ) : ℝ))) ^ 2)
      / ((3 ^ N : ℕ) : ℝ) = 1 / (2 : ℝ) ^ t := by
  have hC := sum_cos_sq N t u ht hu
  have hreal : (∑ m ∈ Finset.range (3 ^ N), ∏ j ∈ Finset.range t,
        (Real.cos (Real.pi * ((m * 3 ^ j * u : ℕ) : ℝ)
          / ((3 ^ N : ℕ) : ℝ))) ^ 2)
      = ((3 ^ N : ℕ) : ℝ) / (2 : ℝ) ^ t := by
    apply Complex.ofReal_injective
    calc (((∑ m ∈ Finset.range (3 ^ N), ∏ j ∈ Finset.range t,
          (Real.cos (Real.pi * ((m * 3 ^ j * u : ℕ) : ℝ)
            / ((3 ^ N : ℕ) : ℝ))) ^ 2) : ℝ) : ℂ)
        = ∑ m ∈ Finset.range (3 ^ N), ∏ j ∈ Finset.range t,
            (((Real.cos (Real.pi * ((m * 3 ^ j * u : ℕ) : ℝ)
              / ((3 ^ N : ℕ) : ℝ))) ^ 2 : ℝ) : ℂ) := by
          simp only [Complex.ofReal_sum, Complex.ofReal_prod]
      _ = ((3 ^ N : ℕ) : ℂ) / (2 : ℂ) ^ t := hC
      _ = (((((3 ^ N : ℕ) : ℝ) / (2 : ℝ) ^ t) : ℝ) : ℂ) := by
          push_cast
          ring
  have hQne : ((3 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hreal, div_div, mul_comm ((2 : ℝ) ^ t) (((3 ^ N : ℕ) : ℝ)), ← div_div,
    div_self hQne]

theorem mean_abs_phi_sq (N t u : ℕ) (ht : t ≤ N) (hu : Nat.Coprime u (3 ^ N)) :
    (∑ m ∈ Finset.range (3 ^ N),
        (∏ j ∈ Finset.range t,
          |Real.cos (Real.pi * ((m * 3 ^ j * u : ℕ) : ℝ)
            / ((3 ^ N : ℕ) : ℝ))|) ^ 2)
      / ((3 ^ N : ℕ) : ℝ) = 1 / (2 : ℝ) ^ t := by
  have hterm : ∀ m ∈ Finset.range (3 ^ N),
      (∏ j ∈ Finset.range t,
          |Real.cos (Real.pi * ((m * 3 ^ j * u : ℕ) : ℝ)
            / ((3 ^ N : ℕ) : ℝ))|) ^ 2
        = ∏ j ∈ Finset.range t,
            (Real.cos (Real.pi * ((m * 3 ^ j * u : ℕ) : ℝ)
              / ((3 ^ N : ℕ) : ℝ))) ^ 2 := by
    intro m _
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun j _ => sq_abs _)
  rw [Finset.sum_congr rfl hterm]
  exact mean_cos_sq N t u ht hu

/-- The `P0` range arithmetic of n-721abc95e4 §1: with `H = 4M+82`,
`J = ⌊1.05M⌋` and `t = 0.015M`, the combination `H + J - 2t + 2` lies in
`(5.02M + 83, 5.02M + 84]`, i.e. `P0 = 5.02M + 84 + O(1)`. -/
theorem p0_range (M J : ℕ) (hJlo : (1.05 : ℝ) * M - 1 < (J : ℝ))
    (hJhi : (J : ℝ) ≤ (1.05 : ℝ) * M) :
    (5.02 : ℝ) * M + 83 < (4 * (M : ℝ) + 82) + (J : ℝ) - 2 * ((0.015 : ℝ) * M) + 2
      ∧ (4 * (M : ℝ) + 82) + (J : ℝ) - 2 * ((0.015 : ℝ) * M) + 2
        ≤ (5.02 : ℝ) * M + 84 := by
  constructor <;> linarith

theorem p0_range_floor (M : ℕ) :
    (5.02 : ℝ) * M + 83
        < (4 * (M : ℝ) + 82) + (⌊(1.05 : ℝ) * M⌋₊ : ℝ)
          - 2 * ((0.015 : ℝ) * M) + 2
      ∧ (4 * (M : ℝ) + 82) + (⌊(1.05 : ℝ) * M⌋₊ : ℝ)
          - 2 * ((0.015 : ℝ) * M) + 2 ≤ (5.02 : ℝ) * M + 84 := by
  apply p0_range
  · have h := Nat.lt_floor_add_one ((1.05 : ℝ) * M)
    linarith
  · exact Nat.floor_le (by positivity)

end CollatzConjecture.FullPeriodPhiMean
