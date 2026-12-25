import Mathlib

/-!
# Binomial reduction of the structured parity correlation (corrected)

For the shortcut Collatz map `step` on `ℤ`, `signF k x = (-1)^(step^[k] x mod 2)`
(encoded by parity) and
`corr k a z = 2^(-(k+1)) * ∑ x < 2^(k+1), signF k x * signF k (a*x+z)`.

The delegated formula omitted the term `(1-a) * step^[i] r` in the reduced
shift; exact verification shows it is false in general (counterexample below).
The correct reduction, proved here, is

`corr k a (2^i * w) = 2^(-i) * ∑ r < 2^i,
    corr (k-i) (a % 2^(k+1-i))
      ((1-a) * step^[i] r + 3^(oddCount i r) * (w + 2^(M-i) * v * r))`

for `k+1 = M+j`, `i ≤ j`, `i ≤ M`, `a = 1 + 2^M * v`.  When `i = j` the extra
term is a multiple of the period `2^(k+1-i)`, recovering the delegated form.
-/

namespace ParityBinomialReduction

/-- Shortcut Collatz map on the integers. -/
def step (x : ℤ) : ℤ := if Even x then x / 2 else (3 * x + 1) / 2

/-- Number of odd entries among `y, step y, …, step^[i-1] y`. -/
def oddCount : ℕ → ℤ → ℕ
  | 0, _ => 0
  | i + 1, y => (if Odd y then 1 else 0) + oddCount i (step y)

/-- `(-1)^(step^[k] x mod 2)`, encoded by parity. -/
def signF (k : ℕ) (x : ℤ) : ℚ := if Even (step^[k] x) then 1 else -1

/-- Structured parity correlation `C_k(a, z)`. -/
def corr (k : ℕ) (a z : ℤ) : ℚ :=
  (2 ^ (k + 1) : ℚ)⁻¹ *
    ∑ x ∈ Finset.range (2 ^ (k + 1)), signF k (x : ℤ) * signF k (a * (x : ℤ) + z)

theorem step_add_two_mul (y s : ℤ) :
    step (y + 2 * s) = step y + (if Odd y then 3 * s else s) := by
  rcases Int.even_or_odd y with hy | hy
  · obtain ⟨t, rfl⟩ := hy
    have h1 : ¬ Odd (t + t) := by
      rw [← two_mul]; exact Int.not_odd_iff_even.mpr (even_two_mul t)
    have h2 : Even (t + t + 2 * s) := by
      have he : t + t + 2 * s = 2 * (t + s) := by ring
      rw [he]; exact even_two_mul _
    have h0 : Even (t + t) := ⟨t, rfl⟩
    simp only [step, h0, h1, h2, if_false, if_true]
    omega
  · obtain ⟨t, rfl⟩ := hy
    have h1 : ¬ Even (2 * t + 1) := Int.not_even_iff_odd.mpr ⟨t, rfl⟩
    have h2 : ¬ Even (2 * t + 1 + 2 * s) := by
      rw [Int.not_even_iff_odd]
      exact ⟨t + s, by ring⟩
    have h3 : Odd (2 * t + 1) := ⟨t, rfl⟩
    simp only [step, h1, h2, h3, if_false, if_true]
    omega

/-- Shift identity: `step^[i] (y + 2^i * s) = step^[i] y + 3^(oddCount i y) * s`. -/
theorem iterate_step_add_pow_mul (i : ℕ) (y s : ℤ) :
    step^[i] (y + 2 ^ i * s) = step^[i] y + 3 ^ oddCount i y * s := by
  induction i generalizing y s with
  | zero => simp [oddCount]
  | succ i ih =>
    have hpow : (2 : ℤ) ^ (i + 1) * s = 2 * (2 ^ i * s) := by ring
    have h1 : step^[i + 1] (y + 2 ^ (i + 1) * s)
        = step^[i] (step y + 2 ^ i * (if Odd y then 3 * s else s)) := by
      rw [Function.iterate_succ_apply]
      congr 1
      rw [hpow, step_add_two_mul]
      by_cases hy : Odd y <;> simp [hy] <;> ring
    rw [h1, ih]
    by_cases hy : Odd y <;> simp [oddCount, hy, pow_succ] <;> ring

theorem signF_add_period_mul (k : ℕ) (x t : ℤ) :
    signF k (x + 2 ^ (k + 1) * t) = signF k x := by
  have h : x + 2 ^ (k + 1) * t = x + 2 ^ k * (2 * t) := by ring
  rw [signF, signF, h, iterate_step_add_pow_mul]
  have hev : Even (3 ^ oddCount k x * (2 * t)) := by
    rw [show 3 ^ oddCount k x * (2 * t) = 2 * (3 ^ oddCount k x * t) by ring]
    exact even_two_mul _
  by_cases hE : Even (step^[k] x) <;> simp [hE, Int.even_add, hev]

theorem corr_add_period_mul_a (k : ℕ) (a z t : ℤ) :
    corr k (a + 2 ^ (k + 1) * t) z = corr k a z := by
  unfold corr
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have h : (a + 2 ^ (k + 1) * t) * (x : ℤ) + z
      = (a * (x : ℤ) + z) + 2 ^ (k + 1) * (t * (x : ℤ)) := by ring
  rw [h, signF_add_period_mul]

theorem corr_add_period_mul_z (k : ℕ) (a z t : ℤ) :
    corr k a (z + 2 ^ (k + 1) * t) = corr k a z := by
  unfold corr
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have h : a * (x : ℤ) + (z + 2 ^ (k + 1) * t)
      = (a * (x : ℤ) + z) + 2 ^ (k + 1) * t := by ring
  rw [h, signF_add_period_mul]

theorem corr_mod_a (k : ℕ) (a z : ℤ) :
    corr k (a % 2 ^ (k + 1)) z = corr k a z := by
  have h : a = a % 2 ^ (k + 1) + 2 ^ (k + 1) * (a / 2 ^ (k + 1)) :=
    (Int.emod_add_mul_ediv a _).symm
  have h2 := corr_add_period_mul_a k (a % 2 ^ (k + 1)) z (a / 2 ^ (k + 1))
  rw [← h] at h2
  exact h2.symm

/-- Reindex a periodic function along an affine map with unit slope mod `P`. -/
theorem sum_range_affine_periodic {P : ℕ} (hP : 0 < P) {D C : ℤ}
    (hD : IsCoprime D (P : ℤ)) {G : ℤ → ℚ}
    (hG : ∀ x t : ℤ, G (x + (P : ℤ) * t) = G x) :
    ∑ t ∈ Finset.range P, G (C + D * (t : ℤ)) = ∑ u ∈ Finset.range P, G (u : ℤ) := by
  have hcast : ∀ t : ℕ, (((C + D * (t : ℤ)) % (P : ℤ)).toNat : ℤ)
      = (C + D * (t : ℤ)) % (P : ℤ) := fun t =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hP.ne'))
  have hlt : ∀ t : ℕ, ((C + D * (t : ℤ)) % (P : ℤ)).toNat < P := by
    intro t
    have h1 : 0 ≤ (C + D * (t : ℤ)) % (P : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hP.ne')
    have h2 : (C + D * (t : ℤ)) % (P : ℤ) < (P : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hP)
    omega
  have hinj : ∀ t₁ ∈ Finset.range P, ∀ t₂ ∈ Finset.range P,
      ((C + D * (t₁ : ℤ)) % (P : ℤ)).toNat = ((C + D * (t₂ : ℤ)) % (P : ℤ)).toNat →
      t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hEq
    simp only [Finset.mem_range] at ht₁ ht₂
    have hmod : (C + D * (t₁ : ℤ)) % (P : ℤ) = (C + D * (t₂ : ℤ)) % (P : ℤ) := by
      have hc := congrArg (fun n : ℕ => (n : ℤ)) hEq
      rwa [hcast, hcast] at hc
    have hmodeq : D * (t₁ : ℤ) ≡ D * (t₂ : ℤ) [ZMOD (P : ℤ)] := by
      have h : C + D * (t₁ : ℤ) ≡ C + D * (t₂ : ℤ) [ZMOD (P : ℤ)] := hmod
      exact Int.ModEq.add_left_cancel' C h
    have hdvd : (P : ℤ) ∣ (t₂ : ℤ) - (t₁ : ℤ) := by
      have hd : (P : ℤ) ∣ D * ((t₂ : ℤ) - (t₁ : ℤ)) := by
        have h := Int.ModEq.dvd hmodeq
        rw [mul_sub]
        exact h
      exact IsCoprime.dvd_of_dvd_mul_left hD.symm hd
    have hlt' : ((t₂ : ℤ) - (t₁ : ℤ)).natAbs < (P : ℤ).natAbs := by
      rw [Int.natAbs_lt_iff_sq_lt]
      have ht₁' : (t₁ : ℤ) < P := by exact_mod_cast ht₁
      have ht₂' : (t₂ : ℤ) < P := by exact_mod_cast ht₂
      have hP' : (0 : ℤ) < P := by exact_mod_cast hP
      nlinarith [ht₁', ht₂', hP', Int.natCast_nonneg t₁, Int.natCast_nonneg t₂]
    have hzero : (t₂ : ℤ) - (t₁ : ℤ) = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt'
    omega
  refine Finset.sum_bij (s := Finset.range P) (t := Finset.range P)
    (f := fun t => G (C + D * (t : ℤ))) (g := fun u => G (u : ℤ))
    (fun t _ => ((C + D * (t : ℤ)) % (P : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro t _
    exact Finset.mem_range.mpr (hlt t)
  · exact hinj
  · intro u hu
    simp only [Finset.mem_range] at hu
    -- injectivity on `Fin P` gives surjectivity
    let φ : Fin P → Fin P := fun t => ⟨((C + D * (t : ℤ)) % (P : ℤ)).toNat, hlt t⟩
    have hφinj : Function.Injective φ := by
      intro t₁ t₂ hEq
      apply Fin.ext
      apply hinj t₁.val (Finset.mem_range.mpr t₁.isLt) t₂.val (Finset.mem_range.mpr t₂.isLt)
      exact congrArg Fin.val hEq
    obtain ⟨t, ht⟩ := Finite.surjective_of_injective hφinj ⟨u, hu⟩
    refine ⟨t, Finset.mem_range.mpr t.isLt, ?_⟩
    exact congrArg Fin.val ht
  · intro t _
    rw [hcast]
    have hdecomp : C + D * (t : ℤ)
        = (C + D * (t : ℤ)) % (P : ℤ) + (P : ℤ) * ((C + D * (t : ℤ)) / (P : ℤ)) :=
      (Int.emod_add_mul_ediv _ _).symm
    conv_lhs => rw [hdecomp]
    exact hG _ _

/-- Split a sum over `range (A * B)` as `x = r + A * t`. -/
theorem sum_range_mul_decomp {A B : ℕ} (hA : 0 < A) (f : ℕ → ℚ) :
    ∑ x ∈ Finset.range (A * B), f x
      = ∑ r ∈ Finset.range A, ∑ t ∈ Finset.range B, f (r + A * t) := by
  rw [← Finset.sum_product']
  apply Finset.sum_bij' (fun x _ => (x % A, x / A)) (fun p _ => p.1 + A * p.2)
  · intro x hx
    simp only [Finset.mem_range] at hx
    simp only [Finset.mem_product, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hA, ?_⟩
    rw [Nat.div_lt_iff_lt_mul hA]
    calc x < A * B := hx
      _ = B * A := by ring
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_range]
    calc p.1 + A * p.2 < A + A * p.2 := by omega
      _ = A * (p.2 + 1) := by ring
      _ ≤ A * B := Nat.mul_le_mul_left A hp.2
  · intro x _
    exact Nat.mod_add_div x A
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    apply Prod.ext
    · simp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
    · simp only
      rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hp.1]
      simp
  · intro x _
    rw [Nat.mod_add_div]

/-- Corrected binomial reduction. -/
theorem corr_binomial_reduction {k M j i : ℕ} (hk : k + 1 = M + j)
    (hi : i ≤ j) (hiM : i ≤ M) (v w : ℤ) :
    corr k (1 + 2 ^ M * v) (2 ^ i * w)
      = (2 ^ i : ℚ)⁻¹ * ∑ r ∈ Finset.range (2 ^ i),
          corr (k - i) ((1 + 2 ^ M * v) % 2 ^ (k + 1 - i))
            ((1 - (1 + 2 ^ M * v)) * step^[i] (r : ℤ)
              + 3 ^ oddCount i (r : ℤ) * (w + 2 ^ (M - i) * v * (r : ℤ))) := by
  set a : ℤ := 1 + 2 ^ M * v with ha
  have hik : i ≤ k := by omega
  set m : ℕ := k - i with hm
  have hkm : k = i + m := by omega
  have hperiod : k + 1 - i = m + 1 := by omega
  rw [hperiod]
  -- expand corr on the left and decompose the sum
  have hN : 2 ^ (k + 1) = 2 ^ i * 2 ^ (m + 1) := by
    rw [← pow_add]; congr 1; omega
  unfold corr
  rw [hN, sum_range_mul_decomp (by positivity : 0 < 2 ^ i)]
  -- simplify each summand
  have hsummand : ∀ r t : ℕ,
      signF k ((r + 2 ^ i * t : ℕ) : ℤ)
          * signF k (a * ((r + 2 ^ i * t : ℕ) : ℤ) + 2 ^ i * w)
        = signF m (step^[i] (r : ℤ) + 3 ^ oddCount i (r : ℤ) * (t : ℤ))
          * signF m (step^[i] (r : ℤ)
              + 3 ^ oddCount i (r : ℤ)
                * (a * (t : ℤ) + (w + 2 ^ (M - i) * v * (r : ℤ)))) := by
    intro r t
    have hcast : ((r + 2 ^ i * t : ℕ) : ℤ) = (r : ℤ) + 2 ^ i * (t : ℤ) := by
      push_cast; ring
    have harg2 : a * ((r + 2 ^ i * t : ℕ) : ℤ) + 2 ^ i * w
        = (r : ℤ) + 2 ^ i * (a * (t : ℤ) + (w + 2 ^ (M - i) * v * (r : ℤ))) := by
      rw [hcast, ha]
      have h2M : (2 : ℤ) ^ M = 2 ^ i * 2 ^ (M - i) := by
        rw [← pow_add]; congr 1; omega
      rw [h2M]; ring
    have hsign : ∀ s : ℤ, signF k ((r : ℤ) + 2 ^ i * s)
        = signF m (step^[i] (r : ℤ) + 3 ^ oddCount i (r : ℤ) * s) := by
      intro s
      unfold signF
      congr 2
      have hkm2 : k = m + i := by omega
      conv_lhs => rw [hkm2, Function.iterate_add_apply]
      rw [iterate_step_add_pow_mul]
    have harg2' : a * ((r : ℤ) + 2 ^ i * (t : ℤ)) + 2 ^ i * w
        = (r : ℤ) + 2 ^ i * (a * (t : ℤ) + (w + 2 ^ (M - i) * v * (r : ℤ))) := by
      rw [← hcast]; exact harg2
    rw [hcast, harg2', hsign, hsign]
  rw [Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun t _ => hsummand r t))]
  -- inner sum reindex
  have hinner : ∀ r : ℕ,
      ∑ t ∈ Finset.range (2 ^ (m + 1)),
          signF m (step^[i] (r : ℤ) + 3 ^ oddCount i (r : ℤ) * (t : ℤ))
            * signF m (step^[i] (r : ℤ)
                + 3 ^ oddCount i (r : ℤ)
                  * (a * (t : ℤ) + (w + 2 ^ (M - i) * v * (r : ℤ))))
        = (2 ^ (m + 1) : ℚ) * corr m a
            ((1 - a) * step^[i] (r : ℤ)
              + 3 ^ oddCount i (r : ℤ) * (w + 2 ^ (M - i) * v * (r : ℤ))) := by
    intro r
    set C : ℤ := step^[i] (r : ℤ) with hC
    set D : ℤ := 3 ^ oddCount i (r : ℤ) with hDdef
    set W : ℤ := w + 2 ^ (M - i) * v * (r : ℤ) with hW
    set Z : ℤ := (1 - a) * C + D * W with hZ
    have hG : ∀ y s : ℤ,
        (fun y => signF m y * signF m (a * y + Z)) (y + (2 ^ (m + 1) : ℕ) * s)
          = (fun y => signF m y * signF m (a * y + Z)) y := by
      intro y s
      simp only
      have h1 : y + ((2 ^ (m + 1) : ℕ) : ℤ) * s = y + 2 ^ (m + 1) * s := by
        push_cast; ring
      have h2 : a * (y + 2 ^ (m + 1) * s) + Z
          = (a * y + Z) + 2 ^ (m + 1) * (a * s) := by ring
      rw [h1, h2, signF_add_period_mul, signF_add_period_mul]
    have hcop : IsCoprime D ((2 ^ (m + 1) : ℕ) : ℤ) := by
      rw [hDdef]
      push_cast
      exact IsCoprime.pow (by norm_num : IsCoprime (3 : ℤ) 2)
    have hreindex := sum_range_affine_periodic (P := 2 ^ (m + 1)) (by positivity)
      (D := D) (C := C) (G := fun y => signF m y * signF m (a * y + Z)) hcop hG
    -- identify the two sides
    have hleft : ∀ t : ℕ,
        signF m (C + D * (t : ℤ)) * signF m (C + D * (a * (t : ℤ) + W))
          = (fun y => signF m y * signF m (a * y + Z)) (C + D * (t : ℤ)) := by
      intro t
      simp only
      congr 1
      congr 1
      rw [hZ]; ring
    rw [Finset.sum_congr rfl (fun t _ => hleft t), hreindex]
    unfold corr
    field_simp
  rw [Finset.sum_congr rfl (fun r _ => hinner r)]
  -- replace corr m a by corr m (a % period) and collect constants
  have hmod : ∀ r : ℕ, corr m a
        ((1 - a) * step^[i] (r : ℤ)
          + 3 ^ oddCount i (r : ℤ) * (w + 2 ^ (M - i) * v * (r : ℤ)))
      = corr m (a % 2 ^ (m + 1))
        ((1 - a) * step^[i] (r : ℤ)
          + 3 ^ oddCount i (r : ℤ) * (w + 2 ^ (M - i) * v * (r : ℤ))) := by
    intro r
    rw [corr_mod_a]
  rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun r _ => by rw [hmod r])]
  have hconst : ((2 ^ i : ℚ) * 2 ^ (m + 1))⁻¹ * (2 ^ (m + 1) : ℚ)
      = (2 ^ i : ℚ)⁻¹ := by
    field_simp
  have hNq : (2 ^ (k + 1) : ℚ) = 2 ^ i * 2 ^ (m + 1) := by
    rw [show k + 1 = i + (m + 1) by omega, pow_add]
  rw [hNq]
  calc ((2 ^ i : ℚ) * 2 ^ (m + 1))⁻¹
        * ((2 ^ (m + 1) : ℚ) * ∑ r ∈ Finset.range (2 ^ i),
            corr m (a % 2 ^ (m + 1))
              ((1 - a) * step^[i] (r : ℤ)
                + 3 ^ oddCount i (r : ℤ) * (w + 2 ^ (M - i) * v * (r : ℤ))))
      = (((2 ^ i : ℚ) * 2 ^ (m + 1))⁻¹ * (2 ^ (m + 1) : ℚ))
          * ∑ r ∈ Finset.range (2 ^ i),
            corr m (a % 2 ^ (m + 1))
              ((1 - a) * step^[i] (r : ℤ)
                + 3 ^ oddCount i (r : ℤ) * (w + 2 ^ (M - i) * v * (r : ℤ))) := by ring
    _ = (2 ^ i : ℚ)⁻¹ * ∑ r ∈ Finset.range (2 ^ i),
            corr m (a % 2 ^ (m + 1))
              ((1 - a) * step^[i] (r : ℤ)
                + 3 ^ oddCount i (r : ℤ) * (w + 2 ^ (M - i) * v * (r : ℤ))) := by
        rw [hconst]

/-- Delegated form, valid in the special case `i = j`. -/
theorem corr_binomial_reduction_delegated {k M j i : ℕ} (hk : k + 1 = M + j)
    (hij : i = j) (hiM : i ≤ M) (v w : ℤ) :
    corr k (1 + 2 ^ M * v) (2 ^ i * w)
      = (2 ^ i : ℚ)⁻¹ * ∑ r ∈ Finset.range (2 ^ i),
          corr (k - i) ((1 + 2 ^ M * v) % 2 ^ (k + 1 - i))
            (3 ^ oddCount i (r : ℤ) * (w + 2 ^ (M - i) * v * (r : ℤ))) := by
  rw [corr_binomial_reduction hk (le_of_eq hij) hiM v w]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have hperiod : k + 1 - i = M := by omega
  have hshift : (1 - (1 + 2 ^ M * v)) * step^[i] (r : ℤ)
        + 3 ^ oddCount i (r : ℤ) * (w + 2 ^ (M - i) * v * (r : ℤ))
      = 3 ^ oddCount i (r : ℤ) * (w + 2 ^ (M - i) * v * (r : ℤ))
        + 2 ^ (k - i + 1) * (-v * step^[i] (r : ℤ)) := by
    have h1 : k - i + 1 = M := by omega
    rw [h1]; ring
  rw [hshift, corr_add_period_mul_z]

/-- The delegated formula is false in general: `k=3, M=1, j=3, i=1, v=-1, w=-5`. -/
theorem delegated_formula_counterexample :
    corr 3 (-1) (-10) = 1 / 4 ∧
    (2 : ℚ)⁻¹ * ∑ r ∈ Finset.range 2,
        corr 2 ((-1) % 2 ^ 3)
          (3 ^ oddCount 1 (r : ℤ) * (-5 + 2 ^ (1 - 1) * (-1) * (r : ℤ))) = -1 / 4 := by
  decide +kernel

end ParityBinomialReduction
