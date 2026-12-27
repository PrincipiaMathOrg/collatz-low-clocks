import Mathlib

/-! Parseval identity and m-triangularity, abstract core
(note n-c76e577e7c).  Finite DFT Parseval over `ZMod Q` frequencies,
and the triangularity substitution identities in `ℚ`. -/
namespace CollatzConjecture.ParsevalTriangularity

open Finset Complex Real
open scoped ComplexConjugate

/-- DFT of `a : ℕ → ℂ` at frequency `c`, modulus `Q`. -/
noncomputable def dft (Q : ℕ) (a : ℕ → ℂ) (c : ℕ) : ℂ :=
  ∑ x ∈ range Q, a x * Complex.exp (2 * π * I * (c * x) / Q)

/-- Parseval: `∑ c<Q, ‖dft Q a c‖^2 = Q * ∑ x<Q, ‖a x‖^2`. -/
theorem parseval (Q : ℕ) (hQ : 0 < Q) (a : ℕ → ℂ) :
    ∑ c ∈ range Q, ‖dft Q a c‖ ^ 2
      = Q * ∑ x ∈ range Q, ‖a x‖ ^ 2 := by
  set ζ : ℂ := Complex.exp (2 * π * I / Q) with hζ
  have hζnorm : ‖ζ‖ = 1 := by
    rw [hζ, Complex.norm_exp]
    simp
  have hζQ : ζ ^ Q = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    have : (Q : ℂ) * (2 * π * I / Q) = 2 * π * I := by
      field_simp [show (Q : ℂ) ≠ 0 by exact_mod_cast hQ.ne']
    rw [this]
    exact Complex.exp_two_pi_mul_I
  have hconjζ : conj ζ = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have h := Complex.mul_conj ζ
    rw [Complex.normSq_eq_norm_sq, hζnorm] at h
    simpa [mul_comm] using h
  have hterm : ∀ c x : ℕ,
      Complex.exp (2 * π * I * (c * x) / Q) = ζ ^ (c * x) := by
    intro c x
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (z * conj z).re := by
    intro z
    have h : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h]
    simp [← Complex.ofReal_pow]
  have hexpand : ∀ c : ℕ, dft Q a c * conj (dft Q a c)
      = ∑ x ∈ range Q, ∑ y ∈ range Q,
          a x * conj (a y) * (ζ ^ ((x : ℤ) - y)) ^ c := by
    intro c
    rw [dft, map_sum]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [hterm c x, hterm c y, map_mul, map_pow, hconjζ]
    have hζne : ζ ≠ 0 := by
      intro hζ0
      rw [hζ0] at hζnorm
      simp at hζnorm
    have key : ζ ^ (c * x) * (ζ⁻¹) ^ (c * y)
        = (ζ ^ ((x : ℤ) - y)) ^ c := by
      rw [← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg,
        ← zpow_add₀ hζne, ← zpow_natCast (ζ ^ ((x : ℤ) - y)) c,
        ← zpow_mul]
      congr 1
      push_cast
      ring
    linear_combination (a x * conj (a y)) * key
  have hinner : ∀ x y : ℕ, x < Q → y < Q →
      ∑ c ∈ range Q, (ζ ^ ((x : ℤ) - y)) ^ c
        = if x = y then Q else 0 := by
    intro x y hx hy
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [if_neg hxy]
      set ω : ℂ := ζ ^ ((x : ℤ) - y) with hω
      have hωQ : ω ^ Q = 1 := by
        rw [hω, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
          zpow_natCast, hζQ]
        simp
      have hω1 : ω ≠ 1 := by
        intro hωeq
        apply hxy
        have hexp : Complex.exp (2 * π * I * ((x : ℤ) - y) / Q) = 1 := by
          have : ζ ^ ((x : ℤ) - y)
              = Complex.exp (2 * π * I * ((x : ℤ) - y) / Q) := by
            rw [hζ, ← Complex.exp_int_mul]
            congr 1
            push_cast
            field_simp
          rw [← this]
          exact hωeq
        rw [Complex.exp_eq_one_iff] at hexp
        obtain ⟨k, hk⟩ := hexp
        have hk2 : ((x : ℚ) - y) = k * Q := by
          have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          have hcancel : (((x : ℤ) - y : ℂ)) / Q = k := by
            apply mul_left_cancel₀ (show (2 : ℂ) * π * I ≠ 0 by simp [hpi])
            have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hQ)
            linear_combination hk
          have h4 : (x : ℤ) - y = k * Q := by
            have h5 : (((x : ℤ) - y : ℂ)) = k * Q := by
              rw [div_eq_iff (by exact_mod_cast (ne_of_gt hQ) : (Q : ℂ) ≠ 0)] at hcancel
              linear_combination hcancel
            exact_mod_cast h5
          have h6 : (x : ℚ) - y = k * Q := by exact_mod_cast h4
          exact h6
        have hk0 : k = 0 := by
          by_contra hk0
          have h1 : (1 : ℚ) ≤ |(k : ℚ)| := by
            have h1' : 0 < |k| := abs_pos.mpr hk0
            have h2' : 1 ≤ |k| := h1'
            exact_mod_cast h2'
          have hx' : (x : ℚ) < Q := by exact_mod_cast hx
          have hy' : (y : ℚ) < Q := by exact_mod_cast hy
          have hQpos : (0 : ℚ) < Q := by exact_mod_cast hQ
          have h2 : |(x : ℚ) - y| < Q := by
            rw [abs_lt]
            constructor <;> linarith [hx', hy', hQpos,
              show (0 : ℚ) ≤ x by positivity,
              show (0 : ℚ) ≤ y by positivity]
          rw [hk2, abs_mul] at h2
          have h3 : |(k : ℚ)| * Q < Q := by
            rwa [abs_of_pos hQpos] at h2
          nlinarith [h1, hQpos]
        rw [hk0] at hk2
        simp at hk2
        have : (x : ℚ) = y := by linarith [hk2]
        exact_mod_cast this
      have hgeom := geom_sum_mul ω Q
      rw [hωQ] at hgeom
      have hsum0 : (∑ c ∈ range Q, ω ^ c) * (ω - 1) = 0 := by
        rw [hgeom]
        norm_num
      rcases mul_eq_zero.mp hsum0 with h1 | h2
      · exact h1
      · exfalso
        exact hω1 (sub_eq_zero.mp h2)
  have htotal : ∑ c ∈ range Q, dft Q a c * conj (dft Q a c)
      = Q * ∑ x ∈ range Q, a x * conj (a x) := by
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [Finset.sum_comm]
    have hcollapse : ∀ y ∈ range Q,
        ∑ c ∈ range Q, a x * conj (a y) * (ζ ^ ((x : ℤ) - y)) ^ c
          = if x = y then Q * (a x * conj (a x)) else 0 := by
      intro y hy
      rw [Finset.mem_range] at hy
      rw [← Finset.mul_sum, hinner x y hx hy]
      by_cases hxy : x = y
      · subst hxy
        simp
        ring
      · simp [hxy]
    rw [Finset.sum_congr rfl hcollapse]
    rw [Finset.sum_ite_eq (range Q) x (fun y => Q * (a x * conj (a x)))]
    simp [hx]
  have hcast_norm : ∀ z : ℂ, ((‖z‖ : ℂ)) ^ 2 = z * conj z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [Finset.sum_congr rfl (fun c _ => hcast_norm (dft Q a c))]
  rw [htotal]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← hcast_norm (a x)]

/-- Triangularity, J ≤ m case: substitution identity in ℚ.
`u = (a*3^s - x0)/2^m`, `u' = (u/3)*2^J + 2^H' - 1` equals
`(a*3^(s-1) - x0')/2^(m-J)` with
`x0' = x0/3 - (2^H' - 1)*2^(m-J)`, given `s ≥ 1`, `J ≤ m`. -/
theorem triangularity_le (a x0 : ℚ) {s m J H' : ℕ}
    (hs : 1 ≤ s) (hJ : J ≤ m) :
    (((a * 3 ^ s - x0) / 2 ^ m) / 3) * 2 ^ J + 2 ^ H' - 1
      = (a * 3 ^ (s - 1)
          - (x0 / 3 - (2 ^ H' - 1) * 2 ^ (m - J))) / 2 ^ (m - J) := by
  have h2m : (2 : ℚ) ^ m = 2 ^ J * 2 ^ (m - J) := by
    rw [← pow_add]
    congr 1
    omega
  have h3s : (3 : ℚ) ^ s = 3 * 3 ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [h2m, h3s]
  field_simp
  ring

/-- Triangularity, J > m case: `u' = a*2^(J-m)*3^(s-1) - x0'` with
`x0' = x0*2^(J-m)/3 - (2^H' - 1)`. -/
theorem triangularity_gt (a x0 : ℚ) {s m J H' : ℕ}
    (hs : 1 ≤ s) (hJ : m < J) :
    (((a * 3 ^ s - x0) / 2 ^ m) / 3) * 2 ^ J + 2 ^ H' - 1
      = a * 2 ^ (J - m) * 3 ^ (s - 1)
          - (x0 * 2 ^ (J - m) / 3 - (2 ^ H' - 1)) := by
  have h2J : (2 : ℚ) ^ J = 2 ^ m * 2 ^ (J - m) := by
    rw [← pow_add]
    congr 1
    omega
  have h3s : (3 : ℚ) ^ s = 3 * 3 ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [h2J, h3s]
  field_simp
  ring

end CollatzConjecture.ParsevalTriangularity
