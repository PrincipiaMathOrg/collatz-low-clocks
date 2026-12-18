import Mathlib

/-!
# Parseval for offset character sums mod `q` and the multiplicity bound (n-1776fc0945 §2)

For multiplicities `m : Fin q → ℝ` and `ζ = exp(2πi/q)` put `S_k = ∑_a m_a ζ^(a k)`.
* `parseval`: `∑_{k<q} |S_k|² = q ∑_a m_a²`.
* `parseval_nonzero`: `∑_{0<k<q} |S_k|² = q ∑_a m_a² - N²` with `N = ∑_a m_a`
  (the L² multiplicity identity).
* `exists_large_coeff`: if `m ≥ 0`, `q ≥ 2` and `D = #{a : m_a ≠ 0} > 0`, then some
  `0 < k < q` has `|S_k|² ≥ N² (q/D - 1)/(q - 1)` (Parseval plus Cauchy–Schwarz).
-/

namespace ParsevalOffsets

open Finset Complex

/-- `ζ_q = exp(2πi/q)`. -/
noncomputable def zeta (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

theorem zeta_prim (q : ℕ) (hq : 0 < q) : IsPrimitiveRoot (zeta q) q :=
  Complex.isPrimitiveRoot_exp q hq.ne'

/-- `S_k = ∑_a m_a ζ^(a k)`. -/
noncomputable def S (q : ℕ) (m : Fin q → ℝ) (k : ℕ) : ℂ :=
  ∑ a : Fin q, (m a : ℂ) * zeta q ^ (a.val * k)

theorem geom (q : ℕ) (hq : 0 < q) (n : ℕ) :
    ∑ k ∈ range q, (zeta q ^ n) ^ k = if q ∣ n then (q : ℂ) else 0 := by
  have hp := zeta_prim q hq
  split_ifs with hd
  · have h1 : zeta q ^ n = 1 := (hp.pow_eq_one_iff_dvd n).mpr hd
    simp [h1]
  · have h1 : zeta q ^ n ≠ 1 := fun h => hd ((hp.pow_eq_one_iff_dvd n).mp h)
    rw [geom_sum_eq h1]
    have h2 : (zeta q ^ n) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
    rw [h2, sub_self, zero_div]

theorem nat_dvd_iff (q x y : ℕ) (hx : x < q) (hy : y < q) :
    q ∣ x + (q - 1) * y ↔ x = y := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  constructor
  · intro h
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exfalso
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      obtain ⟨w, hw⟩ : ∃ w, r = u + 1 + w := ⟨r - (u + 1), by omega⟩
      subst hw
      have e : x + (u + 1 + w) * (x + u + 1) = (u + 1 + w + 1) * (x + u) + (w + 1) := by ring
      rw [e] at h
      have h2 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
      have h3 := Nat.le_of_dvd (by omega) h2
      omega
    · exact heq
    · exfalso
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have e : y + t + 1 + r * y = (r + 1) * y + (t + 1) := by ring
      rw [e] at h
      have h2 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
      have h3 := Nat.le_of_dvd (by omega) h2
      omega
  · rintro rfl
    exact ⟨x, by ring⟩

theorem dvd_iff_eq (q : ℕ) (a b : Fin q) : q ∣ a.val + (q - 1) * b.val ↔ a = b :=
  (nat_dvd_iff q a.val b.val a.isLt b.isLt).trans Fin.val_inj

theorem conj_S (q : ℕ) (hq : 0 < q) (m : Fin q → ℝ) (k : ℕ) :
    (starRingEnd ℂ) (S q m k) = ∑ b : Fin q, (m b : ℂ) * zeta q ^ ((q - 1) * b.val * k) := by
  have hp := zeta_prim q hq
  have hinv : (starRingEnd ℂ) (zeta q) = zeta q ^ (q - 1) := by
    have hn : ‖zeta q‖ = 1 := hp.norm'_eq_one hq.ne'
    have hz : zeta q ≠ 0 := hp.ne_zero hq.ne'
    have h1 : (starRingEnd ℂ) (zeta q) = (zeta q)⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
      simp
    rw [h1]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hq, hp.pow_eq_one]
  unfold S
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul, Complex.conj_ofReal, map_pow, hinv, ← pow_mul]
  congr 2
  ring

theorem parseval (q : ℕ) (hq : 0 < q) (m : Fin q → ℝ) :
    ∑ k ∈ range q, Complex.normSq (S q m k) = q * ∑ a : Fin q, m a ^ 2 := by
  have key : ∀ k, (Complex.normSq (S q m k) : ℂ) =
      ∑ a : Fin q, ∑ b : Fin q, ((m a : ℂ) * m b) * (zeta q ^ (a.val + (q - 1) * b.val)) ^ k := by
    intro k
    rw [← Complex.mul_conj, conj_S q hq m k]
    unfold S
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [← pow_mul, show (a.val + (q - 1) * b.val) * k = a.val * k + (q - 1) * b.val * k by ring,
      pow_add]
    ring
  have hC : ((∑ k ∈ range q, Complex.normSq (S q m k) : ℝ) : ℂ)
      = ((q * ∑ a : Fin q, m a ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [key]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := range q)]
    simp_rw [← Finset.mul_sum, geom q hq, dvd_iff_eq]
    simp [Finset.mul_sum, pow_two]
    apply Finset.sum_congr rfl
    intro a _
    ring
  exact_mod_cast hC

theorem S_zero (q : ℕ) (m : Fin q → ℝ) : S q m 0 = ((∑ a : Fin q, m a : ℝ) : ℂ) := by
  unfold S; push_cast; simp

theorem parseval_nonzero (q : ℕ) (hq : 0 < q) (m : Fin q → ℝ) :
    ∑ k ∈ Ico 1 q, Complex.normSq (S q m k)
      = q * ∑ a : Fin q, m a ^ 2 - (∑ a : Fin q, m a) ^ 2 := by
  have h := parseval q hq m
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq, S_zero] at h
  rw [Complex.normSq_ofReal] at h
  nlinarith [h]

theorem exists_large_coeff (q : ℕ) (hq : 2 ≤ q) (m : Fin q → ℝ) (hm : ∀ a, 0 ≤ m a)
    (hD : 0 < (univ.filter fun a => m a ≠ 0).card) :
    ∃ k ∈ Ico 1 q, (∑ a : Fin q, m a) ^ 2 *
        ((q : ℝ) / (univ.filter fun a => m a ≠ 0).card - 1) / ((q : ℝ) - 1)
      ≤ Complex.normSq (S q m k) := by
  set s := univ.filter fun a : Fin q => m a ≠ 0 with hs
  set D : ℝ := (s.card : ℝ) with hDdef
  have hDpos : (0 : ℝ) < D := by rw [hDdef]; exact_mod_cast hD
  have hsum : ∑ a : Fin q, m a = ∑ a ∈ s, m a := by
    rw [hs, Finset.sum_filter_ne_zero]
  have hsq : ∑ a : Fin q, m a ^ 2 = ∑ a ∈ s, m a ^ 2 := by
    rw [hs]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
    simp [ha]
  have hcs : (∑ a : Fin q, m a) ^ 2 ≤ D * ∑ a : Fin q, m a ^ 2 := by
    rw [hsum, hsq, hDdef]
    exact sq_sum_le_card_mul_sum_sq
  have hpar := parseval_nonzero q (by omega) m
  set N := ∑ a : Fin q, m a
  set Q := ∑ a : Fin q, m a ^ 2
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  set bound := N ^ 2 * ((q : ℝ) / D - 1) / ((q : ℝ) - 1) with hb
  by_contra hcon
  push_neg at hcon
  have hne : (Ico 1 q).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hlt : ∑ k ∈ Ico 1 q, Complex.normSq (S q m k) < ∑ _k ∈ Ico 1 q, bound :=
    Finset.sum_lt_sum_of_nonempty hne hcon
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hpar] at hlt
  have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast, hb] at hlt
  have e : ((q : ℝ) - 1) * (N ^ 2 * ((q : ℝ) / D - 1) / ((q : ℝ) - 1))
      = N ^ 2 * (q : ℝ) / D - N ^ 2 := by
    field_simp
  rw [e] at hlt
  have h2 : N ^ 2 * (q : ℝ) / D ≤ q * Q := by
    rw [div_le_iff₀ hDpos]
    have hq0 : (0 : ℝ) ≤ q := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcs hq0]
  linarith

end ParsevalOffsets
