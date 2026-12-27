import Mathlib

/-!
# Row-renormalization algebra (thinking-g)

Abstract finite lemmas: support/stochasticity of row renormalization,
perturbation bounds, and leak typing. No census; persistence not established.

Correction to the delegated perturbation form: `eps/a + s*eps/a^2` needs an
entry bound `Pb i j ≤ 1` (counterexamples exist for large entries/row sums).
The general bound proved here is `(s+1)*eps/a`; the delegated form is proved
under the extra entry hypothesis.
-/

namespace RenormAlgebra

open Finset

variable {n : ℕ}

/-- Row sum of a matrix. -/
def rowSum (P : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k, P i k

/-- Row renormalization: divide by the row sum, zero row if the sum is zero. -/
noncomputable def renorm (P : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if rowSum P i = 0 then 0 else P i j / rowSum P i

theorem renorm_of_rowSum_ne_zero {P : Fin n → Fin n → ℝ} {i j : Fin n}
    (h : rowSum P i ≠ 0) : renorm P i j = P i j / rowSum P i := by
  simp [renorm, h]

theorem renorm_nonneg {P : Fin n → Fin n → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (i j : Fin n) : 0 ≤ renorm P i j := by
  by_cases h : rowSum P i = 0
  · simp [renorm, h]
  · rw [renorm_of_rowSum_ne_zero h]
    apply div_nonneg (hP i j)
    exact Finset.sum_nonneg fun k _ => hP i k

theorem rowSum_nonneg {P : Fin n → Fin n → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (i : Fin n) : 0 ≤ rowSum P i :=
  Finset.sum_nonneg fun k _ => hP i k

theorem entry_le_rowSum {P : Fin n → Fin n → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (i j : Fin n) : P i j ≤ rowSum P i :=
  Finset.single_le_sum (fun k _ => hP i k) (Finset.mem_univ j)

/-- (1a) Positive row sum: renormalized row sums to one. -/
theorem sum_renorm_of_pos {P : Fin n → Fin n → ℝ} {i : Fin n}
    (h : 0 < rowSum P i) : ∑ j, renorm P i j = 1 := by
  have hne : rowSum P i ≠ 0 := ne_of_gt h
  simp_rw [renorm_of_rowSum_ne_zero hne]
  rw [← Finset.sum_div]
  exact div_self hne

/-- (1b) Zero row sum: renormalized row is zero. -/
theorem renorm_eq_zero_of_rowSum_eq_zero {P : Fin n → Fin n → ℝ} {i j : Fin n}
    (h : rowSum P i = 0) : renorm P i j = 0 := by
  simp [renorm, h]

/-- (1c) Support is preserved when the row sum is positive. -/
theorem renorm_eq_zero_iff {P : Fin n → Fin n → ℝ} {i j : Fin n}
    (h : 0 < rowSum P i) : renorm P i j = 0 ↔ P i j = 0 := by
  rw [renorm_of_rowSum_ne_zero (ne_of_gt h)]
  exact div_eq_zero_iff.trans (or_iff_left (ne_of_gt h))

theorem support_renorm {P : Fin n → Fin n → ℝ} {i : Fin n}
    (h : 0 < rowSum P i) :
    Finset.univ.filter (fun j => renorm P i j ≠ 0)
      = Finset.univ.filter (fun j => P i j ≠ 0) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (renorm_eq_zero_iff h)

/-- (2) Rows supported on `T` with positive sum renormalize to stochastic
rows supported on `T` (the `delta_q` hypothesis shape). -/
theorem renorm_supported_stochastic {P : Fin n → Fin n → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {T : Finset (Fin n)} {i : Fin n}
    (hpos : 0 < rowSum P i)
    (hsupp : ∀ j ∉ T, P i j = 0) :
    (∀ j ∉ T, renorm P i j = 0) ∧ ∑ j ∈ T, renorm P i j = 1 := by
  constructor
  · intro j hj
    rw [renorm_of_rowSum_ne_zero (ne_of_gt hpos), hsupp j hj, zero_div]
  · have hsum : ∑ j, renorm P i j = ∑ j ∈ T, renorm P i j := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.subset_univ T)
      intro j _ hj
      rw [renorm_of_rowSum_ne_zero (ne_of_gt hpos), hsupp j hj, zero_div]
    rw [← hsum]
    exact sum_renorm_of_pos hpos

/-- Row-sum perturbation from a bounded differing-support set. -/
theorem abs_rowSum_sub_le {P P' : Fin n → Fin n → ℝ} {i : Fin n}
    {D : Finset (Fin n)} {eps : ℝ}
    (hdiff : ∀ k, |P' i k - P i k| ≤ eps)
    (hout : ∀ k ∉ D, P' i k = P i k) :
    |rowSum P' i - rowSum P i| ≤ D.card * eps := by
  have h1 : rowSum P' i - rowSum P i = ∑ k ∈ D, (P' i k - P i k) := by
    rw [rowSum, rowSum, ← Finset.sum_sub_distrib]
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ D)
    intro k _ hk
    rw [hout k hk, sub_self]
  rw [h1]
  calc |∑ k ∈ D, (P' i k - P i k)|
      ≤ ∑ k ∈ D, |P' i k - P i k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ D, eps := Finset.sum_le_sum fun k _ => hdiff k
    _ = D.card * eps := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Core perturbation estimate, in the two exact forms. -/
theorem renorm_perturbation_aux {P P' : Fin n → Fin n → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {i j : Fin n} {a eps s : ℝ}
    (ha : 0 < a) (heps : 0 ≤ eps)
    (hS : a ≤ rowSum P i) (hS' : a ≤ rowSum P' i)
    (hentry : |P' i j - P i j| ≤ eps)
    (hsumdiff : |rowSum P' i - rowSum P i| ≤ s * eps)
    (hs : 0 ≤ s) :
    |renorm P' i j - renorm P i j| ≤ eps / a + s * eps / a ∧
    (P i j ≤ 1 → |renorm P' i j - renorm P i j| ≤ eps / a + s * eps / a ^ 2) := by
  have hSpos : 0 < rowSum P i := lt_of_lt_of_le ha hS
  have hS'pos : 0 < rowSum P' i := lt_of_lt_of_le ha hS'
  rw [renorm_of_rowSum_ne_zero (ne_of_gt hS'pos),
    renorm_of_rowSum_ne_zero (ne_of_gt hSpos)]
  set S := rowSum P i with hSdef
  set S' := rowSum P' i with hS'def
  set x := P i j with hxdef
  set x' := P' i j with hx'def
  have hx : 0 ≤ x := hP i j
  have hxS : x ≤ S := entry_le_rowSum hP i j
  have hdecomp : x' / S' - x / S
      = (x' - x) / S' + x * (S - S') / (S' * S) := by
    field_simp
    ring
  have hterm1 : |(x' - x) / S'| ≤ eps / a := by
    rw [abs_div, abs_of_pos hS'pos]
    calc |x' - x| / S' ≤ eps / S' := by gcongr
      _ ≤ eps / a := by gcongr
  have hsdiff : |S - S'| ≤ s * eps := by
    have := hsumdiff
    rwa [abs_sub_comm] at this
  have hterm2gen : |x * (S - S') / (S' * S)| ≤ s * eps / a := by
    rw [abs_div, abs_mul, abs_of_nonneg hx, abs_mul, abs_of_pos hS'pos,
      abs_of_pos hSpos]
    have h1 : x * |S - S'| ≤ S * (s * eps) :=
      mul_le_mul hxS hsdiff (abs_nonneg _) hSpos.le
    have h2 : s * eps / a = (S * (s * eps)) / (S' * S) * (S' / a) := by
      field_simp
    rw [h2]
    calc x * |S - S'| / (S' * S) ≤ S * (s * eps) / (S' * S) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ S * (s * eps) / (S' * S) * (S' / a) :=
          le_mul_of_one_le_right (by positivity)
            ((one_le_div ha).mpr hS')
  constructor
  · calc |x' / S' - x / S|
        ≤ |(x' - x) / S'| + |x * (S - S') / (S' * S)| := by
          rw [hdecomp]; exact abs_add_le _ _
      _ ≤ eps / a + s * eps / a := add_le_add hterm1 hterm2gen
  · intro hx1
    have hterm2 : |x * (S - S') / (S' * S)| ≤ s * eps / a ^ 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hx, abs_mul, abs_of_pos hS'pos,
        abs_of_pos hSpos]
      have h1 : x * |S - S'| ≤ 1 * (s * eps) :=
        mul_le_mul hx1 hsdiff (abs_nonneg _) zero_le_one
      have h2 : s * eps / a ^ 2 = (1 * (s * eps)) / (a * a) := by
        rw [pow_two]; ring_nf
      rw [h2]
      gcongr
    calc |x' / S' - x / S|
        ≤ |(x' - x) / S'| + |x * (S - S') / (S' * S)| := by
          rw [hdecomp]; exact abs_add_le _ _
      _ ≤ eps / a + s * eps / a ^ 2 := add_le_add hterm1 hterm2

/-- (3) Perturbation, corrected general form `(s+1)*eps/a`, where `s`
bounds the card of the differing-support set `D` in row `i`. -/
theorem renorm_perturbation {P P' : Fin n → Fin n → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {i j : Fin n} {a eps : ℝ} {s : ℕ}
    {D : Finset (Fin n)}
    (ha : 0 < a) (heps : 0 ≤ eps)
    (hS : a ≤ rowSum P i) (hS' : a ≤ rowSum P' i)
    (hdiff : ∀ k, |P' i k - P i k| ≤ eps)
    (hout : ∀ k ∉ D, P' i k = P i k)
    (hcard : D.card ≤ s) :
    |renorm P' i j - renorm P i j| ≤ (s + 1) * eps / a := by
  have hsumdiff : |rowSum P' i - rowSum P i| ≤ s * eps := by
    refine le_trans (abs_rowSum_sub_le hdiff hout) ?_
    apply mul_le_mul_of_nonneg_right _ heps
    exact_mod_cast hcard
  have h := (renorm_perturbation_aux hP ha heps hS hS' (hdiff j) hsumdiff
    (Nat.cast_nonneg s)).1
  refine le_trans h (le_of_eq ?_)
  ring

/-- (3') Delegated form `eps/a + s*eps/a^2`, valid under entry bound
`P i j ≤ 1` (e.g. substochastic rows). -/
theorem renorm_perturbation_of_entry_le_one {P P' : Fin n → Fin n → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {i j : Fin n} {a eps : ℝ} {s : ℕ}
    {D : Finset (Fin n)}
    (ha : 0 < a) (heps : 0 ≤ eps)
    (hS : a ≤ rowSum P i) (hS' : a ≤ rowSum P' i)
    (hdiff : ∀ k, |P' i k - P i k| ≤ eps)
    (hout : ∀ k ∉ D, P' i k = P i k)
    (hcard : D.card ≤ s)
    (hx1 : P i j ≤ 1) :
    |renorm P' i j - renorm P i j| ≤ eps / a + s * eps / a ^ 2 := by
  have hsumdiff : |rowSum P' i - rowSum P i| ≤ s * eps := by
    refine le_trans (abs_rowSum_sub_le hdiff hout) ?_
    apply mul_le_mul_of_nonneg_right _ heps
    exact_mod_cast hcard
  exact (renorm_perturbation_aux hP ha heps hS hS' (hdiff j) hsumdiff
    (Nat.cast_nonneg s)).2 hx1

/-- (4a) Leak typing: if the row sum is `1 - leak` (positive), then
renormalization divides by `1 - leak`. -/
theorem renorm_eq_div_one_sub_leak {P : Fin n → Fin n → ℝ} {i j : Fin n}
    {leak : ℝ} (hsum : rowSum P i = 1 - leak) (hpos : 0 < 1 - leak) :
    renorm P i j = P i j / (1 - leak) := by
  rw [renorm_of_rowSum_ne_zero (by rw [hsum]; exact ne_of_gt hpos), hsum]

/-- (4b) Leak factor bound: `leak ≤ L < 1` gives factor `≤ 1/(1-L)`. -/
theorem leak_factor_le {leak L : ℝ} (hleak : leak ≤ L) (hL : L < 1)
    (hpos : 0 < 1 - leak) :
    1 / (1 - leak) ≤ 1 / (1 - L) :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

/-- (4c) Entrywise leak bound for nonnegative entries. -/
theorem renorm_le_of_leak {P : Fin n → Fin n → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {i j : Fin n} {leak L : ℝ}
    (hsum : rowSum P i = 1 - leak) (hleak : leak ≤ L) (hL : L < 1)
    (hpos : 0 < 1 - leak) :
    renorm P i j ≤ P i j / (1 - L) := by
  rw [renorm_eq_div_one_sub_leak hsum hpos]
  apply div_le_div_of_nonneg_left (hP i j) (by linarith) (by linarith)

end RenormAlgebra
