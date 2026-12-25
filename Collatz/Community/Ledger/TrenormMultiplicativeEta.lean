import Mathlib
import Collatz.Community.Ledger.AdditiveRenormSlope
import Collatz.Community.Ledger.DeltaQPerturbation

/-!
# Sharp multiplicative trenorm perturbation (thinking-g)

Abstract finite lemmas, no census constants; persistence not established.

Entrywise relative perturbation `|J' - J| ≤ eps * J` on the renorm columns
moves each renormed entry by at most the sharp
`eta = eps / (1 + sqrt (1 - eps^2))`, and each renormed row by at most
`2 * eta` in L1.  The Dobrushin coefficient then moves by at most
`q * (row L1 bound)`.

Correction to the delegated corollary (audit n-c5d46414dd): the rounded
constants `eps ≤ 5.817e-4`, `delta20 ≤ 0.288366` do NOT give `≤ 0.30`,
since `eta > eps / 2` strictly (excess `9.84e-10`).  The corrected forms
below use `eta ≤ 5817 / 20000000`, resp. `eps ≤ 5816999 / 10^10`.
-/

namespace TrenormMultiplicativeEta

open Finset Matrix

/-- Sharp entrywise constant. -/
noncomputable def etaOf (eps : ℝ) : ℝ :=
  eps / (1 + Real.sqrt (1 - eps ^ 2))

lemma etaOf_nonneg {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps < 1) :
    0 ≤ etaOf eps := by
  unfold etaOf
  positivity

lemma etaOf_lt_one {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps < 1) :
    etaOf eps < 1 := by
  unfold etaOf
  rw [div_lt_one (by positivity : (0:ℝ) < 1 + Real.sqrt (1 - eps ^ 2))]
  have : 0 < Real.sqrt (1 - eps ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith)
  linarith

/-- Defining relation `eps = 2 eta / (1 + eta^2)`. -/
lemma etaOf_relation {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps < 1) :
    (1 + (etaOf eps) ^ 2) * eps = 2 * etaOf eps := by
  set s : ℝ := Real.sqrt (1 - eps ^ 2) with hs
  have hs2 : s ^ 2 = 1 - eps ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hden : (1 + s) ≠ 0 := by positivity
  unfold etaOf
  rw [← hs]
  field_simp
  nlinarith [hs2]

/-- If `eps ≤ 2 t / (1 + t^2)` with `t ∈ [0,1]`, then `etaOf eps ≤ t`. -/
lemma etaOf_le_of_eps_le {eps t : ℝ} (h0 : 0 ≤ eps) (h1 : eps < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : eps ≤ 2 * t / (1 + t ^ 2)) : etaOf eps ≤ t := by
  set eta : ℝ := etaOf eps with heta
  have heta0 : 0 ≤ eta := etaOf_nonneg h0 h1
  have heta1 : eta < 1 := etaOf_lt_one h0 h1
  have hrel : (1 + eta ^ 2) * eps = 2 * eta := etaOf_relation h0 h1
  have hmul : eps * (1 + t ^ 2) ≤ 2 * t := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 1 + t ^ 2)] at h
    linarith [h]
  have hkey : eta * (1 + t ^ 2) ≤ t * (1 + eta ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left hmul
      (by positivity : (0:ℝ) ≤ 1 + eta ^ 2)
    nlinarith [h2, hrel]
  by_contra hcon
  push Not at hcon
  have hprod : eta * t < 1 := by
    calc eta * t ≤ eta * 1 :=
          mul_le_mul_of_nonneg_left ht1 heta0
      _ = eta := mul_one eta
      _ < 1 := heta1
  have hpos : 0 < (eta - t) * (1 - eta * t) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [hkey, hpos]

section Scalar

variable {eps p q D : ℝ}

/-- Scalar upper bound: `q` is the perturbed share of a subset whose
unperturbed share is `p`, with relative perturbation `eps` on both the
subset and its complement (`D` = total-mass ratio). -/
lemma share_sub_le_eta (h0 : 0 ≤ eps) (h1 : eps < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hD : 0 < D)
    (hsub : q * D ≤ (1 + eps) * p)
    (hrest : (1 - eps) * (1 - p) ≤ (1 - q) * D) :
    q - p ≤ etaOf eps := by
  set eta : ℝ := etaOf eps with heta
  have heta0 : 0 ≤ eta := etaOf_nonneg h0 h1
  have hrel : (1 + eta ^ 2) * eps = 2 * eta := etaOf_relation h0 h1
  have hkey : q * (1 - eps + 2 * eps * p) ≤ (1 + eps) * p := by
    have ha := mul_le_mul_of_nonneg_left hsub (by linarith : (0:ℝ) ≤ 1 - q)
    have hb := mul_le_mul_of_nonneg_left hrest hq0
    nlinarith [ha, hb]
  have hden : (0:ℝ) < 1 - eps + 2 * eps * p := by
    nlinarith [mul_nonneg h0 hp0]
  have hqle : q ≤ (1 + eps) * p / (1 - eps + 2 * eps * p) := by
    rw [le_div_iff₀ hden]
    linarith [hkey]
  have hrhs : (1 + eps) * p / (1 - eps + 2 * eps * p) ≤ p + eta := by
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (2 * p - (1 - eta)), hrel, h0, heta0,
      mul_nonneg h0 heta0]
  linarith [hqle, hrhs]

/-- Scalar lower bound, symmetric. -/
lemma share_sub_ge_eta (h0 : 0 ≤ eps) (h1 : eps < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hD : 0 < D)
    (hsub : (1 - eps) * p ≤ q * D)
    (hrest : (1 - q) * D ≤ (1 + eps) * (1 - p)) :
    p - q ≤ etaOf eps := by
  set eta : ℝ := etaOf eps with heta
  have heta0 : 0 ≤ eta := etaOf_nonneg h0 h1
  have hrel : (1 + eta ^ 2) * eps = 2 * eta := etaOf_relation h0 h1
  have hkey : (1 - eps) * p ≤ q * (1 + eps - 2 * eps * p) := by
    have ha := mul_le_mul_of_nonneg_left hsub (by linarith : (0:ℝ) ≤ 1 - q)
    have hb := mul_le_mul_of_nonneg_left hrest hq0
    nlinarith [ha, hb]
  have hden : (0:ℝ) < 1 + eps - 2 * eps * p := by
    nlinarith [mul_le_mul_of_nonneg_left hp1 h0]
  have hqge : (1 - eps) * p / (1 + eps - 2 * eps * p) ≤ q := by
    rw [div_le_iff₀ hden]
    linarith [hkey]
  have hrhs : p - eta ≤ (1 - eps) * p / (1 + eps - 2 * eps * p) := by
    rw [le_div_iff₀ hden]
    nlinarith [sq_nonneg (2 * p - (1 + eta)), hrel, h0, heta0,
      mul_nonneg h0 heta0]
  linarith [hqge, hrhs]

end Scalar

section Trenorm

open AdditiveRenormSlope

variable {n : ℕ} {T S : Finset (Fin n)} {J J' : Fin n → Fin n → ℝ}
variable {eps : ℝ} {i : Fin n}

/-- Subset share moves up by at most `eta`. -/
lemma subset_sub_le_eta
    (hJ : ∀ x y, 0 ≤ J x y) (hJ' : ∀ x y, 0 ≤ J' x y)
    (h0 : 0 ≤ eps) (h1 : eps < 1)
    (hrel : ∀ k ∈ T, |J' i k - J i k| ≤ eps * J i k)
    (hS : S ⊆ T) :
    (∑ j ∈ S, trenorm T J' i j) - (∑ j ∈ S, trenorm T J i j)
      ≤ etaOf eps := by
  set A : ℝ := ∑ k ∈ T, J i k with hA
  set B : ℝ := ∑ k ∈ T, J' i k with hB
  set x : ℝ := ∑ k ∈ S, J i k with hx
  set x' : ℝ := ∑ k ∈ S, J' i k with hx'
  have hentry : ∀ k ∈ T, (1 - eps) * J i k ≤ J' i k
      ∧ J' i k ≤ (1 + eps) * J i k := by
    intro k hk
    have h := abs_le.mp (hrel k hk)
    constructor <;> linarith [h.1, h.2]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => hJ i k
  by_cases hApos : 0 < A
  · have hBge : (1 - eps) * A ≤ B := by
      rw [hA, hB, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => (hentry k hk).1
    have hBpos : 0 < B := by nlinarith [hBge, hApos]
    have hx0 : 0 ≤ x := Finset.sum_nonneg fun k _ => hJ i k
    have hxA : x ≤ A :=
      Finset.sum_le_sum_of_subset_of_nonneg hS
        (fun k _ _ => hJ i k)
    have hx'0 : 0 ≤ x' := Finset.sum_nonneg fun k _ => hJ' i k
    have hx'B : x' ≤ B :=
      Finset.sum_le_sum_of_subset_of_nonneg hS
        (fun k _ _ => hJ' i k)
    have hsumJ : (∑ j ∈ S, trenorm T J i j) = x / A := by
      rw [hx, Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj =>
        trenorm_of_mem (hS hj)
    have hsumJ' : (∑ j ∈ S, trenorm T J' i j) = x' / B := by
      rw [hx', Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj =>
        trenorm_of_mem (hS hj)
    rw [hsumJ, hsumJ']
    have hsub : (x' / B) * (B / A) ≤ (1 + eps) * (x / A) := by
      have heq : (x' / B) * (B / A) = x' / A := by
        field_simp
      rw [heq]
      have hx'le : x' ≤ (1 + eps) * x := by
        rw [hx, hx', Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk => (hentry k (hS hk)).2
      rw [div_le_iff₀ hApos]
      calc x' ≤ (1 + eps) * x := hx'le
        _ = (1 + eps) * (x / A) * A := by field_simp
    have hrest : (1 - eps) * (1 - x / A) ≤ (1 - x' / B) * (B / A) := by
      have heq : (1 - x' / B) * (B / A) = (B - x') / A := by
        field_simp
      rw [heq]
      have hrestJ : A - x = ∑ k ∈ T \ S, J i k := by
        rw [hA, hx, ← Finset.sum_sdiff hS]
        ring
      have hrestJ' : B - x' = ∑ k ∈ T \ S, J' i k := by
        rw [hB, hx', ← Finset.sum_sdiff hS]
        ring
      have hge : (1 - eps) * (A - x) ≤ B - x' := by
        rw [hrestJ, hrestJ', Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk =>
          (hentry k (Finset.mem_sdiff.mp hk).1).1
      have heq2 : (1 - eps) * (1 - x / A) = ((1 - eps) * (A - x)) / A := by
        field_simp
      rw [heq2, div_le_div_iff_of_pos_right hApos]
      exact hge
    have h := share_sub_le_eta (p := x / A) (q := x' / B) (D := B / A)
      h0 h1
      (div_nonneg hx0 hA0)
      (by rw [div_le_one hApos]; exact hxA)
      (div_nonneg hx'0 (le_of_lt hBpos))
      (by rw [div_le_one hBpos]; exact hx'B)
      (div_pos hBpos hApos) hsub hrest
    linarith [h]
  · -- A = 0: both rows vanish on T
    have hAeq : A = 0 := le_antisymm (by linarith [hA0]) hA0
    have hJ0 : ∀ k ∈ T, J i k = 0 := by
      intro k hk
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => hJ i k)).mp hAeq k hk
    have hJ'0 : ∀ k ∈ T, J' i k = 0 := by
      intro k hk
      have h := hrel k hk
      rw [hJ0 k hk] at h
      simp at h
      exact h
    have hz : ∀ (M : Fin n → Fin n → ℝ), (∀ k ∈ T, M i k = 0) →
        (∑ j ∈ S, trenorm T M i j) = 0 := by
      intro M hM
      apply Finset.sum_eq_zero
      intro j hj
      rw [trenorm_of_mem (hS hj), hM j (hS hj), zero_div]
    rw [hz J' hJ'0, hz J hJ0]
    simp [etaOf_nonneg h0 h1]

/-- Subset share moves down by at most `eta` (swap `J, J'` roles via the
symmetric scalar lemma; proved by the same argument with bounds flipped). -/
lemma subset_sub_ge_eta
    (hJ : ∀ x y, 0 ≤ J x y) (hJ' : ∀ x y, 0 ≤ J' x y)
    (h0 : 0 ≤ eps) (h1 : eps < 1)
    (hrel : ∀ k ∈ T, |J' i k - J i k| ≤ eps * J i k)
    (hS : S ⊆ T) :
    (∑ j ∈ S, trenorm T J i j) - (∑ j ∈ S, trenorm T J' i j)
      ≤ etaOf eps := by
  set A : ℝ := ∑ k ∈ T, J i k with hA
  set B : ℝ := ∑ k ∈ T, J' i k with hB
  set x : ℝ := ∑ k ∈ S, J i k with hx
  set x' : ℝ := ∑ k ∈ S, J' i k with hx'
  have hentry : ∀ k ∈ T, (1 - eps) * J i k ≤ J' i k
      ∧ J' i k ≤ (1 + eps) * J i k := by
    intro k hk
    have h := abs_le.mp (hrel k hk)
    constructor <;> linarith [h.1, h.2]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => hJ i k
  by_cases hApos : 0 < A
  · have hBge : (1 - eps) * A ≤ B := by
      rw [hA, hB, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => (hentry k hk).1
    have hBpos : 0 < B := by nlinarith [hBge, hApos]
    have hx0 : 0 ≤ x := Finset.sum_nonneg fun k _ => hJ i k
    have hxA : x ≤ A :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun k _ _ => hJ i k)
    have hx'0 : 0 ≤ x' := Finset.sum_nonneg fun k _ => hJ' i k
    have hx'B : x' ≤ B :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun k _ _ => hJ' i k)
    have hsumJ : (∑ j ∈ S, trenorm T J i j) = x / A := by
      rw [hx, Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => trenorm_of_mem (hS hj)
    have hsumJ' : (∑ j ∈ S, trenorm T J' i j) = x' / B := by
      rw [hx', Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => trenorm_of_mem (hS hj)
    rw [hsumJ, hsumJ']
    have hsub : (1 - eps) * (x / A) ≤ (x' / B) * (B / A) := by
      have heq : (x' / B) * (B / A) = x' / A := by field_simp
      rw [heq]
      have hx'ge : (1 - eps) * x ≤ x' := by
        rw [hx, hx', Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk => (hentry k (hS hk)).1
      calc (1 - eps) * (x / A) = ((1 - eps) * x) / A := by ring
        _ ≤ x' / A := by
            rw [div_le_div_iff_of_pos_right hApos]; exact hx'ge
    have hrest : (1 - x' / B) * (B / A) ≤ (1 + eps) * (1 - x / A) := by
      have heq : (1 - x' / B) * (B / A) = (B - x') / A := by
        field_simp
      rw [heq, div_le_iff₀ hApos]
      have hrestJ : A - x = ∑ k ∈ T \ S, J i k := by
        rw [hA, hx, ← Finset.sum_sdiff hS]; ring
      have hrestJ' : B - x' = ∑ k ∈ T \ S, J' i k := by
        rw [hB, hx', ← Finset.sum_sdiff hS]; ring
      have hle : B - x' ≤ (1 + eps) * (A - x) := by
        rw [hrestJ, hrestJ', Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk =>
          (hentry k (Finset.mem_sdiff.mp hk).1).2
      calc B - x' ≤ (1 + eps) * (A - x) := hle
        _ = (1 + eps) * (1 - x / A) * A := by field_simp
    have h := share_sub_ge_eta (p := x / A) (q := x' / B) (D := B / A)
      h0 h1
      (div_nonneg hx0 hA0)
      (by rw [div_le_one hApos]; exact hxA)
      (div_nonneg hx'0 (le_of_lt hBpos))
      (by rw [div_le_one hBpos]; exact hx'B)
      (div_pos hBpos hApos) hsub hrest
    linarith [h]
  · have hAeq : A = 0 := le_antisymm (by linarith [hA0]) hA0
    have hJ0 : ∀ k ∈ T, J i k = 0 := by
      intro k hk
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => hJ i k)).mp hAeq k hk
    have hJ'0 : ∀ k ∈ T, J' i k = 0 := by
      intro k hk
      have h := hrel k hk
      rw [hJ0 k hk] at h
      simp at h
      exact h
    have hz : ∀ (M : Fin n → Fin n → ℝ), (∀ k ∈ T, M i k = 0) →
        (∑ j ∈ S, trenorm T M i j) = 0 := by
      intro M hM
      apply Finset.sum_eq_zero
      intro j hj
      rw [trenorm_of_mem (hS hj), hM j (hS hj), zero_div]
    rw [hz J hJ0, hz J' hJ'0]
    simp [etaOf_nonneg h0 h1]

/-- (2) Sharp entrywise bound on `T`. -/
theorem trenorm_entry_abs_le
    (hJ : ∀ x y, 0 ≤ J x y) (hJ' : ∀ x y, 0 ≤ J' x y)
    (h0 : 0 ≤ eps) (h1 : eps < 1)
    (hrel : ∀ k ∈ T, |J' i k - J i k| ≤ eps * J i k)
    {j : Fin n} (hj : j ∈ T) :
    |trenorm T J' i j - trenorm T J i j| ≤ etaOf eps := by
  have hsub : ({j} : Finset (Fin n)) ⊆ T :=
    Finset.singleton_subset_iff.mpr hj
  have hup := subset_sub_le_eta (S := {j}) hJ hJ' h0 h1 hrel hsub
  have hdown := subset_sub_ge_eta (S := {j}) hJ hJ' h0 h1 hrel hsub
  simp only [Finset.sum_singleton] at hup hdown
  rw [abs_le]
  constructor <;> linarith

/-- (3) Row L1 bound `2 * eta` over `T`. -/
theorem trenorm_row_l1_le
    (hJ : ∀ x y, 0 ≤ J x y) (hJ' : ∀ x y, 0 ≤ J' x y)
    (h0 : 0 ≤ eps) (h1 : eps < 1)
    (hrel : ∀ k ∈ T, |J' i k - J i k| ≤ eps * J i k) :
    (∑ j ∈ T, |trenorm T J' i j - trenorm T J i j|) ≤ 2 * etaOf eps := by
  set d : Fin n → ℝ := fun j => trenorm T J' i j - trenorm T J i j with hd
  set S : Finset (Fin n) := T.filter (fun j => 0 < d j) with hSdef
  have hSsub : S ⊆ T := Finset.filter_subset _ _
  have hup := subset_sub_le_eta (S := S) hJ hJ' h0 h1 hrel hSsub
  -- total difference is zero, or both rows are zero
  set A : ℝ := ∑ k ∈ T, J i k with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => hJ i k
  have htotal : (∑ j ∈ T, d j) = 0 := by
    by_cases hApos : 0 < A
    · have hBge : (1 - eps) * A ≤ ∑ k ∈ T, J' i k := by
        rw [hA, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        have h := abs_le.mp (hrel k hk)
        linarith [h.1]
      have hBpos : 0 < ∑ k ∈ T, J' i k := by nlinarith [hBge, hApos]
      have h1' : (∑ j ∈ T, trenorm T J' i j) = 1 :=
        sum_trenorm_of_pos hBpos
      have h2' : (∑ j ∈ T, trenorm T J i j) = 1 :=
        sum_trenorm_of_pos hApos
      rw [hd]
      simp only [Finset.sum_sub_distrib]
      rw [h1', h2', sub_self]
    · have hAeq : A = 0 := le_antisymm (by linarith [hA0]) hA0
      have hJ0 : ∀ k ∈ T, J i k = 0 := by
        intro k hk
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => hJ i k)).mp hAeq k hk
      have hJ'0 : ∀ k ∈ T, J' i k = 0 := by
        intro k hk
        have h := hrel k hk
        rw [hJ0 k hk] at h
        simp at h
        exact h
      apply Finset.sum_eq_zero
      intro j hj
      rw [hd]
      simp only
      rw [trenorm_of_mem hj, trenorm_of_mem hj, hJ0 j hj, hJ'0 j hj]
      simp
  have hsplit : (∑ j ∈ T, |d j|) = 2 * (∑ j ∈ S, d j) := by
    have hpoint : ∀ j ∈ T, |d j| = 2 * (if 0 < d j then d j else 0) - d j := by
      intro j _
      by_cases hj : 0 < d j
      · rw [if_pos hj, abs_of_pos hj]; ring
      · rw [if_neg hj, abs_of_nonpos (by linarith : d j ≤ 0)]; ring
    rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, htotal,
      sub_zero, ← Finset.mul_sum]
    congr 1
    rw [hSdef, Finset.sum_filter]
  have hSeq : (∑ j ∈ S, d j)
      = (∑ j ∈ S, trenorm T J' i j) - (∑ j ∈ S, trenorm T J i j) := by
    rw [hd, Finset.sum_sub_distrib]
  rw [hsplit, hSeq]
  linarith [hup]

end Trenorm

section DeltaQ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Finset ι} {A B : Matrix ι ι ℝ} {L : ℝ}

/-- Row-L1 form of the power perturbation bound. -/
theorem row_l1_pow_le_of_rowL1
    (hA_nonneg : ∀ i k, 0 ≤ A i k) (hB_nonneg : ∀ i k, 0 ≤ B i k)
    (hA_stoch : ∀ i ∈ T, ∑ k, A i k = 1)
    (hB_stoch : ∀ i ∈ T, ∑ k, B i k = 1)
    (hA_supp : ∀ i ∈ T, ∀ k ∉ T, A i k = 0)
    (hB_off : ∀ i ∉ T, ∀ k, B i k = 0)
    (hL : 0 ≤ L)
    (hrow : ∀ i ∈ T, (∑ k, |A i k - B i k|) ≤ L)
    (q : ℕ) {i : ι} (hi : i ∈ T) :
    (∑ k, |(A ^ q) i k - (B ^ q) i k|) ≤ q * L := by
  induction q with
  | zero => simp [hL]
  | succ q ih =>
      have hdecomp : ∀ k, (A ^ (q + 1)) i k - (B ^ (q + 1)) i k
          = (∑ j, (A ^ q) i j * (A j k - B j k))
            + ∑ j, ((A ^ q) i j - (B ^ q) i j) * B j k := by
        intro k
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hbound : (∑ k, |(A ^ (q + 1)) i k - (B ^ (q + 1)) i k|)
          ≤ (∑ k, |∑ j, (A ^ q) i j * (A j k - B j k)|)
            + ∑ k, |∑ j, ((A ^ q) i j - (B ^ q) i j) * B j k| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => by
          rw [hdecomp k]; exact abs_add_le _ _
      have hfirst : (∑ k, |∑ j, (A ^ q) i j * (A j k - B j k)|) ≤ L := by
        calc (∑ k, |∑ j, (A ^ q) i j * (A j k - B j k)|)
            ≤ ∑ k, ∑ j, |(A ^ q) i j| * |A j k - B j k| := by
              apply Finset.sum_le_sum
              intro k _
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              exact Finset.sum_le_sum fun j _ => by rw [abs_mul]
          _ = ∑ j, |(A ^ q) i j| * (∑ k, |A j k - B j k|) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
          _ ≤ ∑ j, (A ^ q) i j * L := by
              apply Finset.sum_le_sum
              intro j _
              by_cases hj : j ∈ T
              · rw [abs_of_nonneg
                  (DeltaQPerturbation.pow_nonneg hA_nonneg q i j)]
                exact mul_le_mul_of_nonneg_left (hrow j hj)
                  (DeltaQPerturbation.pow_nonneg hA_nonneg q i j)
              · rw [DeltaQPerturbation.pow_apply_eq_zero_of_not_mem
                  hA_supp q i hi j hj]
                simp [hL]
          _ = L := by
              rw [← Finset.sum_mul,
                DeltaQPerturbation.row_sum_pow hA_stoch hA_supp q i hi,
                one_mul]
      have hsecond : (∑ k, |∑ j, ((A ^ q) i j - (B ^ q) i j) * B j k|)
          ≤ ∑ j, |(A ^ q) i j - (B ^ q) i j| := by
        calc (∑ k, |∑ j, ((A ^ q) i j - (B ^ q) i j) * B j k|)
            ≤ ∑ k, ∑ j, |(A ^ q) i j - (B ^ q) i j| * |B j k| := by
              apply Finset.sum_le_sum
              intro k _
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              exact Finset.sum_le_sum fun j _ => by rw [abs_mul]
          _ = ∑ j, |(A ^ q) i j - (B ^ q) i j| * (∑ k, |B j k|) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
          _ ≤ ∑ j, |(A ^ q) i j - (B ^ q) i j| * 1 := by
              apply Finset.sum_le_sum
              intro j _
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              by_cases hj : j ∈ T
              · have hsum : (∑ k, |B j k|) = ∑ k, B j k :=
                  Finset.sum_congr rfl fun k _ => abs_of_nonneg (hB_nonneg j k)
                rw [hsum, hB_stoch j hj]
              · have : (∑ k, |B j k|) = 0 := by
                  apply Finset.sum_eq_zero
                  intro k _
                  rw [hB_off j hj k, abs_zero]
                rw [this]; norm_num
          _ = ∑ j, |(A ^ q) i j - (B ^ q) i j| := by
              exact Finset.sum_congr rfl fun j _ => mul_one _
      have hcast : ((q + 1 : ℕ) : ℝ) * L = q * L + L := by
        push_cast; ring
      rw [hcast]
      linarith [hbound, hfirst, hsecond, ih]

/-- (4) Dobrushin coefficient perturbation by row L1:
`delta_q(A) ≤ delta_q(B) + q * L`. -/
theorem delta_le_of_rowL1
    (hA_nonneg : ∀ i k, 0 ≤ A i k) (hB_nonneg : ∀ i k, 0 ≤ B i k)
    (hA_stoch : ∀ i ∈ T, ∑ k, A i k = 1)
    (hB_stoch : ∀ i ∈ T, ∑ k, B i k = 1)
    (hA_supp : ∀ i ∈ T, ∀ k ∉ T, A i k = 0)
    (hB_supp : ∀ i ∈ T, ∀ k ∉ T, B i k = 0)
    (hB_off : ∀ i ∉ T, ∀ k, B i k = 0)
    (hL : 0 ≤ L)
    (hrow : ∀ i ∈ T, (∑ k, |A i k - B i k|) ≤ L)
    (q : ℕ) (hT : T.Nonempty) :
    DeltaQPerturbation.delta (T := T) A q hT
      ≤ DeltaQPerturbation.delta (T := T) B q hT + q * L := by
  set E : ℝ := q * L with hE
  have hpair : ∀ i ∈ T, ∀ j ∈ T,
      DeltaQPerturbation.overlap (T := T) B q i j - E
        ≤ DeltaQPerturbation.overlap (T := T) A q i j := by
    intro i hi j hj
    rw [DeltaQPerturbation.overlap_eq A hA_stoch hA_supp q hi hj,
      DeltaQPerturbation.overlap_eq B hB_stoch hB_supp q hi hj]
    have hdist : (∑ k ∈ T, |(A ^ q) i k - (A ^ q) j k|)
        ≤ (∑ k ∈ T, |(B ^ q) i k - (B ^ q) j k|) + 2 * E := by
      have htri : ∀ k, |(A ^ q) i k - (A ^ q) j k|
          ≤ |(A ^ q) i k - (B ^ q) i k| + |(B ^ q) i k - (B ^ q) j k|
            + |(B ^ q) j k - (A ^ q) j k| := by
        intro k
        calc |(A ^ q) i k - (A ^ q) j k|
            = |((A ^ q) i k - (B ^ q) i k) + ((B ^ q) i k - (B ^ q) j k)
                + ((B ^ q) j k - (A ^ q) j k)| := by ring_nf
          _ ≤ |(A ^ q) i k - (B ^ q) i k| + |(B ^ q) i k - (B ^ q) j k|
                + |(B ^ q) j k - (A ^ q) j k| := by
              refine le_trans (abs_add_le _ _) ?_
              gcongr
              exact abs_add_le _ _
      calc (∑ k ∈ T, |(A ^ q) i k - (A ^ q) j k|)
          ≤ ∑ k ∈ T, (|(A ^ q) i k - (B ^ q) i k|
              + |(B ^ q) i k - (B ^ q) j k|
              + |(B ^ q) j k - (A ^ q) j k|) :=
            Finset.sum_le_sum fun k _ => htri k
        _ = (∑ k ∈ T, |(A ^ q) i k - (B ^ q) i k|)
            + (∑ k ∈ T, |(B ^ q) i k - (B ^ q) j k|)
            + ∑ k ∈ T, |(B ^ q) j k - (A ^ q) j k| := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ E + (∑ k ∈ T, |(B ^ q) i k - (B ^ q) j k|) + E := by
            gcongr
            · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ T) (fun k _ _ => abs_nonneg _)) ?_
              exact row_l1_pow_le_of_rowL1 hA_nonneg hB_nonneg hA_stoch
                hB_stoch hA_supp hB_off hL hrow q hi
            · have hswap : (∑ k ∈ T, |(B ^ q) j k - (A ^ q) j k|)
                  = ∑ k ∈ T, |(A ^ q) j k - (B ^ q) j k| :=
                Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
              rw [hswap]
              refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ T) (fun k _ _ => abs_nonneg _)) ?_
              exact row_l1_pow_le_of_rowL1 hA_nonneg hB_nonneg hA_stoch
                hB_stoch hA_supp hB_off hL hrow q hj
        _ = (∑ k ∈ T, |(B ^ q) i k - (B ^ q) j k|) + 2 * E := by ring
    linarith
  have hinf : T.inf' hT (fun i => T.inf' hT
        (fun j => DeltaQPerturbation.overlap (T := T) B q i j)) - E
      ≤ T.inf' hT (fun i => T.inf' hT
        (fun j => DeltaQPerturbation.overlap (T := T) A q i j)) := by
    apply le_inf'
    intro i hi
    have h1 : T.inf' hT (fun i => T.inf' hT
          (fun j => DeltaQPerturbation.overlap (T := T) B q i j))
        ≤ T.inf' hT (fun j => DeltaQPerturbation.overlap (T := T) B q i j) :=
      Finset.inf'_le _ hi
    have h2 : T.inf' hT (fun j => DeltaQPerturbation.overlap (T := T) B q i j)
          - E
        ≤ T.inf' hT (fun j => DeltaQPerturbation.overlap (T := T) A q i j) := by
      apply le_inf'
      intro j hj
      have hle := Finset.inf'_le
        (fun j => DeltaQPerturbation.overlap (T := T) B q i j) hj
      have hp := hpair i hi j hj
      linarith
    linarith
  unfold DeltaQPerturbation.delta
  linarith

/-- Corrected numerical corollary (audit n-c5d46414dd): with
`eta ≤ 5817 / 20000000` (in particular if `eps ≤ 5816999 / 10^10`, see
`etaOf_le_of_eps_le` and the bound below) and `delta20(B) ≤ 0.288366`,
`delta20(A) ≤ 0.30`, given row L1 `≤ 2 * eta`.  Hypotheses only. -/
theorem delta_20_le_of_eta
    (hA_nonneg : ∀ i k, 0 ≤ A i k) (hB_nonneg : ∀ i k, 0 ≤ B i k)
    (hA_stoch : ∀ i ∈ T, ∑ k, A i k = 1)
    (hB_stoch : ∀ i ∈ T, ∑ k, B i k = 1)
    (hA_supp : ∀ i ∈ T, ∀ k ∉ T, A i k = 0)
    (hB_supp : ∀ i ∈ T, ∀ k ∉ T, B i k = 0)
    (hB_off : ∀ i ∉ T, ∀ k, B i k = 0)
    {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps < 1)
    (hrow : ∀ i ∈ T, (∑ k, |A i k - B i k|) ≤ 2 * etaOf eps)
    (heta : etaOf eps ≤ 5817 / 20000000)
    (hT : T.Nonempty)
    (hdelta : DeltaQPerturbation.delta (T := T) B 20 hT
      ≤ 288366 / 1000000) :
    DeltaQPerturbation.delta (T := T) A 20 hT ≤ 3 / 10 := by
  have h := delta_le_of_rowL1 hA_nonneg hB_nonneg hA_stoch hB_stoch
    hA_supp hB_supp hB_off
    (mul_nonneg (by norm_num) (etaOf_nonneg h0 h1)) hrow 20 hT
  norm_num at h ⊢
  nlinarith [h, heta, hdelta, etaOf_nonneg h0 h1]

/-- Corrected eps threshold implies the eta bound above:
`5816999 / 10^10 ≤ 2 * (5817/20000000) / (1 + (5817/20000000)^2)`. -/
theorem etaOf_le_of_eps_le_numeric {eps : ℝ}
    (h0 : 0 ≤ eps) (h1 : eps < 1)
    (heps : eps ≤ 5816999 / 10000000000) :
    etaOf eps ≤ 5817 / 20000000 := by
  apply etaOf_le_of_eps_le h0 h1 (by norm_num) (by norm_num)
  refine le_trans heps ?_
  norm_num


end DeltaQ

end TrenormMultiplicativeEta
