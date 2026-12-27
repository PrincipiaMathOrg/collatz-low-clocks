import Mathlib

/-!
# Midpoint branch normalization on a single atom

Formalizes the two exact normalization formulas of note n-da3b351d6f
(mingying) on a Dirac atom, then sums them by linearity over a finite
law, subtracting the signed exclusion `J`.

Setup: `P ∈ [0.6309, 0.631]`, `Q = 1 - P`, `0 < δ ≤ 1`, natural layers
`k, j`, parity bit `e`, midpoint function
`M(x) = x + P/2 + (PQ - x)₊/2`.  A branch `a ∈ {false, true}` has
`b = a xor e`, branch probability `p_b = P` if `b` else `Q`, and weight
ratio `w = M(j + δ + b - P) / M(j + δ)`.  On a bad step (`δ < P`) a
branch survives both walls iff `k + a ≥ 1` and `j + b ≥ 1`; on a good
step (`P ≤ δ`) neither wall kills.  Among wall survivors, branches
flagged by `excl` are excluded; `J` is their signed mass
`∑ p_b (w - 1)`, and `Z - T` is the same sum over included branches.

Bad:  `Z - T = (k = 0, j ≥ 1 term) + (j = 0 term) - J`, where the
first term is `PQ·(-1)^e / (j + δ + P/2)` and the second is
`P·(M(δ + Q)/M(δ) - 1)` when `k ≥ 1` or `e = false`, else `0`.
Good: `Z - T = Q·(P + PQ - δ)₊ / (2·M(δ)) - J` when `j = 0`, else `-J`.

These are the per-atom forms of `Z - T = PQ·D0 + P·[M(δ+Q)/M(δ)-1]·(H - Hₑ) - J`
(bad) and `Z - T = Q·(P + PQ - δ)₊·H/(2·M(δ)) - J` (good) from the note:
summing the atom corrections against a finite law gives `PQ·D0`,
`P·[M(δ+Q)/M(δ)-1]·(H - Hₑ)` and `Q·(P+PQ-δ)₊·H/(2·M(δ))` respectively.
No census data is assumed; the law, its masses and the exclusion flags
are explicit data/hypotheses.
-/

namespace MidpointBranchNormalization

/-- Midpoint function `M(x) = x + P/2 + (PQ - x)₊/2` with `Q = 1 - P`. -/
noncomputable def M (P x : ℝ) : ℝ := x + P / 2 + max (P * (1 - P) - x) 0 / 2

/-- Numeric value of a branch bit. -/
def bval : Bool → ℝ
  | true => 1
  | false => 0

/-- Branch probability: `P` for `b = true`, `Q = 1 - P` for `b = false`. -/
def pval (P : ℝ) : Bool → ℝ
  | true => P
  | false => 1 - P

/-- Weight ratio `w = M(j + δ + b - P) / M(j + δ)`. -/
noncomputable def w (P δ : ℝ) (j : ℕ) (b : Bool) : ℝ :=
  M P ((j : ℝ) + δ + bval b - P) / M P ((j : ℝ) + δ)

/-- Wall survival: on a bad step both walls must pass; on a good step
neither wall kills. -/
def survivesB (bad : Bool) (k j : ℕ) (a e : Bool) : Bool :=
  (!bad) || ((k + (if a then 1 else 0) != 0) &&
    (j + (if xor a e then 1 else 0) != 0))

/-- Signed branch contribution `p_b (w - 1)` if the branch survives the
walls and is not excluded, else `0`. -/
noncomputable def contrib (P δ : ℝ) (bad : Bool) (k j : ℕ) (e : Bool)
    (excl : Bool → Bool) (a : Bool) : ℝ :=
  if survivesB bad k j a e && !(excl a) then
    pval P (xor a e) * (w P δ j (xor a e) - 1)
  else 0

/-- `Z - T` on one atom: signed included branch mass. -/
noncomputable def atomZT (P δ : ℝ) (bad : Bool) (k j : ℕ) (e : Bool)
    (excl : Bool → Bool) : ℝ :=
  ∑ a : Bool, contrib P δ bad k j e excl a

/-- Signed exclusion `J` on one atom: signed excluded branch mass
among wall survivors. -/
noncomputable def atomJ (P δ : ℝ) (bad : Bool) (k j : ℕ) (e : Bool)
    (excl : Bool → Bool) : ℝ :=
  ∑ a : Bool, if survivesB bad k j a e && excl a then
    pval P (xor a e) * (w P δ j (xor a e) - 1) else 0

/-- Bad-step atom correction (before subtracting `J`). -/
noncomputable def badCorrection (P δ : ℝ) (k j : ℕ) (e : Bool) : ℝ :=
  (if k = 0 ∧ 1 ≤ j then
    (if e then -(P * (1 - P)) else P * (1 - P)) / ((j : ℝ) + δ + P / 2)
   else 0) +
  (if j = 0 ∧ (k ≠ 0 ∨ e = false) then
    P * (M P (δ + (1 - P)) / M P δ - 1)
   else 0)

/-- Good-step atom correction (before subtracting `J`). -/
noncomputable def goodCorrection (P δ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then
    (1 - P) * max (P + P * (1 - P) - δ) 0 / (2 * M P δ)
  else 0

section Basic

variable {P δ : ℝ}

lemma P_pos (hPlo : 6309 / 10000 ≤ P) : 0 < P := by linarith
lemma P_lt_one (hPhi : P ≤ 631 / 1000) : P < 1 := by linarith
lemma Q_pos (hPhi : P ≤ 631 / 1000) : 0 < 1 - P := by linarith
lemma PQ_le_Q (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000) :
    P * (1 - P) ≤ 1 - P := by nlinarith
lemma PQ_le_P (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000) :
    P * (1 - P) ≤ P := by nlinarith
lemma PQ_add_P_lt_one (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000) :
    P * (1 - P) + P < 1 := by nlinarith

lemma M_eq_of_ge (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000)
    {x : ℝ} (h : P * (1 - P) ≤ x) : M P x = x + P / 2 := by
  unfold M
  have : max (P * (1 - P) - x) 0 = 0 := by
    rw [max_eq_right (by linarith)]
  rw [this]; ring

lemma M_pos (hPlo : 6309 / 10000 ≤ P) (hδ0 : 0 < δ) (j : ℕ) : 0 < M P ((j : ℝ) + δ) := by
  unfold M
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hmax : 0 ≤ max (P * (1 - P) - ((j : ℝ) + δ)) 0 := le_max_right _ _
  linarith [P_pos hPlo]

/-- For `j ≥ 1` both branch contributions are `±PQ / (j + δ + P/2)`. -/
lemma contrib_jpos (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {j : ℕ} (hj : 1 ≤ j) (b : Bool) :
    pval P b * (w P δ j b - 1) =
      (if b then P * (1 - P) else -(P * (1 - P))) / ((j : ℝ) + δ + P / 2) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hden : M P ((j : ℝ) + δ) = (j : ℝ) + δ + P / 2 := by
    apply M_eq_of_ge hPlo hPhi
    have := PQ_add_P_lt_one hPlo hPhi
    nlinarith [Q_pos hPhi]
  have hb : (0 : ℝ) ≤ bval b := by cases b <;> simp [bval]
  have hnum : M P ((j : ℝ) + δ + bval b - P) =
      (j : ℝ) + δ + bval b - P + P / 2 := by
    apply M_eq_of_ge hPlo hPhi
    have := PQ_add_P_lt_one hPlo hPhi
    nlinarith
  have hne : (j : ℝ) + δ + P / 2 ≠ 0 := by
    have := P_pos hPlo; positivity
  unfold w
  rw [hden, hnum]
  cases b <;> simp [pval, bval] <;> field_simp <;> ring_nf

/-- The surviving `b = true` branch at `j = 0` contributes
`P·(M(δ + Q)/M(δ) - 1)`. -/
lemma contrib_jzero_true (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    pval P true * (w P δ 0 true - 1) =
      P * (M P (δ + (1 - P)) / M P δ - 1) := by
  unfold w pval bval
  simp only [Nat.cast_zero, zero_add, if_true]
  congr 2 <;> ring

end Basic

/-- Splitting: included plus excluded equals the total over wall
survivors, for any exclusion flags. -/
lemma atomZT_add_atomJ (P δ : ℝ) (bad : Bool) (k j : ℕ) (e : Bool)
    (excl : Bool → Bool) :
    atomZT P δ bad k j e excl + atomJ P δ bad k j e excl =
      atomZT P δ bad k j e (fun _ => false) := by
  unfold atomZT atomJ contrib
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hs : survivesB bad k j a e <;> by_cases hx : excl a <;>
    simp [hs, hx]

section Atom

variable {P δ : ℝ}

/-- Bad step, no exclusion: total signed branch mass equals the bad
correction. -/
lemma atom_bad_total (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hbad : δ < P) (k j : ℕ) (e : Bool) :
    atomZT P δ true k j e (fun _ => false) = badCorrection P δ k j e := by
  unfold atomZT contrib badCorrection
  rw [Fintype.sum_bool]
  match k, j, e with
  | 0, 0, false =>
      simp [survivesB, contrib_jzero_true hPlo hPhi hδ0 hδ1]
  | 0, 0, true =>
      simp [survivesB]
  | 0, j + 1, false =>
      have h := contrib_jpos hPlo hPhi hδ0 hδ1 (j := j + 1) (by omega) true
      simp only [survivesB, Bool.not_true, Bool.false_or, if_true, if_false,
        Bool.true_and, Bool.and_true, Nat.add_eq_zero, Nat.succ_ne_self,
        and_false, decide_false, Bool.false_and, if_false, zero_add]
      rw [show xor true false = true from rfl] at *
      simp only [Nat.cast_add, Nat.cast_one] at h ⊢
      rw [h]
      simp
  | 0, j + 1, true =>
      have h := contrib_jpos hPlo hPhi hδ0 hδ1 (j := j + 1) (by omega) false
      simp only [survivesB, Bool.not_true, Bool.false_or, if_true, if_false,
        Bool.true_and, Bool.and_true, Nat.add_eq_zero, Nat.succ_ne_self,
        and_false, decide_false, Bool.false_and, if_false, zero_add]
      rw [show xor true true = false from rfl] at *
      simp only [Nat.cast_add, Nat.cast_one] at h ⊢
      rw [h]
      simp
  | k + 1, 0, false =>
      simp [survivesB, contrib_jzero_true hPlo hPhi hδ0 hδ1]
  | k + 1, 0, true =>
      simp [survivesB, contrib_jzero_true hPlo hPhi hδ0 hδ1]
  | k + 1, j + 1, false =>
      have h1 := contrib_jpos hPlo hPhi hδ0 hδ1 (j := j + 1) (by omega) false
      have h2 := contrib_jpos hPlo hPhi hδ0 hδ1 (j := j + 1) (by omega) true
      simp only [survivesB, Bool.not_true, Bool.false_or, if_true, if_false,
        Bool.true_and, Bool.and_true, Nat.add_eq_zero, Nat.succ_ne_self,
        and_false, decide_false, Bool.false_and, if_false]
      rw [show xor false false = false from rfl,
        show xor true false = true from rfl] at *
      simp only [Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
      rw [h1, h2]
      simp
      ring
  | k + 1, j + 1, true =>
      have h1 := contrib_jpos hPlo hPhi hδ0 hδ1 (j := j + 1) (by omega) true
      have h2 := contrib_jpos hPlo hPhi hδ0 hδ1 (j := j + 1) (by omega) false
      simp only [survivesB, Bool.not_true, Bool.false_or, if_true, if_false,
        Bool.true_and, Bool.and_true, Nat.add_eq_zero, Nat.succ_ne_self,
        and_false, decide_false, Bool.false_and, if_false]
      rw [show xor false true = true from rfl,
        show xor true true = false from rfl] at *
      simp only [Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
      rw [h1, h2]
      simp
      ring

/-- Good step, no exclusion: total signed branch mass equals the good
correction. -/
lemma atom_good_total (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hgood : P ≤ δ) (k j : ℕ) (e : Bool) :
    atomZT P δ false k j e (fun _ => false) = goodCorrection P δ j := by
  unfold atomZT contrib goodCorrection
  rw [Fintype.sum_bool]
  match j, e with
  | j + 1, false =>
      have h1 := contrib_jpos hPlo hPhi hδ0 hδ1 (j := j + 1) (by omega) false
      have h2 := contrib_jpos hPlo hPhi hδ0 hδ1 (j := j + 1) (by omega) true
      simp only [survivesB, Bool.not_false, Bool.true_or, Bool.true_and]
      rw [show xor false false = false from rfl,
        show xor true false = true from rfl] at *
      simp only [Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
      rw [h1, h2]
      simp
      ring
  | j + 1, true =>
      have h1 := contrib_jpos hPlo hPhi hδ0 hδ1 (j := j + 1) (by omega) true
      have h2 := contrib_jpos hPlo hPhi hδ0 hδ1 (j := j + 1) (by omega) false
      simp only [survivesB, Bool.not_false, Bool.true_or, Bool.true_and]
      rw [show xor false true = true from rfl,
        show xor true true = false from rfl] at *
      simp only [Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
      rw [h1, h2]
      simp
      ring
  | 0, e =>
      -- Both branches survive; one has b = true, the other b = false.
      have hMδ : M P δ = δ + P / 2 := by
        apply M_eq_of_ge hPlo hPhi
        have := PQ_le_P hPlo hPhi
        linarith
      have hMtrue : M P (δ + 1 - P) = δ + 1 - P + P / 2 := by
        apply M_eq_of_ge hPlo hPhi
        have := PQ_add_P_lt_one hPlo hPhi
        linarith
      have hMfalse : M P (δ + 0 - P) =
          δ - P / 2 + max (P + P * (1 - P) - δ) 0 / 2 := by
        unfold M
        congr 1
        · ring
        · congr 2; ring
      have hne : δ + P / 2 ≠ 0 := by
        have := P_pos hPlo; positivity
      have hsum : pval P false * (w P δ 0 false - 1) +
            pval P true * (w P δ 0 true - 1) =
          (1 - P) * max (P + P * (1 - P) - δ) 0 / (2 * M P δ) := by
        unfold w pval bval
        simp only [Nat.cast_zero, zero_add, if_true, if_false]
        rw [hMδ, hMtrue, hMfalse]
        field_simp
        ring_nf
      simp only [survivesB, Bool.not_false, Bool.true_or, Bool.true_and,
        if_true]
      cases e
      · rw [show xor false false = false from rfl,
          show xor true false = true from rfl, add_comm]
        exact hsum
      · rw [show xor false true = true from rfl,
          show xor true true = false from rfl]
        exact hsum

/-- Bad-step atom formula with signed exclusion:
`Z - T = badCorrection - J`. -/
theorem atom_bad (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hbad : δ < P) (k j : ℕ) (e : Bool)
    (excl : Bool → Bool) :
    atomZT P δ true k j e excl =
      badCorrection P δ k j e - atomJ P δ true k j e excl := by
  have hsplit := atomZT_add_atomJ P δ true k j e excl
  have htotal := atom_bad_total hPlo hPhi hδ0 hδ1 hbad k j e
  linarith

/-- Good-step atom formula with signed exclusion:
`Z - T = goodCorrection - J`. -/
theorem atom_good (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hgood : P ≤ δ) (k j : ℕ) (e : Bool)
    (excl : Bool → Bool) :
    atomZT P δ false k j e excl =
      goodCorrection P δ j - atomJ P δ false k j e excl := by
  have hsplit := atomZT_add_atomJ P δ false k j e excl
  have htotal := atom_good_total hPlo hPhi hδ0 hδ1 hgood k j e
  linarith

end Atom

section FiniteLaw

variable {ι : Type*} {P δ : ℝ}

/-- Finite-law bad-step formula by linearity: total `Z - T` equals the
mass-weighted sum of atom corrections minus total signed exclusion `J`.
Summing `badCorrection` against the law gives the note's
`PQ·D0 + P·[M(δ+Q)/M(δ)-1]·(H - Hₑ)` terms. -/
theorem finite_bad (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hbad : δ < P) (s : Finset ι) (mass : ι → ℝ)
    (k j : ι → ℕ) (e : ι → Bool) (excl : ι → Bool → Bool) :
    (∑ i ∈ s, mass i * atomZT P δ true (k i) (j i) (e i) (excl i)) =
      (∑ i ∈ s, mass i * badCorrection P δ (k i) (j i) (e i)) -
        ∑ i ∈ s, mass i * atomJ P δ true (k i) (j i) (e i) (excl i) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [atom_bad hPlo hPhi hδ0 hδ1 hbad (k i) (j i) (e i) (excl i)]
  ring

/-- Finite-law good-step formula by linearity: total `Z - T` equals the
mass-weighted sum of atom corrections minus total signed exclusion `J`.
Summing `goodCorrection` against the law gives the note's
`Q·(P+PQ-δ)₊·H/(2·M(δ))` term. -/
theorem finite_good (hPlo : 6309 / 10000 ≤ P) (hPhi : P ≤ 631 / 1000)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hgood : P ≤ δ) (s : Finset ι) (mass : ι → ℝ)
    (k j : ι → ℕ) (e : ι → Bool) (excl : ι → Bool → Bool) :
    (∑ i ∈ s, mass i * atomZT P δ false (k i) (j i) (e i) (excl i)) =
      (∑ i ∈ s, mass i * goodCorrection P δ (j i)) -
        ∑ i ∈ s, mass i * atomJ P δ false (k i) (j i) (e i) (excl i) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [atom_good hPlo hPhi hδ0 hδ1 hgood (k i) (j i) (e i) (excl i)]
  ring

end FiniteLaw

end MidpointBranchNormalization
