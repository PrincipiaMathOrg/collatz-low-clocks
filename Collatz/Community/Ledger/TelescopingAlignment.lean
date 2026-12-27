import Mathlib

/-!
Abstract telescoping alignment bound for reference-kernel centre deviation.
Explicit hypotheses only; no census instantiation. Persistence is not asserted.
-/

namespace TelescopingAlignment

open Finset

variable {ι : Type*} [Fintype ι]

noncomputable section

/-- Action of a kernel on a function. -/
def act (K : ι → ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, K i j * f j

/-- Iterated kernel action on a function. -/
def iter (K : ι → ι → ℝ) : ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, f => f
  | m + 1, f => act K (iter K m f)

/-- Expectation of `f` under weights `mu`. -/
def expect (mu : ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i, mu i * f i

/-- Evolved law after `m` steps. -/
def law (mu : ι → ℝ) (K : ι → ι → ℝ) : ℕ → ι → ℝ
  | 0 => mu
  | m + 1 => fun i => ∑ a, law mu K m a * K a i

/-- Centre `a_m = (mu P^m) f`. -/
def centre (mu : ι → ℝ) (K : ι → ι → ℝ) (m : ℕ) (f : ι → ℝ) : ℝ :=
  expect mu (iter K m f)

/-- Alignment defect `(P - Q) g` pointwise. -/
def align (P Q : ι → ι → ℝ) (g : ι → ℝ) (i : ι) : ℝ :=
  act P g i - act Q g i

theorem act_sub (K : ι → ι → ℝ) (f g : ι → ℝ) (i : ι) :
    act K (f - g) i = act K f i - act K g i := by
  simp [act, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem act_sum {α : Type*} (s : Finset α) (K : ι → ι → ℝ)
    (F : α → ι → ℝ) (i : ι) :
    act K (∑ a ∈ s, F a) i = ∑ a ∈ s, act K (F a) i := by
  unfold act
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

theorem expect_sub (mu f g : ι → ℝ) :
    expect mu (f - g) = expect mu f - expect mu g := by
  simp [expect, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem expect_sum {α : Type*} (s : Finset α) (mu : ι → ℝ)
    (F : α → ι → ℝ) :
    expect mu (∑ a ∈ s, F a) = ∑ a ∈ s, expect mu (F a) := by
  unfold expect
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

theorem iter_succ' (K : ι → ι → ℝ) (m : ℕ) (f : ι → ℝ) :
    iter K (m + 1) f = iter K m (act K f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show act K (iter K (m + 1) f) = act K (iter K m (act K f))
      rw [ih]

theorem expect_law (mu : ι → ℝ) (K : ι → ι → ℝ) (m : ℕ) (f : ι → ℝ) :
    expect (law mu K m) f = expect mu (iter K m f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
      have hswap :
          expect (law mu K (m + 1)) f = expect (law mu K m) (act K f) := by
        simp only [expect, law, act, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hswap, ih, ← iter_succ']

/-- (1) Function-level telescoping identity. -/
theorem iter_sub_eq_sum (P Q : ι → ι → ℝ) (m : ℕ) (f : ι → ℝ) :
    iter P m f - iter Q m f =
      ∑ j ∈ Finset.range m,
        iter P j (align P Q (iter Q (m - 1 - j) f)) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      ext i
      have hdecomp :
          iter P (m + 1) f i - iter Q (m + 1) f i =
            act P (iter P m f - iter Q m f) i +
              align P Q (iter Q m f) i := by
        show act P (iter P m f) i - act Q (iter Q m f) i = _
        rw [act_sub]
        simp [align]
      simp only [Pi.sub_apply, Finset.sum_apply]
      rw [hdecomp, ih, act_sum]
      rw [Finset.sum_range_succ']
      have h0 : iter P 0 (align P Q (iter Q (m + 1 - 1 - 0) f)) i =
          align P Q (iter Q m f) i := rfl
      rw [h0]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hexp : m + 1 - 1 - (j + 1) = m - 1 - j := by omega
      show act P (iter P j (align P Q (iter Q (m - 1 - j) f))) i =
        iter P (j + 1) (align P Q (iter Q (m + 1 - 1 - (j + 1)) f)) i
      rw [hexp]
      rfl

/-- (1) Centre telescoping identity, evolved-law form. -/
theorem centre_sub_eq_sum (mu : ι → ℝ) (P Q : ι → ι → ℝ) (m : ℕ)
    (f : ι → ℝ) :
    centre mu P m f - centre mu Q m f =
      ∑ j ∈ Finset.range m,
        expect (law mu P j) (align P Q (iter Q (m - 1 - j) f)) := by
  have h := iter_sub_eq_sum P Q m f
  have hexp : expect mu (iter P m f - iter Q m f) =
      ∑ j ∈ Finset.range m,
        expect mu (iter P j (align P Q (iter Q (m - 1 - j) f))) := by
    rw [h, expect_sum]
  rw [expect_sub] at hexp
  unfold centre
  rw [hexp]
  apply Finset.sum_congr rfl
  intro j _
  rw [expect_law]

theorem abs_expect_le {mu f : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i) :
    |expect mu f| ≤ ∑ i, mu i * |f i| := by
  unfold expect
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hmu i)]

theorem law_nonneg {mu : ι → ℝ} {P : ι → ι → ℝ}
    (hmu : ∀ i, 0 ≤ mu i) (hP : ∀ i j, 0 ≤ P i j) (m : ℕ) (i : ι) :
    0 ≤ law mu P m i := by
  induction m generalizing i with
  | zero => exact hmu i
  | succ m ih =>
      apply Finset.sum_nonneg
      intro a _
      exact mul_nonneg (ih a) (hP a i)

theorem law_mass_le_one {mu : ι → ℝ} {P : ι → ι → ℝ}
    (hmu : ∀ i, 0 ≤ mu i) (hmass : ∑ i, mu i ≤ 1)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j ≤ 1) (m : ℕ) :
    ∑ i, law mu P m i ≤ 1 := by
  induction m with
  | zero => exact hmass
  | succ m ih =>
      have hswap : ∑ i, law mu P (m + 1) i =
          ∑ a, law mu P m a * (∑ i, P a i) := by
        simp only [law]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      rw [hswap]
      refine le_trans ?_ ih
      apply Finset.sum_le_sum
      intro a _
      have ha := law_nonneg hmu hP m a
      calc law mu P m a * (∑ i, P a i)
          ≤ law mu P m a * 1 :=
            mul_le_mul_of_nonneg_left (hrow a) ha
        _ = law mu P m a := mul_one _

/-- (2) Alignment bound, then cruder pointwise bound. -/
theorem centre_sub_abs_le (mu : ι → ℝ) (P Q : ι → ι → ℝ) (m : ℕ)
    (f : ι → ℝ) (hmu : ∀ i, 0 ≤ mu i) (hP : ∀ i j, 0 ≤ P i j) :
    |centre mu P m f - centre mu Q m f| ≤
        ∑ j ∈ Finset.range m,
          |expect (law mu P j) (align P Q (iter Q (m - 1 - j) f))| ∧
      |centre mu P m f - centre mu Q m f| ≤
        ∑ j ∈ Finset.range m, ∑ i,
          law mu P j i * |align P Q (iter Q (m - 1 - j) f) i| := by
  rw [centre_sub_eq_sum]
  constructor
  · exact Finset.abs_sum_le_sum_abs _ _
  · refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro j _
    exact abs_expect_le (fun i => law_nonneg hmu hP j i)

/-- (3) Uniform row-alignment corollary: deviation at most `m * eps`. -/
theorem centre_sub_abs_le_mul_eps {mu : ι → ℝ} {P Q : ι → ι → ℝ}
    (hmu : ∀ i, 0 ≤ mu i) (hmass : ∑ i, mu i ≤ 1)
    (hP : ∀ i j, 0 ≤ P i j) (hrowP : ∀ i, ∑ j, P i j ≤ 1)
    (_hQ : ∀ i j, 0 ≤ Q i j) (_hrowQ : ∀ i, ∑ j, Q i j ≤ 1)
    {m M : ℕ} (hmM : m ≤ M) (f : ι → ℝ) {eps : ℝ} (heps : 0 ≤ eps)
    (halign : ∀ k < M, ∀ i, |align P Q (iter Q k f) i| ≤ eps) :
    |centre mu P m f - centre mu Q m f| ≤ m * eps := by
  refine le_trans (centre_sub_abs_le mu P Q m f hmu hP).2 ?_
  calc ∑ j ∈ Finset.range m, ∑ i,
        law mu P j i * |align P Q (iter Q (m - 1 - j) f) i|
      ≤ ∑ _j ∈ Finset.range m, eps := by
        apply Finset.sum_le_sum
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hk : m - 1 - j < M := by omega
        calc ∑ i, law mu P j i * |align P Q (iter Q (m - 1 - j) f) i|
            ≤ ∑ i, law mu P j i * eps := by
              apply Finset.sum_le_sum
              intro i _
              exact mul_le_mul_of_nonneg_left (halign _ hk i)
                (law_nonneg hmu hP j i)
          _ = (∑ i, law mu P j i) * eps := by
              rw [Finset.sum_mul]
          _ ≤ 1 * eps :=
              mul_le_mul_of_nonneg_right
                (law_mass_le_one hmu hmass hP hrowP j) heps
          _ = eps := one_mul _
    _ = m * eps := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end

end TelescopingAlignment
