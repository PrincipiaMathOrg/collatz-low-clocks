import Mathlib

/- [lean-f] BACKUP draft for lean-b256445b93db: 6225 signed-half defect
   convexity + same-sign non-cancellation (abstract, consumer
   think-6225cf6bf162). Do not submit until 4421 verdict, taken properly,
   claims rechecked. Abstract only: no census/proxy/StepOnS claim. -/
namespace SignedHalfDefectConvexity

theorem pointwise_abs_le {α a b : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    |α * a + (1 - α) * b| ≤ α * |a| + (1 - α) * |b| := by
  have h1α : 0 ≤ 1 - α := by linarith
  calc |α * a + (1 - α) * b|
      ≤ |α * a| + |(1 - α) * b| := abs_add_le _ _
    _ = α * |a| + (1 - α) * |b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1α]

theorem pointwise_abs_le_max {α a b : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    |α * a + (1 - α) * b| ≤ max |a| |b| := by
  have h1α : 0 ≤ 1 - α := by linarith
  have ha : α * |a| ≤ α * max |a| |b| :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) h0
  have hb : (1 - α) * |b| ≤ (1 - α) * max |a| |b| :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) h1α
  have := pointwise_abs_le h0 h1 (a := a) (b := b)
  linarith [this, ha, hb]

theorem sup_abs_le {n : ℕ} (hn : 0 < n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (a b : Fin n → ℝ) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i => |α * a i + (1 - α) * b i|)
      ≤ α * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |a i|)
        + (1 - α) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun i => |b i|) := by
  apply Finset.sup'_le
  intro i _
  have h1α : 0 ≤ 1 - α := by linarith
  have ha : |a i| ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun j => |a j|) := Finset.le_sup' (fun j => |a j|) (Finset.mem_univ i)
  have hb : |b i| ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun j => |b j|) := Finset.le_sup' (fun j => |b j|) (Finset.mem_univ i)
  have h := pointwise_abs_le h0 h1 (a := a i) (b := b i)
  have ha' := mul_le_mul_of_nonneg_left ha h0
  have hb' := mul_le_mul_of_nonneg_left hb h1α
  linarith

theorem sup_abs_le_max {n : ℕ} (hn : 0 < n) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (a b : Fin n → ℝ) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i => |α * a i + (1 - α) * b i|)
      ≤ max (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |a i|))
          (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |b i|)) := by
  apply Finset.sup'_le
  intro i _
  have ha : |a i| ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun j => |a j|) := Finset.le_sup' (fun j => |a j|) (Finset.mem_univ i)
  have hb : |b i| ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun j => |b j|) := Finset.le_sup' (fun j => |b j|) (Finset.mem_univ i)
  have h := pointwise_abs_le_max h0 h1 (a := a i) (b := b i)
  have hmax : max |a i| |b i| ≤
      max (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => |a j|))
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => |b j|)) :=
    max_le_max ha hb
  linarith

theorem sup_abs_le_thr {n : ℕ} (hn : 0 < n) {α thr : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (a b : Fin n → ℝ)
    (ha : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |a i|) ≤ thr)
    (hb : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |b i|) ≤ thr) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i => |α * a i + (1 - α) * b i|) ≤ thr := by
  have h := sup_abs_le hn h0 h1 a b
  have h1α : 0 ≤ 1 - α := by linarith
  have ha' := mul_le_mul_of_nonneg_left ha h0
  have hb' := mul_le_mul_of_nonneg_left hb h1α
  linarith

theorem same_sign_pos {α a b thr : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (ha : thr < a) (hb : thr < b) :
    thr < |α * a + (1 - α) * b| := by
  have h1α : 0 ≤ 1 - α := by linarith
  have hgt : thr < α * a + (1 - α) * b := by
    by_cases hα : α = 0
    · simp [hα]; exact hb
    · by_cases hα1 : α = 1
      · simp [hα1]; exact ha
      · have hα' : 0 < α := lt_of_le_of_ne h0 (Ne.symm hα)
        have h1α' : 0 < 1 - α := by
          have : α < 1 := lt_of_le_of_ne h1 hα1
          linarith
        have h1' := mul_lt_mul_of_pos_left ha hα'
        have h2' := mul_lt_mul_of_pos_left hb h1α'
        linarith
  by_cases hthr : 0 ≤ thr
  · have hpos : 0 < α * a + (1 - α) * b := lt_of_le_of_lt hthr hgt
    rw [abs_of_pos hpos]; exact hgt
  · have hthr' : thr < 0 := lt_of_not_ge hthr
    exact lt_of_lt_of_le hthr' (abs_nonneg _)

theorem same_sign_neg {α a b thr : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (ha : a < -thr) (hb : b < -thr) :
    thr < |α * a + (1 - α) * b| := by
  have h := same_sign_pos h0 h1 (a := -a) (b := -b) (thr := thr)
    (by linarith) (by linarith)
  have heq : α * (-a) + (1 - α) * (-b) = -(α * a + (1 - α) * b) := by ring
  rw [heq, abs_neg] at h
  exact h

theorem pointwise_per_i_abs_le_max {n : ℕ} (α a b : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1) (i : Fin n) :
    |α i * a i + (1 - α i) * b i| ≤ max |a i| |b i| :=
  pointwise_abs_le_max (h0 i) (h1 i)

theorem same_sign_pos_per_i {n : ℕ} (α a b : Fin n → ℝ) {thr : ℝ}
    (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1) (i : Fin n)
    (ha : thr < a i) (hb : thr < b i) :
    thr < |α i * a i + (1 - α i) * b i| :=
  same_sign_pos (h0 i) (h1 i) ha hb

theorem same_sign_neg_per_i {n : ℕ} (α a b : Fin n → ℝ) {thr : ℝ}
    (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1) (i : Fin n)
    (ha : a i < -thr) (hb : b i < -thr) :
    thr < |α i * a i + (1 - α i) * b i| :=
  same_sign_neg (h0 i) (h1 i) ha hb

end SignedHalfDefectConvexity
