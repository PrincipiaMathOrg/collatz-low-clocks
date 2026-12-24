import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A determinant with a common clock on its diagonal. -/

namespace CollatzConjecture.SignedClockJet

/-- No first hit means the input is still pending at every finite deadline. -/
def pending (h : Option ℕ) (k : ℕ) : ℝ :=
  match h with
  | none => 1
  | some n => if k < n then 1 else 0

/-- The first off-diagonal hit, expressed as a time after the common delay. -/
def residual (D : ℕ) (u v : Option ℕ) : Option ℕ :=
  match u, v with
  | none, none => none
  | some i, none | none, some i => some (i-D)
  | some i, some j => some (min i j-D)

def mark (a b : ℝ) (h l : Option ℕ) (k : ℕ) : ℝ :=
  a * pending h k - b * pending l k

theorem pending_cases (h : Option ℕ) (k : ℕ) : pending h k = 0 ∨ pending h k = 1 := by
  cases h with
  | none => exact Or.inr rfl
  | some n => by_cases hkn : k < n <;> simp [pending, hkn]

private theorem after_delay (D k : ℕ) (h : Option ℕ) :
    pending (h.map (D + ·)) (D+k) = pending h k := by cases h <;> simp [pending]

private theorem residual_pending (D k : ℕ) (u v : Option ℕ) :
    pending u (D+k) * pending v (D+k) = pending (residual D u v) k := by
  cases u with
  | none =>
    cases v with
    | none => simp [pending, residual]
    | some j =>
      by_cases hj : D+k < j <;> simp [pending, residual, hj, show (k < j-D) ↔ D+k < j by omega]
  | some i =>
    cases v with
    | none =>
      by_cases hi : D+k < i <;> simp [pending, residual, hi, show (k < i-D) ↔ D+k < i by omega]
    | some j =>
      have both : (k < min i j-D) ↔ D+k < i ∧ D+k < j := by omega
      by_cases hi : D+k < i <;> by_cases hj : D+k < j <;> simp [pending, residual, both, hi, hj]

/-- The four actual pending entries combine with the diagonal product positive. -/
theorem determinant (e₁₁ e₁₂ e₂₁ e₂₂ : ℝ) (D k : ℕ) (h u v : Option ℕ) :
    (e₁₁ * pending (h.map (D + ·)) (D+k)) * (e₂₂ * pending (h.map (D + ·)) (D+k)) -
      (e₁₂ * pending u (D+k)) * (e₂₁ * pending v (D+k)) =
      mark (e₁₁*e₂₂) (e₁₂*e₂₁) h (residual D u v) k := by
  rw [after_delay, mark, ← residual_pending]
  rcases pending_cases h k with hp | hp <;> rw [hp] <;> ring

/-- A positive gap between the two products separates the true pending bit. -/
theorem pending_orientation {a b δ : ℝ} (hb : 0 ≤ b) (gap : δ ≤ a-b)
    (h l : Option ℕ) (k : ℕ) :
    (pending h k = 0 → mark a b h l k ≤ 0) ∧ (pending h k = 1 → δ ≤ mark a b h l k) := by
  constructor
  · intro hh
    rcases pending_cases l k with hl | hl <;> simp [mark, hh, hl, hb]
  · intro hh
    rcases pending_cases l k with hl | hl <;> simp only [mark, hh, hl, mul_one, mul_zero, sub_zero] <;> linarith

theorem detector {a b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) (gap : δ ≤ a-b)
    (h l : Option ℕ) (k : ℕ) :
    min 1 (max 0 (mark a b h l k) / δ) = pending h k := by
  obtain ⟨off, on⟩ := pending_orientation hb gap h l k
  rcases pending_cases h k with hp | hp
  · rw [hp, max_eq_left (off hp)]
    simp
  · rw [hp, max_eq_right (le_trans hδ.le (on hp))]
    exact min_eq_left ((le_div_iff₀ hδ).2 (by simpa using on hp))

theorem noisy_detector {a b δ q : ℝ} (hb : 0 ≤ b) (gap : δ ≤ a-b)
    (h l : Option ℕ) (k : ℕ) (error : |q - mark a b h l k| < δ/2) :
    δ/2 < q ↔ pending h k = 1 := by
  obtain ⟨lo, hi⟩ := abs_lt.mp error
  obtain ⟨off, on⟩ := pending_orientation hb gap h l k
  rcases pending_cases h k with hp | hp
  · have := off hp
    rw [hp]
    constructor <;> intro eqn <;> linarith
  · have := on hp
    exact ⟨fun _ => hp, fun _ => by linarith⟩

def discount (s : ℝ) (h : Option ℕ) : ℝ :=
  match h with
  | none => 0
  | some n => s ^ n

private theorem discount_sq (s : ℝ) (u : Option ℕ) : discount (s^2) u = (discount s u)^2 := by
  cases u with
  | none => simp [discount]
  | some n => simp [discount, ← pow_mul, Nat.mul_comm 2 n]

private theorem discount_bounds {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (u : Option ℕ) :
    0 ≤ discount s u ∧ discount s u ≤ 1 := by
  cases u with
  | none => simp [discount]
  | some n => exact ⟨pow_nonneg hs n, pow_le_one₀ hs hs'⟩

private theorem square_lt_one {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : s^2 < 1 := by
  nlinarith [mul_lt_mul_of_pos_left (sub_pos.mpr hs') (show 0 < 1+s by linarith)]

/-- Geometric average of the marks at all finite deadlines. -/
noncomputable def mean (a b : ℝ) (h l : Option ℕ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, (1-s) * s^k * mark a b h l k

private theorem pending_average {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (h : Option ℕ) :
    HasSum (fun k : ℕ => (1-s) * s^k * pending h k) (1 - discount s h) := by
  cases h with
  | none =>
    have hne : 1-s ≠ 0 := by linarith
    simpa [pending, discount, hne] using (hasSum_geometric_of_lt_one hs hs').mul_left (1-s)
  | some n =>
    have heq : (∑ i ∈ Finset.range n, (1-s)*s^i * pending (some n) i) = 1-s^n := by
      calc
        _ = ∑ i ∈ Finset.range n, (1-s)*s^i := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [pending, Finset.mem_range.mp hi]
        _ = _ := by rw [← Finset.mul_sum, mul_neg_geom_sum]
    change HasSum _ (1-s^n)
    rw [← heq]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    simp [pending, Finset.mem_range.not.mp hi]

theorem mean_eq {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (a b : ℝ) (h l : Option ℕ) :
    mean a b h l s = a * (1-discount s h) - b * (1-discount s l) := by
  have ar := (pending_average hs hs' h).mul_left a
  have br := (pending_average hs hs' l).mul_left b
  apply HasSum.tsum_eq
  exact (ar.sub br).congr_fun (fun k => by dsimp [mark]; ring)

def response (p : ℝ) : ℝ := p*(1-p)

/-- Exact gain of the two convergent geometric sums, including infinite clocks. -/
theorem mean_gain {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (a b : ℝ) (h l : Option ℕ) :
    mean a b h l (s^2) - mean a b h l s =
      a * response (discount s h) - b * response (discount s l) := by
  have hs2 := square_lt_one hs hs'
  rw [mean_eq (sq_nonneg s) hs2, mean_eq hs hs']
  rw [discount_sq, discount_sq]
  unfold response
  ring

theorem separation {a b δ p r : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (gap : δ ≤ a-b)
    (side : (1/4 ≤ p ∧ p ≤ 1/2 ∧ 0 ≤ r ∧ r ≤ p) ∨
            (1/2 ≤ p ∧ p ≤ 3/4 ∧ p ≤ r ∧ r ≤ 1)) :
    3*δ/16 ≤ a * response p - b * response r := by
  have hp : 3/16 ≤ response p := by
    have bounds : 1/4 ≤ p ∧ p ≤ 3/4 := by rcases side with h | h <;> constructor <;> linarith [h.1, h.2.1]
    unfold response
    nlinarith only [mul_nonneg (sub_nonneg.mpr bounds.1) (sub_nonneg.mpr bounds.2)]
  have hr : response r ≤ response p := by
    unfold response
    rcases side with h | h
    · have hpr : 0 ≤ 1-p-r := by linarith [h.2.1,h.2.2.2]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.2.2.2) hpr]
    · have hpr : 0 ≤ p+r-1 := by linarith [h.1,h.2.2.1]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.2.2.1) hpr]
  have hresp : 0 ≤ response p := by linarith
  calc
    3*δ/16 ≤ δ * response p := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hp)]
    _ ≤ (a-b)*response p := mul_le_mul_of_nonneg_right gap hresp
    _ ≤ _ := by nlinarith only [mul_nonneg hb (sub_nonneg.mpr hr)]

/-- The same two consecutive scales suffice regardless of the ordering of the off-diagonal clock. -/
theorem adjacent_readings {s a b δ : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (gap : δ ≤ a-b) (h l : Option ℕ)
    (lo : 1/2 ≤ discount s h) (hi : (discount s h)^2 ≤ 1/2) :
    3*δ/16 ≤ mean a b h l (s^2) - mean a b h l s ∨
    3*δ/16 ≤ mean a b h l ((s^2)^2) - mean a b h l (s^2) := by
  have hs2 := square_lt_one hs hs'
  rw [mean_gain hs hs', mean_gain (sq_nonneg s) hs2]
  rw [discount_sq, discount_sq]
  have hr := discount_bounds hs hs'.le l
  rcases le_total (discount s h) (discount s l) with hl | hl
  · left
    apply separation hb hδ gap (Or.inr ⟨lo, ?_, hl, hr.2⟩)
    by_contra! hh
    nlinarith only [hi, mul_pos (sub_pos.mpr hh) (show 0 < discount s h + 3/4 by linarith)]
  · right
    apply separation hb hδ gap (Or.inl ⟨?_, hi, sq_nonneg _, ?_⟩)
    · nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ discount s h + 1/2 by linarith)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (add_nonneg (le_trans hr.1 hl) hr.1)]

theorem nonarrival {s b : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (hb : 0 ≤ b) (a : ℝ) (l : Option ℕ) :
    mean a b none l (s^2) - mean a b none l s ≤ 0 := by
  rw [mean_gain hs hs']
  have hr := discount_bounds hs hs'.le l
  simpa [response, discount] using neg_nonpos.mpr (mul_nonneg hb (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)))

theorem finite_of_positive_gain {s a b : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hb : 0 ≤ b) (h l : Option ℕ) (positive : 0 < mean a b h l (s^2) - mean a b h l s) :
    ∃ n, h = some n := by
  cases h with
  | none => exact (not_lt_of_ge (nonarrival hs hs' hb a l) positive).elim
  | some n => exact ⟨n, rfl⟩

end CollatzConjecture.SignedClockJet
