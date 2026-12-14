import Mathlib

/-! Collatz–Wielandt bracket for monotone positively homogeneous
operators (note n-f8098bd7da): if `lo • V ≤ T V ≤ hi • V` for `V > 0`,
then `lo^n • V ≤ T^[n] V ≤ hi^n • V`; and `lo > 1` excludes any
positive potential `W` with `T W ≤ W` (finite state space). -/
namespace CollatzConjecture.WielandtBracket

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {T : (ι → ℝ) → (ι → ℝ)}

/-- Monotone: `x ≤ y → T x ≤ T y` pointwise. -/
def MonotoneOp (T : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ x y, (∀ i, x i ≤ y i) → ∀ i, T x i ≤ T y i

/-- Positively homogeneous: `T (c • x) = c • T x` for `c ≥ 0`. -/
def HomogeneousOp (T : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ (c : ℝ) (x : ι → ℝ), 0 ≤ c → T (c • x) = c • T x

theorem iterate_lower (hmono : MonotoneOp T) (hhom : HomogeneousOp T)
    {V : ι → ℝ} {lo : ℝ} (hlo : 0 ≤ lo)
    (h : ∀ i, lo * V i ≤ T V i) (n : ℕ) (i : ι) :
    lo ^ n * V i ≤ T^[n] V i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 : ∀ j, lo ^ n * (lo * V j) ≤ lo ^ n * T V j :=
      fun j => mul_le_mul_of_nonneg_left (h j) (pow_nonneg hlo n)
    have h2 : T (lo ^ n • V) i ≤ T (T^[n] V) i := by
      apply hmono
      intro j
      simpa [Pi.smul_apply, smul_eq_mul] using ih j
    have h3 : T (lo ^ n • V) = lo ^ n • T V :=
      hhom _ _ (pow_nonneg hlo n)
    have h4 := h1 i
    rw [h3] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    calc lo ^ (n + 1) * V i = lo ^ n * (lo * V i) := by ring
      _ ≤ lo ^ n * T V i := h4
      _ ≤ T (T^[n] V) i := h2

theorem iterate_upper (hmono : MonotoneOp T) (hhom : HomogeneousOp T)
    {V : ι → ℝ} {hi : ℝ} (hhi : 0 ≤ hi)
    (h : ∀ i, T V i ≤ hi * V i) (n : ℕ) (i : ι) :
    T^[n] V i ≤ hi ^ n * V i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h2 : T (T^[n] V) i ≤ T (hi ^ n • V) i := by
      apply hmono
      intro j
      simpa [Pi.smul_apply, smul_eq_mul] using ih j
    have h3 : T (hi ^ n • V) = hi ^ n • T V :=
      hhom _ _ (pow_nonneg hhi n)
    rw [h3] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    calc T (T^[n] V) i ≤ hi ^ n * T V i := h2
      _ ≤ hi ^ n * (hi * V i) :=
          mul_le_mul_of_nonneg_left (h i) (pow_nonneg hhi n)
      _ = hi ^ (n + 1) * V i := by ring

/-- If `lo > 1` and `lo • V ≤ T V` for `V > 0`, no positive potential
`W` satisfies `T W ≤ W`. -/
theorem no_potential_of_lo_gt_one (hmono : MonotoneOp T)
    (hhom : HomogeneousOp T)
    {V W : ι → ℝ} {lo : ℝ} (hlo : 1 < lo)
    (hV : ∀ i, 0 < V i) (hW : ∀ i, 0 < W i)
    (hloV : ∀ i, lo * V i ≤ T V i)
    (hpot : ∀ i, T W i ≤ W i) : False := by
  -- Choose i₀ minimizing W i / V i; set c = W i₀ / V i₀ > 0, c • V ≤ W.
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i => W i / V i) ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
  set c := W i₀ / V i₀ with hc
  have hcpos : 0 < c := div_pos (hW i₀) (hV i₀)
  have hcV : ∀ i, c * V i ≤ W i := by
    intro i
    have hmin := hi₀ i (Finset.mem_univ i)
    exact (le_div_iff₀ (hV i)).mp hmin
  have hstep : c * (lo * V i₀) ≤ W i₀ := by
    calc c * (lo * V i₀) ≤ c * T V i₀ :=
          mul_le_mul_of_nonneg_left (hloV i₀) (le_of_lt hcpos)
      _ = T (c • V) i₀ := by
          rw [hhom c V (le_of_lt hcpos)]
          simp [Pi.smul_apply, smul_eq_mul]
      _ ≤ T W i₀ := hmono _ _ (fun i => by
          simpa [Pi.smul_apply, smul_eq_mul] using hcV i) i₀
      _ ≤ W i₀ := hpot i₀
  have hci : c * V i₀ = W i₀ := by
    rw [hc, div_mul_cancel₀ _ (ne_of_gt (hV i₀))]
  nlinarith [hstep, hci, hcpos, hV i₀, hlo, hW i₀]

end CollatzConjecture.WielandtBracket
