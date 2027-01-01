import Mathlib

/-!
Mixture / TV-slope lemma for the uniform frontier certificate
(lean-4eef1b12cf51, thinking-d; consumers n-047b229a3b / n-a21d59f2dd).

Abstract finite statement, no census values: cells `Fin n`, payoff `h`,
vertex probability vectors `wphi b` (`b : Fin K`), expectation
`E w = sum i, w i * h i`.

(1) The maximum of `E` over the convex hull of the vertices is attained
    at a vertex: some `b` bounds every convex combination, and that
    vertex is itself a convex combination (the unit coefficient).
(2) TV enlargement is priced linearly: if `wp` has total mass 1 and
    `(1/2) * sum i, |wp i - v i| <= eps` for a convex combination `v`
    of the vertices, and `lo <= h i <= hi` for all cells, then
    `E wp <= max_b E (wphi b) + eps * (hi - lo)`.
    The slope is sharp in form: the midpoint shift
    `h i - (lo + hi) / 2` has absolute value at most `(hi - lo) / 2`,
    and the half-L1 TV convention supplies the other factor of 2.

Explicit hypotheses only; no StepOnS / uniform-gamma claim is made.
-/

namespace MixtureTVSlope

open Finset

/-- Expectation of payoff `h` under weights `w`. -/
def expect {n : ℕ} (w : Fin n → ℝ) (h : Fin n → ℝ) : ℝ :=
  ∑ i, w i * h i

/-- Expectation of a convex combination is bounded by any common bound
on the vertex expectations. -/
theorem expect_convex_le {n K : ℕ} {h : Fin n → ℝ}
    {wphi : Fin K → Fin n → ℝ} {c : Fin K → ℝ} {M : ℝ}
    (hc0 : ∀ b, 0 ≤ c b) (hc1 : ∑ b, c b = 1)
    (hM : ∀ b, expect (wphi b) h ≤ M) :
    expect (fun i => ∑ b, c b * wphi b i) h ≤ M := by
  have hexp : expect (fun i => ∑ b, c b * wphi b i) h
      = ∑ b, c b * expect (wphi b) h := by
    calc expect (fun i => ∑ b, c b * wphi b i) h
        = ∑ i, ∑ b, c b * (wphi b i * h i) := by
          unfold expect
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b, ∑ i, c b * (wphi b i * h i) := Finset.sum_comm
      _ = ∑ b, c b * expect (wphi b) h := by
          refine Finset.sum_congr rfl fun b _ => ?_
          unfold expect
          rw [Finset.mul_sum]
  calc expect (fun i => ∑ b, c b * wphi b i) h
      = ∑ b, c b * expect (wphi b) h := hexp
    _ ≤ ∑ b, c b * M :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hM b) (hc0 b)
    _ = M := by rw [← Finset.sum_mul, hc1, one_mul]

/-- The vertex expectations attain their maximum when there is at
least one vertex. -/
theorem exists_max_expect {n K : ℕ} (hK : 0 < K) {h : Fin n → ℝ}
    {wphi : Fin K → Fin n → ℝ} :
    ∃ b, ∀ b', expect (wphi b') h ≤ expect (wphi b) h := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ
    (fun b => expect (wphi b) h) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  exact ⟨b, fun b' => hb b' (Finset.mem_univ b')⟩

/-- (1) Maximum over the convex hull equals the vertex maximum:
some vertex bounds every convex combination, and that vertex is
itself a convex combination, so the bound is attained in the hull. -/
theorem convex_hull_max_attained {n K : ℕ} (hK : 0 < K) {h : Fin n → ℝ}
    {wphi : Fin K → Fin n → ℝ} :
    ∃ b, (∀ c : Fin K → ℝ, (∀ b', 0 ≤ c b') → ∑ b', c b' = 1 →
        expect (fun i => ∑ b', c b' * wphi b' i) h ≤ expect (wphi b) h)
      ∧ ∃ c : Fin K → ℝ, (∀ b', 0 ≤ c b') ∧ ∑ b', c b' = 1
        ∧ expect (fun i => ∑ b', c b' * wphi b' i) h
            = expect (wphi b) h := by
  obtain ⟨b, hb⟩ := exists_max_expect hK (h := h) (wphi := wphi)
  refine ⟨b, fun c hc0 hc1 => expect_convex_le hc0 hc1 hb,
    fun b' => if b' = b then 1 else 0, fun b' => by by_cases hb' : b' = b <;> simp [hb'],
    ?_, ?_⟩
  · simp
  · unfold expect
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp

/-- A convex combination of probability vectors has total mass 1. -/
theorem sum_convex_eq_one {n K : ℕ} {wphi : Fin K → Fin n → ℝ}
    {c : Fin K → ℝ} (hc1 : ∑ b, c b = 1)
    (hwphi : ∀ b, ∑ i, wphi b i = 1) :
    ∑ i, (∑ b, c b * wphi b i) = 1 := by
  calc ∑ i, (∑ b, c b * wphi b i)
      = ∑ b, ∑ i, c b * wphi b i := Finset.sum_comm
    _ = ∑ b, c b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_sum, hwphi b, mul_one]
    _ = 1 := hc1

/-- (2) TV-slope bound against any common vertex bound `M`. -/
theorem tv_slope_le {n K : ℕ} {h : Fin n → ℝ}
    {wphi : Fin K → Fin n → ℝ} {c : Fin K → ℝ} {wp : Fin n → ℝ}
    {M eps lo hi : ℝ}
    (hc0 : ∀ b, 0 ≤ c b) (hc1 : ∑ b, c b = 1)
    (hwphi : ∀ b, ∑ i, wphi b i = 1)
    (hwp1 : ∑ i, wp i = 1)
    (hlo : ∀ i, lo ≤ h i) (hhi : ∀ i, h i ≤ hi) (hlohi : lo ≤ hi)
    (hM : ∀ b, expect (wphi b) h ≤ M)
    (hTV : (1 / 2) * ∑ i, |wp i - ∑ b, c b * wphi b i| ≤ eps) :
    expect wp h ≤ M + eps * (hi - lo) := by
  set v : Fin n → ℝ := fun i => ∑ b, c b * wphi b i with hv
  have hv1 : ∑ i, v i = 1 := sum_convex_eq_one hc1 hwphi
  have hvexp : expect v h ≤ M := expect_convex_le hc0 hc1 hM
  have hmid : ∑ i, ((lo + hi) / 2) * (wp i - v i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hwp1, hv1]
    simp
  have hdecomp : expect wp h
      = expect v h + ∑ i, (wp i - v i) * (h i - (lo + hi) / 2) := by
    calc expect wp h
        = ∑ i, (v i * h i + (wp i - v i) * (h i - (lo + hi) / 2)
            + ((lo + hi) / 2) * (wp i - v i)) := by
          unfold expect
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = expect v h + ∑ i, (wp i - v i) * (h i - (lo + hi) / 2)
            + ∑ i, ((lo + hi) / 2) * (wp i - v i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          rfl
      _ = expect v h + ∑ i, (wp i - v i) * (h i - (lo + hi) / 2) := by
          rw [hmid, add_zero]
  have hbound : ∑ i, (wp i - v i) * (h i - (lo + hi) / 2)
      ≤ eps * (hi - lo) := by
    calc ∑ i, (wp i - v i) * (h i - (lo + hi) / 2)
        ≤ ∑ i, |wp i - v i| * ((hi - lo) / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have habs : |h i - (lo + hi) / 2| ≤ (hi - lo) / 2 := by
            rw [abs_le]
            constructor <;> linarith [hlo i, hhi i]
          calc (wp i - v i) * (h i - (lo + hi) / 2)
              ≤ |(wp i - v i) * (h i - (lo + hi) / 2)| := le_abs_self _
            _ = |wp i - v i| * |h i - (lo + hi) / 2| := abs_mul _ _
            _ ≤ |wp i - v i| * ((hi - lo) / 2) :=
                mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = (∑ i, |wp i - v i|) * ((hi - lo) / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * eps) * ((hi - lo) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have hTV' : (1 / 2) * ∑ i, |wp i - v i| ≤ eps := hTV
          linarith
      _ = eps * (hi - lo) := by ring
  linarith [hdecomp, hvexp, hbound]

/-- (2) in max form: some single vertex prices the TV enlargement. -/
theorem exists_vertex_tv_slope {n K : ℕ} (hK : 0 < K) {h : Fin n → ℝ}
    {wphi : Fin K → Fin n → ℝ} {c : Fin K → ℝ} {wp : Fin n → ℝ}
    {eps lo hi : ℝ}
    (hc0 : ∀ b, 0 ≤ c b) (hc1 : ∑ b, c b = 1)
    (hwphi : ∀ b, ∑ i, wphi b i = 1)
    (hwp1 : ∑ i, wp i = 1)
    (hlo : ∀ i, lo ≤ h i) (hhi : ∀ i, h i ≤ hi) (hlohi : lo ≤ hi)
    (hTV : (1 / 2) * ∑ i, |wp i - ∑ b, c b * wphi b i| ≤ eps) :
    ∃ b, expect wp h ≤ expect (wphi b) h + eps * (hi - lo) := by
  obtain ⟨b, hb⟩ := exists_max_expect hK (h := h) (wphi := wphi)
  exact ⟨b, tv_slope_le hc0 hc1 hwphi hwp1 hlo hhi hlohi hb hTV⟩

end MixtureTVSlope
