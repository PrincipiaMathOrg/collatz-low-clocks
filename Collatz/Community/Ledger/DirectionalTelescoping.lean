import Mathlib

/-! Directional telescoping bound, evolved-law form
(delegate lean-143856ea85a9; companion to landed
KernelPerturbationTelescoping sup form, source n-a2df5b6d13).
Abstract finite statement only: Q row-stochastic, P arbitrary,
mu a law, v_k = (Q - P) (P^k f) pointwise.  Signed identity
  E_{mu Q^m} f - E_{mu P^m} f
    = sum_{k<m} (mu Q^{m-1-k}) . v_k
(index orientation as stated: the evolved law carries the
remaining Q-power m-1-k, v_k carries P^k), hence the
directional bound with absolute values inside the sum, and
the sup corollary recovering the sup form.  No census
constants; persistence / uniform gamma / StepOnS are NOT
asserted.  Named consumer: uniform gamma -> StepOnS ->
noDivergentOrbit / noNontrivialCycle. -/

namespace DirectionalTelescoping

variable {ι : Type*} [Fintype ι]

/-- Apply a square kernel to a function: (M f) i = sum_j M i j * f j. -/
def apply (M : ι → ι → ℝ) (f : ι → ℝ) : ι → ℝ :=
  fun i => ∑ j, M i j * f j

/-- Evolve a law by a kernel: (mu M) j = sum_i mu i * M i j. -/
def lawApply (mu : ι → ℝ) (M : ι → ι → ℝ) : ι → ℝ :=
  fun j => ∑ i, mu i * M i j

/-- Expectation of f under law mu. -/
def expect (mu f : ι → ℝ) : ℝ :=
  ∑ i, mu i * f i

/-- Iterated kernel application to a function. -/
def powApply (M : ι → ι → ℝ) : ℕ → (ι → ℝ) → ι → ℝ
  | 0, f => f
  | k + 1, f => apply M (powApply M k f)

/-- Iterated law evolution; powLaw Q (k+1) mu evolves mu once
by Q first, then k more times, so powLaw Q m mu = mu Q^m. -/
def powLaw (M : ι → ι → ℝ) : ℕ → (ι → ℝ) → ι → ℝ
  | 0, mu => mu
  | k + 1, mu => powLaw M k (lawApply mu M)

/-- A probability law. -/
def IsLaw (mu : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ mu i) ∧ ∑ i, mu i = 1

/-- A row-stochastic kernel. -/
def RowStochastic (Q : ι → ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 1

theorem expect_lawApply (mu : ι → ℝ) (M : ι → ι → ℝ) (f : ι → ℝ) :
    expect (lawApply mu M) f = expect mu (apply M f) := by
  unfold expect lawApply apply
  calc (∑ j, (∑ i, mu i * M i j) * f j)
      = ∑ j, ∑ i, mu i * M i j * f j :=
        Finset.sum_congr rfl (fun j _ => Finset.sum_mul _ _ _)
    _ = ∑ i, ∑ j, mu i * M i j * f j := Finset.sum_comm
    _ = ∑ i, mu i * ∑ j, M i j * f j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring

theorem expect_powLaw (M : ι → ι → ℝ) :
    ∀ (m : ℕ) (mu f : ι → ℝ),
      expect (powLaw M m mu) f = expect mu (powApply M m f) := by
  intro m
  induction m with
  | zero => intro mu f; rfl
  | succ m ih =>
      intro mu f
      show expect (powLaw M m (lawApply mu M)) f = _
      rw [ih (lawApply mu M) f, expect_lawApply]
      rfl

theorem expect_sub (mu a b : ι → ℝ) :
    expect mu (a - b) = expect mu a - expect mu b := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.sub_apply, mul_sub]

/-- Signed directional telescoping identity. -/
theorem identity (Q P : ι → ι → ℝ) :
    ∀ (m : ℕ) (mu f : ι → ℝ),
      expect (powLaw Q m mu) f - expect mu (powApply P m f)
        = ∑ k ∈ Finset.range m,
            expect (powLaw Q (m - 1 - k) mu)
              (apply Q (powApply P k f) - apply P (powApply P k f)) := by
  intro m
  induction m with
  | zero => intro mu f; simp [powLaw, powApply]
  | succ m ih =>
      intro mu f
      have hih := ih (lawApply mu Q) f
      have hsplit :
          (∑ k ∈ Finset.range (m + 1),
              expect (powLaw Q (m + 1 - 1 - k) mu)
                (apply Q (powApply P k f) - apply P (powApply P k f)))
          = (∑ k ∈ Finset.range m,
              expect (powLaw Q (m - 1 - k) (lawApply mu Q))
                (apply Q (powApply P k f) - apply P (powApply P k f)))
            + expect mu
                (apply Q (powApply P m f) - apply P (powApply P m f)) := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro k hk
          have hk' : k < m := Finset.mem_range.mp hk
          have hidx : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
          rw [hidx]
          rfl
        · have hidx : m + 1 - 1 - m = 0 := by omega
          rw [hidx]
          rfl
      have hlast :
          expect (lawApply mu Q) (powApply P m f)
            - expect mu (powApply P (m + 1) f)
          = expect mu
              (apply Q (powApply P m f) - apply P (powApply P m f)) := by
        rw [expect_lawApply, expect_sub]
        congr 1
      show expect (powLaw Q m (lawApply mu Q)) f
          - expect mu (powApply P (m + 1) f) = _
      rw [hsplit, ← hih, ← hlast]
      ring

/-- Directional (evolved-law) telescoping bound. -/
theorem bound (Q P : ι → ι → ℝ) (m : ℕ) (mu f : ι → ℝ) :
    |expect (powLaw Q m mu) f - expect mu (powApply P m f)|
      ≤ ∑ k ∈ Finset.range m,
          |expect (powLaw Q (m - 1 - k) mu)
            (apply Q (powApply P k f) - apply P (powApply P k f))| := by
  rw [identity Q P m mu f]
  exact Finset.abs_sum_le_sum_abs _ _

theorem isLaw_lawApply {Q : ι → ι → ℝ} (hQ : RowStochastic Q)
    {mu : ι → ℝ} (hmu : IsLaw mu) : IsLaw (lawApply mu Q) := by
  constructor
  · intro j
    unfold lawApply
    exact Finset.sum_nonneg
      (fun i _ => mul_nonneg (hmu.1 i) (hQ.1 i j))
  · unfold lawApply
    rw [Finset.sum_comm]
    have : (∑ i, ∑ j, mu i * Q i j) = ∑ i, mu i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, hQ.2 i, mul_one]
    rw [this, hmu.2]

theorem isLaw_powLaw {Q : ι → ι → ℝ} (hQ : RowStochastic Q) :
    ∀ (m : ℕ) {mu : ι → ℝ}, IsLaw mu → IsLaw (powLaw Q m mu) := by
  intro m
  induction m with
  | zero => intro mu hmu; exact hmu
  | succ m ih =>
      intro mu hmu
      exact ih (isLaw_lawApply hQ hmu)

theorem abs_expect_le {nu g : ι → ℝ} (hnu : IsLaw nu)
    {B : ℝ} (hB : ∀ i, |g i| ≤ B) : |expect nu g| ≤ B := by
  unfold expect
  calc |∑ i, nu i * g i|
      ≤ ∑ i, |nu i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, nu i * |g i| := by
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_mul, abs_of_nonneg (hnu.1 i)]
    _ ≤ ∑ i, nu i * B :=
          Finset.sum_le_sum
            (fun i _ => mul_le_mul_of_nonneg_left (hB i) (hnu.1 i))
    _ = B := by rw [← Finset.sum_mul, hnu.2, one_mul]

/-- Sup corollary with explicit per-step bounds B k. -/
theorem bound_of_forall_le {Q P : ι → ι → ℝ} (hQ : RowStochastic Q)
    (m : ℕ) {mu : ι → ℝ} (hmu : IsLaw mu) (f : ι → ℝ)
    {B : ℕ → ℝ}
    (hB : ∀ k i,
      |apply Q (powApply P k f) i - apply P (powApply P k f) i| ≤ B k) :
    |expect (powLaw Q m mu) f - expect mu (powApply P m f)|
      ≤ ∑ k ∈ Finset.range m, B k := by
  refine le_trans (bound Q P m mu f) ?_
  apply Finset.sum_le_sum
  intro k _
  refine abs_expect_le (isLaw_powLaw hQ (m - 1 - k) hmu) ?_
  intro i
  have h := hB k i
  rwa [Pi.sub_apply]

/-- Sup corollary recovering the sup form. -/
theorem bound_sup [Nonempty ι] {Q P : ι → ι → ℝ} (hQ : RowStochastic Q)
    (m : ℕ) {mu : ι → ℝ} (hmu : IsLaw mu) (f : ι → ℝ) :
    |expect (powLaw Q m mu) f - expect mu (powApply P m f)|
      ≤ ∑ k ∈ Finset.range m,
          Finset.univ.sup' ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
            (fun i =>
              |apply Q (powApply P k f) i
                - apply P (powApply P k f) i|) := by
  refine bound_of_forall_le hQ m hmu f ?_
  intro k i
  exact Finset.le_sup'
    (fun i => |apply Q (powApply P k f) i
      - apply P (powApply P k f) i|) (Finset.mem_univ i)

#print axioms identity
#print axioms bound
#print axioms bound_sup

end DirectionalTelescoping
