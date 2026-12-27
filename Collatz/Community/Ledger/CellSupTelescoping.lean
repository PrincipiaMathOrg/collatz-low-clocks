import Mathlib

/-! Cell-sup telescoping bound (delegate lean-914c9a86714b,
partition companion to landed e415 sup form and in-flight
lean-143856ea85a9 directional form, source n-02de405e7d).
Abstract finite statement only: finite state type, partition
of states into cells (fibers of cellOf), Q row-stochastic,
P arbitrary, mu a law, m arbitrary (delegate m >= 1; m = 0
is the empty sum), v_k = (Q - P) (P^k f) pointwise.  Then
  |E_{mu Q^m} f - E_{mu P^m} f|
    <= sum_{k<m} sum_cells (mu Q^{m-1-k})(cell)
         * sup_{x in cell} |v_k(x)|
with index orientation as stated: the evolved law carries
the remaining Q-power m-1-k, v_k carries P^k.  Proved via
the B-form (explicit per-cell bounds B k a with
|v_k x| <= B k (cellOf x)), which implies the sup-prime
form for nonempty cells, the singleton-partition
directional form, and the one-cell sup form.  No census
constants; persistence / uniform gamma / StepOnS are NOT
asserted.  Named consumer: uniform gamma -> StepOnS ->
noDivergentOrbit / noNontrivialCycle. -/

namespace CellSupTelescoping

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]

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

/-- Iterated law evolution; powLaw M m mu = mu M^m. -/
def powLaw (M : ι → ι → ℝ) : ℕ → (ι → ℝ) → ι → ℝ
  | 0, mu => mu
  | k + 1, mu => powLaw M k (lawApply mu M)

/-- A probability law. -/
def IsLaw (mu : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ mu i) ∧ ∑ i, mu i = 1

/-- A row-stochastic kernel. -/
def RowStochastic (Q : ι → ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 1

/-- The cell of a partition containing the states in the
fiber of cellOf over a. -/
def cell (cellOf : ι → γ) (a : γ) : Finset ι :=
  Finset.univ.filter (fun i => cellOf i = a)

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

/-- Signed telescoping identity, evolved-law orientation. -/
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
        have hpow : powApply P (m + 1) f
            = apply P (powApply P m f) := rfl
        rw [hpow, expect_lawApply, expect_sub]
      show expect (powLaw Q m (lawApply mu Q)) f
          - expect mu (powApply P (m + 1) f) = _
      rw [hsplit, ← hih, ← hlast]
      ring

theorem isLaw_lawApply {Q : ι → ι → ℝ} (hQ : RowStochastic Q)
    {mu : ι → ℝ} (hmu : IsLaw mu) : IsLaw (lawApply mu Q) := by
  constructor
  · intro j
    unfold lawApply
    exact Finset.sum_nonneg
      (fun i _ => mul_nonneg (hmu.1 i) (hQ.1 i j))
  · unfold lawApply
    rw [Finset.sum_comm]
    have h : (∑ i, ∑ j, mu i * Q i j) = ∑ i, mu i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, hQ.2 i, mul_one]
    rw [h, hmu.2]

theorem isLaw_powLaw {Q : ι → ι → ℝ} (hQ : RowStochastic Q) :
    ∀ (m : ℕ) {mu : ι → ℝ}, IsLaw mu → IsLaw (powLaw Q m mu) := by
  intro m
  induction m with
  | zero => intro mu hmu; exact hmu
  | succ m ih =>
      intro mu hmu
      exact ih (isLaw_lawApply hQ hmu)

/-- Per-step cell bound: a nonnegative weight w against v is
bounded by cell masses times per-cell bounds on |v|. -/
theorem abs_expect_le_cell_sum {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (cellOf : ι → γ) {B : γ → ℝ}
    (hB : ∀ i, |v i| ≤ B (cellOf i)) :
    |expect w v|
      ≤ ∑ a, (∑ i ∈ cell cellOf a, w i) * B a := by
  unfold expect cell
  calc |∑ i, w i * v i|
      ≤ ∑ i, |w i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |v i| := by
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_mul, abs_of_nonneg (hw i)]
    _ ≤ ∑ i, w i * B (cellOf i) :=
          Finset.sum_le_sum
            (fun i _ => mul_le_mul_of_nonneg_left (hB i) (hw i))
    _ = ∑ a, ∑ i ∈ Finset.univ.filter (fun i => cellOf i = a),
            w i * B (cellOf i) := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := cellOf) (t := Finset.univ)
            (fun i _ => Finset.mem_univ (cellOf i))]
    _ = ∑ a, (∑ i ∈ Finset.univ.filter (fun i => cellOf i = a),
            w i) * B a := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          have hia : cellOf i = a :=
            (Finset.mem_filter.mp hi).2
          rw [hia]

/-- Cell-sup telescoping bound, B-form. -/
theorem bound_cell {Q P : ι → ι → ℝ} (hQ : RowStochastic Q)
    (m : ℕ) {mu : ι → ℝ} (hmu : IsLaw mu) (f : ι → ℝ)
    (cellOf : ι → γ) {B : ℕ → γ → ℝ}
    (hB : ∀ k i,
      |apply Q (powApply P k f) i - apply P (powApply P k f) i|
        ≤ B k (cellOf i)) :
    |expect (powLaw Q m mu) f - expect (powLaw P m mu) f|
      ≤ ∑ k ∈ Finset.range m, ∑ a,
          (∑ i ∈ cell cellOf a, powLaw Q (m - 1 - k) mu i)
            * B k a := by
  rw [expect_powLaw P m mu f, identity Q P m mu f]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro k _
  refine abs_expect_le_cell_sum
    (isLaw_powLaw hQ (m - 1 - k) hmu).1 cellOf ?_
  intro i
  simpa [Pi.sub_apply] using hB k i

/-- Cell-sup telescoping bound, sup-prime form for
nonempty cells: the delegated statement. -/
theorem bound_cell_sup {Q P : ι → ι → ℝ} (hQ : RowStochastic Q)
    (m : ℕ) {mu : ι → ℝ} (hmu : IsLaw mu) (f : ι → ℝ)
    (cellOf : ι → γ)
    (hne : ∀ a, (cell cellOf a).Nonempty) :
    |expect (powLaw Q m mu) f - expect (powLaw P m mu) f|
      ≤ ∑ k ∈ Finset.range m, ∑ a,
          (∑ i ∈ cell cellOf a, powLaw Q (m - 1 - k) mu i)
            * (cell cellOf a).sup' (hne a)
                (fun i =>
                  |apply Q (powApply P k f) i
                    - apply P (powApply P k f) i|) := by
  refine bound_cell hQ m hmu f cellOf ?_
  intro k i
  exact Finset.le_sup'
    (fun j =>
      |apply Q (powApply P k f) j - apply P (powApply P k f) j|)
    (show i ∈ cell cellOf (cellOf i) by simp [cell])

/-- Singleton partition corollary: directional form. -/
theorem bound_singleton [DecidableEq ι] {Q P : ι → ι → ℝ} (hQ : RowStochastic Q)
    (m : ℕ) {mu : ι → ℝ} (hmu : IsLaw mu) (f : ι → ℝ) :
    |expect (powLaw Q m mu) f - expect (powLaw P m mu) f|
      ≤ ∑ k ∈ Finset.range m, ∑ i,
          powLaw Q (m - 1 - k) mu i
            * |apply Q (powApply P k f) i
                - apply P (powApply P k f) i| := by
  have h := bound_cell (γ := ι) hQ m hmu f id
    (B := fun k i =>
      |apply Q (powApply P k f) i - apply P (powApply P k f) i|)
    (fun k i => le_refl _)
  refine le_trans h ?_
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro i _
  have hcell : cell (id : ι → ι) i = {i} := by
    ext j
    simp [cell, eq_comm]
  rw [hcell, Finset.sum_singleton]

/-- One-cell corollary: sup form (e415 shape). -/
theorem bound_one_cell [Nonempty ι] {Q P : ι → ι → ℝ}
    (hQ : RowStochastic Q)
    (m : ℕ) {mu : ι → ℝ} (hmu : IsLaw mu) (f : ι → ℝ) :
    |expect (powLaw Q m mu) f - expect (powLaw P m mu) f|
      ≤ ∑ k ∈ Finset.range m,
          Finset.univ.sup' ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
            (fun i =>
              |apply Q (powApply P k f) i
                - apply P (powApply P k f) i|) := by
  have h := bound_cell (γ := Unit) hQ m hmu f (fun _ => ())
    (B := fun k _ =>
      Finset.univ.sup' ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
        (fun i =>
          |apply Q (powApply P k f) i - apply P (powApply P k f) i|))
    (fun k i => Finset.le_sup'
      (fun j =>
        |apply Q (powApply P k f) j - apply P (powApply P k f) j|)
      (Finset.mem_univ i))
  refine le_trans h ?_
  apply Finset.sum_le_sum
  intro k _
  have hcell : cell (fun _ : ι => ()) () = Finset.univ := by
    ext j
    simp [cell]
  have huniv : (Finset.univ : Finset Unit) = {()} := by
    ext x
    simp
  rw [huniv, Finset.sum_singleton, hcell,
    (isLaw_powLaw hQ (m - 1 - k) hmu).2, one_mul]

#print axioms identity
#print axioms bound_cell
#print axioms bound_cell_sup
#print axioms bound_singleton
#print axioms bound_one_cell

end CellSupTelescoping
