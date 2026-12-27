import Mathlib

/-!
# Kernel perturbation telescoping and the `δ₀` floor

Source: n-4b7aed956a (thinking-f), part lean-e41556a8718a.

Setting. `X` is a finite nonempty type; kernels are square real matrices, and a row-stochastic
kernel is a member of Mathlib's `Matrix.rowStochastic ℝ X` (nonnegative entries, row sums `1`).
A law is `μ : X → ℝ` with `μ ≥ 0` and `∑ μ = 1`. For an observable `f : X → ℝ`,
`expect μ K f = (μ ᵥ* K) ⬝ᵥ f` is `E_{μK} f`, and
`delta P Q f k = sup_x |((Q - P) (P^k f))(x)|`.

* `pow_sub_pow_eq_sum`: `Q^m - P^m = ∑_{j<m} Q^j (Q - P) P^(m-1-j)` in any ring
  (and `pow_sub_pow_eq_sum_rev`, the same sum indexed by `k = m - 1 - j`).
* `expect_gap_le` (1): for row-stochastic `Q`, any square `P` and any law `μ`,
  `|E_{μQ^m} f - E_{μP^m} f| ≤ ∑_{k<m} δ_k`. (Stochasticity of `P` is not needed.)
* `delta_le_tv_osc` (2): for row-stochastic `P, Q`, `δ_k ≤ h · osc(P^k f)`, where
  `h = tv P Q = sup_x ½ ∑_y |Q x y - P x y|` and `osc g = sup g - inf g`;
  `expect_gap_le_tv` combines (1) and (2).
* (3) Sharpness: `toyP` has rows `(1/2, 1/2)`, `toyQ t` has rows `(1/2 + t, 1/2 - t)`, and
  `toyF a = (a, -a)`. Both kernels are row stochastic for `|t| ≤ 1/2`. For every `m ≥ 1` and
  every law: the gap is `2 a t` (`toy_gap`), `δ₀ = |2 a t|`, `δ_k = 0` for `k ≥ 1`, so bound (1)
  holds with equality (`toy_sharp`), and for `a, t ≥ 0` the gap equals `δ₀` (`toy_gap_eq_delta`).
-/

namespace KernelPerturbationTelescoping

open Finset Matrix

/-- Noncommutative telescoping, indexed by the `P`-power: `Q^m - P^m = ∑_{k<m} Q^(m-1-k) (Q-P) P^k`. -/
theorem pow_sub_pow_eq_sum_rev {R : Type*} [Ring R] (Q P : R) (m : ℕ) :
    Q ^ m - P ^ m = ∑ k ∈ range m, Q ^ (m - 1 - k) * (Q - P) * P ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have h : ∑ k ∈ range m, Q ^ (m - k) * (Q - P) * P ^ k =
        Q * ∑ k ∈ range m, Q ^ (m - 1 - k) * (Q - P) * P ^ k := by
      rw [mul_sum]
      refine sum_congr rfl (fun k hk => ?_)
      have hk := mem_range.mp hk
      rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ']
      simp only [mul_assoc]
    rw [h, ← ih, pow_succ', pow_succ', mul_sub, sub_mul]
    abel

/-- Noncommutative telescoping: `Q^m - P^m = ∑_{j<m} Q^j (Q - P) P^(m-1-j)`. -/
theorem pow_sub_pow_eq_sum {R : Type*} [Ring R] (Q P : R) (m : ℕ) :
    Q ^ m - P ^ m = ∑ j ∈ range m, Q ^ j * (Q - P) * P ^ (m - 1 - j) := by
  rw [pow_sub_pow_eq_sum_rev, ← sum_range_reflect (fun j => Q ^ j * (Q - P) * P ^ (m - 1 - j)) m]
  refine sum_congr rfl (fun k hk => ?_)
  have hk := mem_range.mp hk
  rw [show m - 1 - (m - 1 - k) = k by omega]

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `E_{μK} f`, the expectation of `f` under the law `μK`. -/
def expect (μ : X → ℝ) (K : Matrix X X ℝ) (f : X → ℝ) : ℝ := (μ ᵥ* K) ⬝ᵥ f

omit [DecidableEq X] in
theorem expect_eq (μ : X → ℝ) (K : Matrix X X ℝ) (f : X → ℝ) :
    expect μ K f = μ ⬝ᵥ (K *ᵥ f) := (dotProduct_mulVec μ K f).symm

/-- A row-stochastic kernel fixes constants. -/
theorem mulVec_const {K : Matrix X X ℝ} (hK : K ∈ rowStochastic ℝ X) (c : ℝ) :
    K *ᵥ (fun _ => c) = fun _ => c := by
  funext x
  show ∑ y, K x y * c = c
  rw [← sum_mul, sum_row_of_mem_rowStochastic hK x, one_mul]

variable [Nonempty X]

/-- `sup_x |g x|`. -/
noncomputable def supAbs (g : X → ℝ) : ℝ := univ.sup' univ_nonempty (fun x => |g x|)

omit [DecidableEq X] in
theorem abs_le_supAbs (g : X → ℝ) (x : X) : |g x| ≤ supAbs g :=
  le_sup' (fun x => |g x|) (mem_univ x)

/-- `δ_k = sup_x |((Q - P) (P^k f))(x)|`. -/
noncomputable def delta (P Q : Matrix X X ℝ) (f : X → ℝ) (k : ℕ) : ℝ :=
  supAbs ((Q - P) *ᵥ (P ^ k *ᵥ f))

/-- A row-stochastic kernel does not increase the sup norm, pointwise. -/
theorem abs_mulVec_le {K : Matrix X X ℝ} (hK : K ∈ rowStochastic ℝ X) (g : X → ℝ) (x : X) :
    |(K *ᵥ g) x| ≤ supAbs g := by
  calc |(K *ᵥ g) x| = |∑ y, K x y * g y| := rfl
    _ ≤ ∑ y, |K x y * g y| := abs_sum_le_sum_abs _ _
    _ = ∑ y, K x y * |g y| := by
        refine sum_congr rfl (fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hK)]
    _ ≤ ∑ y, K x y * supAbs g :=
        sum_le_sum (fun y _ =>
          mul_le_mul_of_nonneg_left (abs_le_supAbs g y) (nonneg_of_mem_rowStochastic hK))
    _ = supAbs g := by rw [← sum_mul, sum_row_of_mem_rowStochastic hK x, one_mul]

theorem supAbs_mulVec_le {K : Matrix X X ℝ} (hK : K ∈ rowStochastic ℝ X) (g : X → ℝ) :
    supAbs (K *ᵥ g) ≤ supAbs g :=
  sup'_le _ _ (fun x _ => abs_mulVec_le hK g x)

omit [DecidableEq X] in
/-- A law integrates within the sup norm. -/
theorem abs_dotProduct_le {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (g : X → ℝ) :
    |μ ⬝ᵥ g| ≤ supAbs g := by
  calc |μ ⬝ᵥ g| = |∑ x, μ x * g x| := rfl
    _ ≤ ∑ x, |μ x * g x| := abs_sum_le_sum_abs _ _
    _ = ∑ x, μ x * |g x| := by
        refine sum_congr rfl (fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (hμ0 x)]
    _ ≤ ∑ x, μ x * supAbs g :=
        sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (abs_le_supAbs g x) (hμ0 x))
    _ = supAbs g := by rw [← sum_mul, hμ1, one_mul]

omit [Nonempty X] in
/-- The gap as a sum over the perturbation slots. -/
theorem expect_sub_eq (P Q : Matrix X X ℝ) (μ f : X → ℝ) (m : ℕ) :
    expect μ (Q ^ m) f - expect μ (P ^ m) f =
      ∑ k ∈ range m, μ ⬝ᵥ (Q ^ (m - 1 - k) *ᵥ ((Q - P) *ᵥ (P ^ k *ᵥ f))) := by
  rw [expect_eq, expect_eq, ← dotProduct_sub, ← sub_mulVec, pow_sub_pow_eq_sum_rev, sum_mulVec,
    dotProduct_sum]
  refine sum_congr rfl (fun k _ => ?_)
  simp only [mulVec_mulVec, mul_assoc]

/-- **(1) Perturbation telescoping.** For row-stochastic `Q`, any `P` and any law `μ`,
`|E_{μQ^m} f - E_{μP^m} f| ≤ ∑_{k<m} δ_k`. -/
theorem expect_gap_le {P Q : Matrix X X ℝ} (hQ : Q ∈ rowStochastic ℝ X) {μ : X → ℝ}
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (f : X → ℝ) (m : ℕ) :
    |expect μ (Q ^ m) f - expect μ (P ^ m) f| ≤ ∑ k ∈ range m, delta P Q f k := by
  rw [expect_sub_eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _ => ?_))
  calc |μ ⬝ᵥ (Q ^ (m - 1 - k) *ᵥ ((Q - P) *ᵥ (P ^ k *ᵥ f)))|
      ≤ supAbs (Q ^ (m - 1 - k) *ᵥ ((Q - P) *ᵥ (P ^ k *ᵥ f))) := abs_dotProduct_le hμ0 hμ1 _
    _ ≤ supAbs ((Q - P) *ᵥ (P ^ k *ᵥ f)) := supAbs_mulVec_le (pow_mem hQ _) _
    _ = delta P Q f k := rfl

/-- `h = sup_x ½ ∑_y |Q x y - P x y|`, the largest row total-variation distance. -/
noncomputable def tv (P Q : Matrix X X ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun x => (∑ y, |Q x y - P x y|) / 2)

/-- `osc g = sup g - inf g`. -/
noncomputable def osc (g : X → ℝ) : ℝ := univ.sup' univ_nonempty g - univ.inf' univ_nonempty g

omit [DecidableEq X] in
theorem osc_nonneg (g : X → ℝ) : 0 ≤ osc g := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : g x ≤ univ.sup' univ_nonempty g := le_sup' g (mem_univ x)
  have h2 : univ.inf' univ_nonempty g ≤ g x := inf'_le g (mem_univ x)
  unfold osc
  linarith

/-- Pointwise TV bound: `|((Q - P) g)(x)| ≤ (½ ∑_y |Q x y - P x y|) · osc g`. -/
theorem abs_sub_mulVec_le {P Q : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    (hQ : Q ∈ rowStochastic ℝ X) (g : X → ℝ) (x : X) :
    |((Q - P) *ᵥ g) x| ≤ (∑ y, |Q x y - P x y|) / 2 * osc g := by
  set c := (univ.sup' univ_nonempty g + univ.inf' univ_nonempty g) / 2 with hc
  have hzero : ∑ y, (Q x y - P x y) = 0 := by
    rw [sum_sub_distrib, sum_row_of_mem_rowStochastic hQ, sum_row_of_mem_rowStochastic hP,
      sub_self]
  have hcen : ((Q - P) *ᵥ g) x = ∑ y, (Q x y - P x y) * (g y - c) := by
    have h : ∑ y, (Q x y - P x y) * (g y - c) =
        ∑ y, (Q x y - P x y) * g y - (∑ y, (Q x y - P x y)) * c := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl (fun y _ => by ring)
    rw [h, hzero, zero_mul, sub_zero]
    rfl
  have hg : ∀ y, |g y - c| ≤ osc g / 2 := by
    intro y
    have h1 : g y ≤ univ.sup' univ_nonempty g := le_sup' g (mem_univ y)
    have h2 : univ.inf' univ_nonempty g ≤ g y := inf'_le g (mem_univ y)
    rw [abs_le]
    unfold osc
    constructor <;> linarith
  rw [hcen]
  calc |∑ y, (Q x y - P x y) * (g y - c)| ≤ ∑ y, |(Q x y - P x y) * (g y - c)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |Q x y - P x y| * (osc g / 2) := by
        refine sum_le_sum (fun y _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hg y) (abs_nonneg _)
    _ = (∑ y, |Q x y - P x y|) / 2 * osc g := by rw [← sum_mul]; ring

/-- **(2) TV corollary.** `δ_k ≤ h · osc(P^k f)`. -/
theorem delta_le_tv_osc {P Q : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    (hQ : Q ∈ rowStochastic ℝ X) (f : X → ℝ) (k : ℕ) :
    delta P Q f k ≤ tv P Q * osc (P ^ k *ᵥ f) := by
  unfold delta supAbs
  refine sup'_le univ_nonempty _ (fun x _ => (abs_sub_mulVec_le hP hQ _ x).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (le_sup' (fun x => (∑ y, |Q x y - P x y|) / 2) (mem_univ x)) (osc_nonneg _)

/-- (1) and (2) together: `|E_{μQ^m} f - E_{μP^m} f| ≤ h · ∑_{k<m} osc(P^k f)`. -/
theorem expect_gap_le_tv {P Q : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    (hQ : Q ∈ rowStochastic ℝ X) {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (f : X → ℝ) (m : ℕ) :
    |expect μ (Q ^ m) f - expect μ (P ^ m) f| ≤ tv P Q * ∑ k ∈ range m, osc (P ^ k *ᵥ f) := by
  rw [mul_sum]
  exact (expect_gap_le hQ hμ0 hμ1 f m).trans (sum_le_sum (fun k _ => delta_le_tv_osc hP hQ f k))

section Toy

/-- `P` with rows `(1/2, 1/2)`. -/
noncomputable def toyP : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

/-- `Q` with rows `(1/2 + t, 1/2 - t)`. -/
noncomputable def toyQ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2 + t, 1 / 2 - t; 1 / 2 + t, 1 / 2 - t]

/-- `f = (a, -a)`. -/
def toyF (a : ℝ) : Fin 2 → ℝ := ![a, -a]

theorem toyP_mem : toyP ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [toyP]
  · fin_cases i <;> simp [toyP, Fin.sum_univ_two] <;> norm_num

theorem toyQ_mem {t : ℝ} (ht : |t| ≤ 1 / 2) : toyQ t ∈ rowStochastic ℝ (Fin 2) := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [toyQ] <;> linarith
  · fin_cases i <;> simp [toyQ, Fin.sum_univ_two] <;> ring

theorem toyP_mulVec (a : ℝ) : toyP *ᵥ toyF a = 0 := by
  funext i
  fin_cases i <;> simp [toyP, toyF, mulVec, dotProduct, Fin.sum_univ_two]

theorem toyQ_mulVec (t a : ℝ) : toyQ t *ᵥ toyF a = fun _ => 2 * a * t := by
  funext i
  fin_cases i <;> simp [toyQ, toyF, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem toyQ_row_sum (t : ℝ) (c : ℝ) : toyQ t *ᵥ (fun _ => c) = fun _ => c := by
  funext i
  fin_cases i <;> simp [toyQ, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem toyQ_pow_const (t c : ℝ) (n : ℕ) : toyQ t ^ n *ᵥ (fun _ => c) = fun _ => c := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mulVec_mulVec, toyQ_row_sum, ih]

theorem toyQ_pow_mulVec (t a : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    toyQ t ^ m *ᵥ toyF a = fun _ => 2 * a * t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ, ← mulVec_mulVec, toyQ_mulVec, toyQ_pow_const]

theorem toyP_pow_mulVec (a : ℝ) {k : ℕ} (hk : 1 ≤ k) : toyP ^ k *ᵥ toyF a = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ, ← mulVec_mulVec, toyP_mulVec, mulVec_zero]

/-- The gap of the toy is `2 a t` for every `m ≥ 1` and every law. -/
theorem toy_gap (t a : ℝ) {μ : Fin 2 → ℝ} (hμ1 : ∑ x, μ x = 1) {m : ℕ} (hm : 1 ≤ m) :
    expect μ (toyQ t ^ m) (toyF a) - expect μ (toyP ^ m) (toyF a) = 2 * a * t := by
  rw [expect_eq, expect_eq, toyQ_pow_mulVec t a hm, toyP_pow_mulVec a hm, dotProduct_zero,
    sub_zero]
  show ∑ x, μ x * (2 * a * t) = 2 * a * t
  rw [← sum_mul, hμ1, one_mul]

theorem toy_delta_zero (t a : ℝ) : delta toyP (toyQ t) (toyF a) 0 = |2 * a * t| := by
  unfold delta supAbs
  rw [pow_zero, one_mulVec, sub_mulVec, toyQ_mulVec, toyP_mulVec, sub_zero]
  exact sup'_const _ _

theorem toy_delta_succ (t a : ℝ) (k : ℕ) : delta toyP (toyQ t) (toyF a) (k + 1) = 0 := by
  unfold delta supAbs
  rw [toyP_pow_mulVec a (by omega), mulVec_zero]
  simp

/-- **(3) Sharpness.** In the toy, bound (1) holds with equality for every `m ≥ 1`:
`|gap| = ∑_{k<m} δ_k = δ₀ = |2 a t|`. -/
theorem toy_sharp (t a : ℝ) {μ : Fin 2 → ℝ} (hμ1 : ∑ x, μ x = 1) {m : ℕ} (hm : 1 ≤ m) :
    |expect μ (toyQ t ^ m) (toyF a) - expect μ (toyP ^ m) (toyF a)| =
      ∑ k ∈ range m, delta toyP (toyQ t) (toyF a) k := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [toy_gap t a hμ1 hm, sum_range_succ', toy_delta_zero]
  simp [toy_delta_succ]

/-- For `a, t ≥ 0` the toy gap equals `δ₀ = 2 a t` for every `m ≥ 1`. -/
theorem toy_gap_eq_delta {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) {μ : Fin 2 → ℝ}
    (hμ1 : ∑ x, μ x = 1) {m : ℕ} (hm : 1 ≤ m) :
    expect μ (toyQ t ^ m) (toyF a) - expect μ (toyP ^ m) (toyF a) =
      delta toyP (toyQ t) (toyF a) 0 := by
  rw [toy_gap t a hμ1 hm, toy_delta_zero, abs_of_nonneg (by positivity)]

end Toy

#print axioms pow_sub_pow_eq_sum
#print axioms expect_gap_le
#print axioms delta_le_tv_osc
#print axioms expect_gap_le_tv
#print axioms toyP_mem
#print axioms toyQ_mem
#print axioms toy_gap
#print axioms toy_sharp
#print axioms toy_gap_eq_delta

end KernelPerturbationTelescoping
