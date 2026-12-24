import Mathlib

/-!
Abstract finite Dobrushin perturbation algebra (thinking-g).

Correction to the delegated statement (1): `delta (s + t) <= delta s * delta t`
does not follow from the hypothesis form alone (antitone, `<= 1`, contraction
bounds): e.g. `delta 0 = 1`, `delta s = 1 / 10` for `s >= 1` satisfies that
shape but `1 / 10 > 1 / 100`.  It holds if `delta` is the infimum coefficient.
What is proved here is the corrected contraction form
`l1 (iter P (s + t) v) <= delta s * delta t * l1 v`, plus a formal
counterexample to the uncorrected implication.

Persistence / instantiation are not established; all inputs are explicit
hypotheses.  Numeric `d10`/`d20` values are consumer-side sufficient-only;
no necessity is stated.
-/

namespace DobrushinBlock

variable {ι : Type*} [Fintype ι]

/-- `L¹` norm of a finite vector. -/
def l1 (v : ι → ℝ) : ℝ := ∑ i, |v i|

/-- Row-vector times matrix. -/
def vecMul (v : ι → ℝ) (P : ι → ι → ℝ) : ι → ℝ :=
  fun j => ∑ i, v i * P i j

/-- Iterate a row-vector/matrix step. -/
def iter (P : ι → ι → ℝ) : ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, v => v
  | s + 1, v => vecMul (iter P s v) P

/-- Row `L¹` distance between two matrices. -/
def rowL1 (P P' : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, |P' i j - P i j|

theorem rowL1_comm (P P' : ι → ι → ℝ) (i : ι) : rowL1 P P' i = rowL1 P' P i := by
  unfold rowL1
  exact Finset.sum_congr rfl fun j _ => abs_sub_comm _ _

theorem iter_zero (P : ι → ι → ℝ) (v : ι → ℝ) : iter P 0 v = v := rfl

theorem iter_succ (P : ι → ι → ℝ) (s : ℕ) (v : ι → ℝ) :
    iter P (s + 1) v = vecMul (iter P s v) P := rfl

theorem iter_succ' (P : ι → ι → ℝ) (s : ℕ) (v : ι → ℝ) :
    iter P (s + 1) v = iter P s (vecMul v P) := by
  induction s generalizing v with
  | zero => rfl
  | succ s ih =>
      rw [iter_succ, ih, iter_succ]

theorem iter_add (P : ι → ι → ℝ) (s t : ℕ) (v : ι → ℝ) :
    iter P (s + t) v = iter P t (iter P s v) := by
  induction t with
  | zero => simp [iter_zero]
  | succ t ih =>
      have h : s + (t + 1) = (s + t) + 1 := by omega
      rw [h, iter_succ, ih, iter_succ]

theorem vecMul_sub (v w : ι → ℝ) (P : ι → ι → ℝ) :
    vecMul (v - w) P = vecMul v P - vecMul w P := by
  funext j
  simp only [vecMul, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem vecMul_sub_matrix (v : ι → ℝ) (P Q : ι → ι → ℝ) :
    vecMul v (fun i j => P i j - Q i j) = vecMul v P - vecMul v Q := by
  funext j
  simp only [vecMul, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem iter_sub (P : ι → ι → ℝ) (s : ℕ) (v w : ι → ℝ) :
    iter P s (v - w) = iter P s v - iter P s w := by
  induction s with
  | zero => rfl
  | succ s ih => rw [iter_succ, ih, vecMul_sub, iter_succ, iter_succ]

theorem sum_vecMul (v : ι → ℝ) (P : ι → ι → ℝ) :
    ∑ j, vecMul v P j = ∑ i, v i * (∑ j, P i j) := by
  simp only [vecMul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm

theorem sum_iter {P : ι → ι → ℝ} (hrow : ∀ i, ∑ j, P i j = 1)
    (s : ℕ) (v : ι → ℝ) : ∑ i, iter P s v i = ∑ i, v i := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [iter_succ, sum_vecMul]
      simp only [hrow, mul_one]
      exact ih

theorem vecMul_nonneg {v : ι → ℝ} {P : ι → ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hP : ∀ i j, 0 ≤ P i j) :
    ∀ j, 0 ≤ vecMul v P j :=
  fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hP i j)

theorem iter_nonneg {P : ι → ι → ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (s : ℕ) :
    ∀ i, 0 ≤ iter P s v i := by
  induction s with
  | zero => exact hv
  | succ s ih => rw [iter_succ]; exact vecMul_nonneg ih hP

theorem l1_nonneg (v : ι → ℝ) : 0 ≤ l1 v :=
  Finset.sum_nonneg fun i _ => abs_nonneg _

theorem l1_add_le (v w : ι → ℝ) : l1 (v + w) ≤ l1 v + l1 w := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

theorem l1_neg (v : ι → ℝ) : l1 (-v) = l1 v := by
  unfold l1
  exact Finset.sum_congr rfl fun i _ => by simp

theorem l1_sub_comm (v w : ι → ℝ) : l1 (v - w) = l1 (w - v) := by
  have h : w - v = -(v - w) := by funext i; simp
  rw [h, l1_neg]

/-- One-step row perturbation bound. -/
theorem l1_vecMul_sub_matrix_le (w : ι → ℝ) (P Q : ι → ι → ℝ) :
    l1 (vecMul w (fun i j => P i j - Q i j))
      ≤ ∑ i, |w i| * rowL1 Q P i := by
  unfold l1 vecMul rowL1
  calc ∑ j, |∑ i, w i * (P i j - Q i j)|
      ≤ ∑ j, ∑ i, |w i| * |P i j - Q i j| := by
        apply Finset.sum_le_sum
        intro j _
        calc |∑ i, w i * (P i j - Q i j)|
            ≤ ∑ i, |w i * (P i j - Q i j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, |w i| * |P i j - Q i j| :=
              Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ = ∑ i, |w i| * (∑ j, |P i j - Q i j|) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm

/-- Corrected submultiplicativity: contraction coefficients multiply.
The uncorrected `delta (s+t) <= delta s * delta t` is false in hypothesis
form; see `not_delta_submultiplicative_of_hypotheses`. -/
theorem contraction_mul {P : ι → ι → ℝ} {delta : ℕ → ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1)
    (hdelta : ∀ s, 0 ≤ delta s)
    (hcontract : ∀ s v, ∑ i, v i = 0 → l1 (iter P s v) ≤ delta s * l1 v)
    (s t : ℕ) {v : ι → ℝ} (hv : ∑ i, v i = 0) :
    l1 (iter P (s + t) v) ≤ delta s * delta t * l1 v := by
  rw [iter_add]
  have hsum : ∑ i, iter P s v i = 0 := by rw [sum_iter hrow s v]; exact hv
  calc l1 (iter P t (iter P s v))
      ≤ delta t * l1 (iter P s v) := hcontract t _ hsum
    _ ≤ delta t * (delta s * l1 v) :=
        mul_le_mul_of_nonneg_left (hcontract s v hv) (hdelta t)
    _ = delta s * delta t * l1 v := by ring

/-- The delegated form (1) does not follow from antitone/`<= 1` alone. -/
theorem not_delta_submultiplicative_of_hypotheses :
    ¬ ∀ delta : ℕ → ℝ, delta 0 = 1 → Antitone delta →
      (∀ s, delta s ≤ 1) → ∀ s t, delta (s + t) ≤ delta s * delta t := by
  intro h
  have hanti : Antitone (fun s : ℕ => if s = 0 then (1 : ℝ) else 1 / 10) := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; simp
      · simp only [if_pos rfl, if_neg hb]; norm_num
    · have hb : b ≠ 0 := by omega
      simp only [if_neg ha, if_neg hb]
      exact le_refl _
  have hle : ∀ s, (fun s : ℕ => if s = 0 then (1 : ℝ) else 1 / 10) s ≤ 1 := by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · simp only [if_neg hs]; norm_num
  have hcontra := h (fun s : ℕ => if s = 0 then (1 : ℝ) else 1 / 10)
    rfl hanti hle 1 1
  norm_num at hcontra

/-- Occupancy-weighted perturbation bound.  With `P := P'`, `Q := P` this is
the forward occupancy form; with `P := P`, `Q := P'` (and `l1_sub_comm`) it
is the reverse occupancy form. -/
theorem occupancy_bound {P Q : ι → ι → ℝ} {delta : ℕ → ℝ}
    (hrowP : ∀ i, ∑ j, P i j = 1)
    (hrowQ : ∀ i, ∑ j, Q i j = 1)
    (hP : ∀ i j, 0 ≤ P i j)
    (hdelta : ∀ s, 0 ≤ delta s)
    (hcontract : ∀ s v, ∑ i, v i = 0 → l1 (iter Q s v) ≤ delta s * l1 v)
    (q : ℕ) {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i) :
    l1 (iter P q mu - iter Q q mu)
      ≤ ∑ t ∈ Finset.range q,
          (∑ i, iter P t mu i * rowL1 Q P i) * delta (q - 1 - t) := by
  induction q generalizing mu with
  | zero => simp [iter_zero, l1]
  | succ n ih =>
      -- Decompose at the first step.
      have hdecomp :
          iter P (n + 1) mu - iter Q (n + 1) mu
            = iter Q n (vecMul mu P - vecMul mu Q)
              + (iter P n (vecMul mu P) - iter Q n (vecMul mu P)) := by
        rw [iter_succ', iter_succ', iter_sub]
        funext i
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      have hdiff_sum : ∑ i, (vecMul mu P - vecMul mu Q) i = 0 := by
        simp only [Pi.sub_apply]
        rw [Finset.sum_sub_distrib, sum_vecMul, sum_vecMul]
        simp only [hrowP, hrowQ, mul_one, sub_self]
      have hfirst :
          l1 (iter Q n (vecMul mu P - vecMul mu Q))
            ≤ (∑ i, mu i * rowL1 Q P i) * delta n := by
        calc l1 (iter Q n (vecMul mu P - vecMul mu Q))
            ≤ delta n * l1 (vecMul mu P - vecMul mu Q) :=
              hcontract n _ hdiff_sum
          _ ≤ delta n * (∑ i, mu i * rowL1 Q P i) := by
              apply mul_le_mul_of_nonneg_left _ (hdelta n)
              rw [← vecMul_sub_matrix]
              calc l1 (vecMul mu (fun i j => P i j - Q i j))
                  ≤ ∑ i, |mu i| * rowL1 Q P i :=
                    l1_vecMul_sub_matrix_le mu P Q
                _ = ∑ i, mu i * rowL1 Q P i :=
                    Finset.sum_congr rfl fun i _ => by
                      rw [abs_of_nonneg (hmu i)]
          _ = (∑ i, mu i * rowL1 Q P i) * delta n := by ring
      have hrest := ih (mu := vecMul mu P) (vecMul_nonneg hmu hP)
      -- Reindex the remainder occupancy: iter P t (vecMul mu P) = iter P (t+1) mu.
      have hrest' :
          l1 (iter P n (vecMul mu P) - iter Q n (vecMul mu P))
            ≤ ∑ t ∈ Finset.range n,
                (∑ i, iter P (t + 1) mu i * rowL1 Q P i) * delta (n - 1 - t) := by
        refine hrest.trans_eq ?_
        apply Finset.sum_congr rfl
        intro t _
        rw [← iter_succ']
      have hsum :
          (∑ t ∈ Finset.range (n + 1),
              (∑ i, iter P t mu i * rowL1 Q P i) * delta (n + 1 - 1 - t))
            = (∑ i, mu i * rowL1 Q P i) * delta n
              + ∑ t ∈ Finset.range n,
                  (∑ i, iter P (t + 1) mu i * rowL1 Q P i)
                    * delta (n - 1 - t) := by
        rw [Finset.sum_range_succ']
        have h0 : (∑ i, iter P 0 mu i * rowL1 Q P i) * delta (n + 1 - 1 - 0)
            = (∑ i, mu i * rowL1 Q P i) * delta n := by
          simp [iter_zero]
        rw [h0, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        have ht' : t < n := Finset.mem_range.mp ht
        have hidx : n + 1 - 1 - (t + 1) = n - 1 - t := by omega
        rw [hidx]
      rw [hsum, hdecomp]
      exact (l1_add_le _ _).trans (add_le_add hfirst hrest')

/-- Reverse occupancy form, exactly as delegated in (3). -/
theorem reverse_occupancy_bound {P P' : ι → ι → ℝ} {delta' : ℕ → ℝ}
    (hrowP : ∀ i, ∑ j, P i j = 1)
    (hrowP' : ∀ i, ∑ j, P' i j = 1)
    (hP : ∀ i j, 0 ≤ P i j)
    (hdelta : ∀ s, 0 ≤ delta' s)
    (hcontract : ∀ s v, ∑ i, v i = 0 → l1 (iter P' s v) ≤ delta' s * l1 v)
    (q : ℕ) {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i) :
    l1 (iter P' q mu - iter P q mu)
      ≤ ∑ t ∈ Finset.range q,
          (∑ i, iter P t mu i * rowL1 P P' i) * delta' (q - 1 - t) := by
  have h := occupancy_bound (P := P) (Q := P') hrowP hrowP' hP hdelta hcontract q hmu
  have hsum : (∑ t ∈ Finset.range q,
        (∑ i, iter P t mu i * rowL1 P' P i) * delta' (q - 1 - t))
      = ∑ t ∈ Finset.range q,
          (∑ i, iter P t mu i * rowL1 P P' i) * delta' (q - 1 - t) := by
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [rowL1_comm P' P i]
  rw [hsum] at h
  calc l1 (iter P' q mu - iter P q mu)
      = l1 (iter P q mu - iter P' q mu) := l1_sub_comm _ _
    _ ≤ ∑ t ∈ Finset.range q,
          (∑ i, iter P t mu i * rowL1 P P' i) * delta' (q - 1 - t) := h

/-- Zero-sum readout bound by oscillation: shift by the midpoint of the
range of `f`, whose diameter is at most `osc`. -/
theorem abs_dot_le_osc {v f : ι → ℝ} {osc : ℝ}
    (hv : ∑ i, v i = 0) (hosc : ∀ i j, |f i - f j| ≤ osc) :
    |∑ i, v i * f i| ≤ osc / 2 * l1 v := by
  rcases isEmpty_or_nonempty ι with h | h
  · have : l1 v = 0 := by simp [l1]
    simp [this]
  · obtain ⟨a, -, ha⟩ :=
      Finset.exists_min_image Finset.univ f ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
    obtain ⟨b, -, hb⟩ :=
      Finset.exists_max_image Finset.univ f ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
    set c : ℝ := (f a + f b) / 2 with hc
    have hrange : f b - f a ≤ osc := by
      have := hosc b a
      rw [abs_le] at this
      linarith [this.2]
    have hbound : ∀ i, |f i - c| ≤ osc / 2 := by
      intro i
      have h1 : f a ≤ f i := ha i (Finset.mem_univ i)
      have h2 : f i ≤ f b := hb i (Finset.mem_univ i)
      rw [abs_le]
      constructor <;> linarith
    have hshift : ∑ i, v i * f i = ∑ i, v i * (f i - c) := by
      have hsum : ∑ i, v i * (f i - c)
          = (∑ i, v i * f i) - c * ∑ i, v i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, hv, mul_zero, sub_zero]
    calc |∑ i, v i * f i|
        = |∑ i, v i * (f i - c)| := by rw [hshift]
      _ ≤ ∑ i, |v i| * (osc / 2) := by
          calc |∑ i, v i * (f i - c)|
              ≤ ∑ i, |v i * (f i - c)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i, |v i| * (osc / 2) := by
                apply Finset.sum_le_sum
                intro i _
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg _)
      _ = osc / 2 * l1 v := by
          unfold l1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring

/-- Observable bound (4): forward occupancy under `P'`, contraction of `P`. -/
theorem observable_bound {P P' : ι → ι → ℝ} {delta : ℕ → ℝ}
    (hrowP : ∀ i, ∑ j, P i j = 1)
    (hrowP' : ∀ i, ∑ j, P' i j = 1)
    (hP' : ∀ i j, 0 ≤ P' i j)
    (hdelta : ∀ s, 0 ≤ delta s)
    (hcontract : ∀ s v, ∑ i, v i = 0 → l1 (iter P s v) ≤ delta s * l1 v)
    (q : ℕ) {mu : ι → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    {f : ι → ℝ} {osc : ℝ} (hosc : ∀ i j, |f i - f j| ≤ osc)
    (hosc_nonneg : 0 ≤ osc) :
    |∑ i, iter P' q mu i * f i - ∑ i, iter P q mu i * f i|
      ≤ osc / 2 * ∑ t ∈ Finset.range q,
          (∑ i, iter P' t mu i * rowL1 P P' i) * delta (q - 1 - t) := by
  have hdiff_sum : ∑ i, (iter P' q mu - iter P q mu) i = 0 := by
    simp only [Pi.sub_apply]
    rw [Finset.sum_sub_distrib, sum_iter hrowP' q mu, sum_iter hrowP q mu,
      sub_self]
  have hdot :
      (∑ i, iter P' q mu i * f i) - ∑ i, iter P q mu i * f i
        = ∑ i, (iter P' q mu - iter P q mu) i * f i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.sub_apply]; ring
  rw [hdot]
  calc |∑ i, (iter P' q mu - iter P q mu) i * f i|
      ≤ osc / 2 * l1 (iter P' q mu - iter P q mu) :=
        abs_dot_le_osc hdiff_sum hosc
    _ ≤ osc / 2 * ∑ t ∈ Finset.range q,
          (∑ i, iter P' t mu i * rowL1 P P' i) * delta (q - 1 - t) :=
        mul_le_mul_of_nonneg_left
          (occupancy_bound hrowP' hrowP hP' hdelta hcontract q hmu)
          (by linarith)

/-- Block sum estimate behind the 20-block stationary identity. -/
theorem block_sum_le {delta u : ℕ → ℝ} {d20 : ℝ}
    (hu : ∀ r, 0 ≤ u r) (hd20 : 0 ≤ d20) (hd20_le : d20 ≤ 1)
    (hblock : ∀ j r, r < 20 → delta (20 * j + r) ≤ d20 ^ j * u r)
    (k : ℕ) :
    (1 - d20) * ∑ s ∈ Finset.range (20 * k), delta s
      ≤ (∑ r ∈ Finset.range 20, u r) * (1 - d20 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsplit :
          ∑ s ∈ Finset.range (20 * (k + 1)), delta s
            = (∑ s ∈ Finset.range (20 * k), delta s)
              + ∑ r ∈ Finset.range 20, delta (20 * k + r) := by
        have h : 20 * (k + 1) = 20 * k + 20 := by ring
        rw [h, Finset.sum_range_add]
      have hblockk :
          ∑ r ∈ Finset.range 20, delta (20 * k + r)
            ≤ d20 ^ k * ∑ r ∈ Finset.range 20, u r := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun r hr =>
          hblock k r (Finset.mem_range.mp hr)
      have hS : 0 ≤ ∑ r ∈ Finset.range 20, u r :=
        Finset.sum_nonneg fun r _ => hu r
      have hsign : (0 : ℝ) ≤ 1 - d20 := by linarith
      calc (1 - d20) * ∑ s ∈ Finset.range (20 * (k + 1)), delta s
          = (1 - d20) * (∑ s ∈ Finset.range (20 * k), delta s)
            + (1 - d20) * ∑ r ∈ Finset.range 20, delta (20 * k + r) := by
            rw [hsplit]; ring
        _ ≤ (∑ r ∈ Finset.range 20, u r) * (1 - d20 ^ k)
            + (1 - d20) * (d20 ^ k * ∑ r ∈ Finset.range 20, u r) :=
            add_le_add ih (mul_le_mul_of_nonneg_left hblockk hsign)
        _ = (∑ r ∈ Finset.range 20, u r) * (1 - d20 ^ (k + 1)) := by
            rw [pow_succ]; ring

/-- 20-block stationary identity (2), exact form. -/
theorem stationary_block_le {delta u : ℕ → ℝ} {d20 : ℝ}
    (hu : ∀ r, 0 ≤ u r) (hd20 : 0 ≤ d20) (hd20_lt : d20 < 1)
    (hblock : ∀ j r, r < 20 → delta (20 * j + r) ≤ d20 ^ j * u r)
    {k : ℕ} (hk : 1 ≤ k)
    (hdelta_k : delta (20 * k) ≤ d20 ^ k) :
    (∑ s ∈ Finset.range (20 * k), delta s) / (1 - delta (20 * k))
      ≤ (∑ r ∈ Finset.range 20, u r) / (1 - d20) := by
  have hS : 0 ≤ ∑ r ∈ Finset.range 20, u r :=
    Finset.sum_nonneg fun r _ => hu r
  have hpow_lt : d20 ^ k < 1 := by
    calc d20 ^ k ≤ d20 ^ 1 :=
          pow_le_pow_of_le_one hd20 (le_of_lt hd20_lt) hk
      _ = d20 := pow_one d20
      _ < 1 := hd20_lt
  have hden1 : (0 : ℝ) < 1 - delta (20 * k) := by linarith
  have hden2 : (0 : ℝ) < 1 - d20 := by linarith
  have hmain := block_sum_le hu hd20 (le_of_lt hd20_lt) hblock k
  have hcross :
      (∑ s ∈ Finset.range (20 * k), delta s) * (1 - d20)
        ≤ (∑ r ∈ Finset.range 20, u r) * (1 - delta (20 * k)) := by
    calc (∑ s ∈ Finset.range (20 * k), delta s) * (1 - d20)
        = (1 - d20) * ∑ s ∈ Finset.range (20 * k), delta s := by ring
      _ ≤ (∑ r ∈ Finset.range 20, u r) * (1 - d20 ^ k) := hmain
      _ ≤ (∑ r ∈ Finset.range 20, u r) * (1 - delta (20 * k)) :=
          mul_le_mul_of_nonneg_left (by linarith) hS
  rw [div_le_iff₀ hden1, div_mul_eq_mul_div, le_div_iff₀ hden2]
  exact hcross

end DobrushinBlock
