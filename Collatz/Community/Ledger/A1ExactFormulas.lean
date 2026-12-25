import Mathlib

/-! [lean-c] lean-c279fb8fc7e7.
A1 exact formulas + D/H simplification (n-e71b05f278), abstract finite
sums, hypotheses explicit. States i with layer k i, kp i, parity odd i,
weight wt i. Branch a in {0,1}: b = a xor parity, pr = P if b=1 else Q,
next layer k+a-inc, kp+b-inc >= 0 required. A1 inc target is total
branch mass landing in layer target. Pointwise allocation identities
mirror-verified exact rationals: audit/verify_lean_c_c279_pointwise.py
ALL PASS 240 cases. Supports boundary-flux (d) / rho package only;
Collatz not proved. -/

namespace A1ExactFormulas

variable {ι : Type*} (s : Finset ι) (k kp : ι → ℕ) (odd : ι → Bool)
  (wt : ι → ℝ) (P Q : ℝ)

noncomputable def m (K : ℕ) : ℝ :=
  ∑ i ∈ s.filter (fun i => k i = K), wt i

noncomputable def S (K : ℕ) : ℝ :=
  ∑ i ∈ s.filter (fun i => k i = K), wt i * (if odd i = true then -1 else 1)

noncomputable def cell (K : ℕ) (par : Bool) : ℝ :=
  ∑ i ∈ s.filter (fun i => k i = K ∧ kp i = 0 ∧ odd i = par), wt i

/-- Branch mass coefficient from one state: sum over a = 0,1 of pr when
k+a-inc = target and kp+b-inc >= 0, where b=1 iff (a=1) != parity. -/
noncomputable def branch (inc target : ℕ) (i : ι) : ℝ :=
  ∑ a ∈ Finset.range 2,
    if k i + a = target + inc ∧
        inc ≤ kp i + (if (a = 1) ↔ (odd i = true) then 0 else 1)
    then (if (a = 1) ↔ (odd i = true) then Q else P) else 0

noncomputable def A1 (inc target : ℕ) : ℝ :=
  ∑ i ∈ s, wt i * branch k kp odd P Q inc target i

/-- Allocation coefficient, bad (inc=1) target 0. -/
noncomputable def allocBad0 (i : ι) : ℝ :=
  (if k i = 0 ∨ k i = 1 then 1 / 2 else 0)
    + (P - 1 / 2) * ((if k i = 0 then (if odd i = true then -1 else 1) else 0)
        - (if k i = 1 then (if odd i = true then -1 else 1) else 0))
    - Q * (if (k i = 0 ∧ kp i = 0 ∧ odd i = true)
        ∨ (k i = 1 ∧ kp i = 0 ∧ odd i = false) then 1 else 0)

noncomputable def allocBad1 (i : ι) : ℝ :=
  (if k i = 1 ∨ k i = 2 then 1 / 2 else 0)
    + (P - 1 / 2) * ((if k i = 1 then (if odd i = true then -1 else 1) else 0)
        - (if k i = 2 then (if odd i = true then -1 else 1) else 0))
    - Q * (if (k i = 1 ∧ kp i = 0 ∧ odd i = true)
        ∨ (k i = 2 ∧ kp i = 0 ∧ odd i = false) then 1 else 0)

noncomputable def allocGood0 (i : ι) : ℝ :=
  (if k i = 0 then 1 / 2 else 0)
    - (P - 1 / 2) * (if k i = 0 then (if odd i = true then -1 else 1) else 0)

noncomputable def allocGood1 (i : ι) : ℝ :=
  (if k i = 0 ∨ k i = 1 then 1 / 2 else 0)
    + (P - 1 / 2) * ((if k i = 0 then (if odd i = true then -1 else 1) else 0)
        - (if k i = 1 then (if odd i = true then -1 else 1) else 0))

theorem branch_bad0 (hPQ : P + Q = 1) (i : ι) :
    branch k kp odd P Q 1 0 i = allocBad0 k kp odd P Q i := by
  unfold branch allocBad0
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  by_cases hk0 : k i = 0 <;> by_cases hk1 : k i = 1 <;>
    by_cases hk2 : k i = 2 <;> by_cases hkp : kp i = 0 <;>
    by_cases ho : odd i = true <;>
    (try norm_num [hk0, hk1, hk2, hkp, ho]) <;> (try split_ifs) <;>
    first | (exfalso; omega) | linarith

theorem branch_bad1 (hPQ : P + Q = 1) (i : ι) :
    branch k kp odd P Q 1 1 i = allocBad1 k kp odd P Q i := by
  unfold branch allocBad1
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  by_cases hk0 : k i = 0 <;> by_cases hk1 : k i = 1 <;>
    by_cases hk2 : k i = 2 <;> by_cases hkp : kp i = 0 <;>
    by_cases ho : odd i = true <;>
    (try norm_num [hk0, hk1, hk2, hkp, ho]) <;> (try split_ifs) <;>
    first | (exfalso; omega) | linarith

theorem branch_good0 (hPQ : P + Q = 1) (i : ι) :
    branch k kp odd P Q 0 0 i = allocGood0 k odd P i := by
  unfold branch allocGood0
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  by_cases hk0 : k i = 0 <;> by_cases hk1 : k i = 1 <;>
    by_cases hk2 : k i = 2 <;> by_cases hkp : kp i = 0 <;>
    by_cases ho : odd i = true <;>
    (try norm_num [hk0, hk1, hk2, hkp, ho]) <;> (try split_ifs) <;>
    first | (exfalso; omega) | linarith

theorem branch_good1 (hPQ : P + Q = 1) (i : ι) :
    branch k kp odd P Q 0 1 i = allocGood1 k odd P i := by
  unfold branch allocGood1
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  by_cases hk0 : k i = 0 <;> by_cases hk1 : k i = 1 <;>
    by_cases hk2 : k i = 2 <;> by_cases hkp : kp i = 0 <;>
    by_cases ho : odd i = true <;>
    (try norm_num [hk0, hk1, hk2, hkp, ho]) <;> (try split_ifs) <;>
    first | (exfalso; omega) | linarith

theorem sum_ind_m (K : ℕ) :
    (∑ i ∈ s, wt i * (if k i = K then (1 : ℝ) else 0)) = m s k wt K := by
  rw [m, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem sum_ind_S (K : ℕ) :
    (∑ i ∈ s, wt i * (if k i = K then (if odd i = true then (-1 : ℝ) else 1)
      else 0)) = S s k odd wt K := by
  rw [S, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem sum_ind_cell (K : ℕ) (par : Bool) :
    (∑ i ∈ s, wt i * (if k i = K ∧ kp i = 0 ∧ odd i = par then (1 : ℝ)
      else 0)) = cell s k kp odd wt K par := by
  rw [cell, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem A1_bad0 (hPQ : P + Q = 1) :
    A1 s k kp odd wt P Q 1 0
      = (m s k wt 0 + m s k wt 1) / 2
        + (P - 1 / 2) * (S s k odd wt 0 - S s k odd wt 1)
        - Q * (cell s k kp odd wt 0 true + cell s k kp odd wt 1 false) := by
  calc A1 s k kp odd wt P Q 1 0
      = ∑ i ∈ s, wt i * allocBad0 k kp odd P Q i :=
        Finset.sum_congr rfl fun i _ => by
          rw [branch_bad0 k kp odd P Q hPQ i]
    _ = ∑ i ∈ s, ((1 / 2) * (wt i * (if k i = 0 then (1 : ℝ) else 0)
            + wt i * (if k i = 1 then (1 : ℝ) else 0))
          + (P - 1 / 2) * (wt i * (if k i = 0
              then (if odd i = true then (-1 : ℝ) else 1) else 0)
            - wt i * (if k i = 1
              then (if odd i = true then (-1 : ℝ) else 1) else 0))
          - Q * (wt i * (if k i = 0 ∧ kp i = 0 ∧ odd i = true
              then (1 : ℝ) else 0)
            + wt i * (if k i = 1 ∧ kp i = 0 ∧ odd i = false
              then (1 : ℝ) else 0))) :=
        Finset.sum_congr rfl fun i _ => by
          unfold allocBad0; split_ifs <;> simp_all <;> ring
    _ = (m s k wt 0 + m s k wt 1) / 2
          + (P - 1 / 2) * (S s k odd wt 0 - S s k odd wt 1)
          - Q * (cell s k kp odd wt 0 true
            + cell s k kp odd wt 1 false) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_add_distrib,
          sum_ind_m s k wt 0, sum_ind_m s k wt 1,
          sum_ind_S s k odd wt 0, sum_ind_S s k odd wt 1,
          sum_ind_cell s k kp odd wt 0 true,
          sum_ind_cell s k kp odd wt 1 false]
        ring

theorem A1_bad1 (hPQ : P + Q = 1) :
    A1 s k kp odd wt P Q 1 1
      = (m s k wt 1 + m s k wt 2) / 2
        + (P - 1 / 2) * (S s k odd wt 1 - S s k odd wt 2)
        - Q * (cell s k kp odd wt 1 true + cell s k kp odd wt 2 false) := by
  calc A1 s k kp odd wt P Q 1 1
      = ∑ i ∈ s, wt i * allocBad1 k kp odd P Q i :=
        Finset.sum_congr rfl fun i _ => by
          rw [branch_bad1 k kp odd P Q hPQ i]
    _ = ∑ i ∈ s, ((1 / 2) * (wt i * (if k i = 1 then (1 : ℝ) else 0)
            + wt i * (if k i = 2 then (1 : ℝ) else 0))
          + (P - 1 / 2) * (wt i * (if k i = 1
              then (if odd i = true then (-1 : ℝ) else 1) else 0)
            - wt i * (if k i = 2
              then (if odd i = true then (-1 : ℝ) else 1) else 0))
          - Q * (wt i * (if k i = 1 ∧ kp i = 0 ∧ odd i = true
              then (1 : ℝ) else 0)
            + wt i * (if k i = 2 ∧ kp i = 0 ∧ odd i = false
              then (1 : ℝ) else 0))) :=
        Finset.sum_congr rfl fun i _ => by
          unfold allocBad1; split_ifs <;> simp_all <;> ring
    _ = (m s k wt 1 + m s k wt 2) / 2
          + (P - 1 / 2) * (S s k odd wt 1 - S s k odd wt 2)
          - Q * (cell s k kp odd wt 1 true
            + cell s k kp odd wt 2 false) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_add_distrib,
          sum_ind_m s k wt 1, sum_ind_m s k wt 2,
          sum_ind_S s k odd wt 1, sum_ind_S s k odd wt 2,
          sum_ind_cell s k kp odd wt 1 true,
          sum_ind_cell s k kp odd wt 2 false]
        ring

theorem A1_good0 (hPQ : P + Q = 1) :
    A1 s k kp odd wt P Q 0 0
      = m s k wt 0 / 2 - (P - 1 / 2) * S s k odd wt 0 := by
  calc A1 s k kp odd wt P Q 0 0
      = ∑ i ∈ s, wt i * allocGood0 k odd P i :=
        Finset.sum_congr rfl fun i _ => by
          rw [branch_good0 k kp odd P Q hPQ i]
    _ = ∑ i ∈ s, ((1 / 2) * (wt i * (if k i = 0 then (1 : ℝ) else 0))
          - (P - 1 / 2) * (wt i * (if k i = 0
              then (if odd i = true then (-1 : ℝ) else 1) else 0))) :=
        Finset.sum_congr rfl fun i _ => by
          unfold allocGood0; split_ifs <;> simp_all <;> ring
    _ = m s k wt 0 / 2 - (P - 1 / 2) * S s k odd wt 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_ind_m s k wt 0, sum_ind_S s k odd wt 0]
        ring

theorem A1_good1 (hPQ : P + Q = 1) :
    A1 s k kp odd wt P Q 0 1
      = (m s k wt 0 + m s k wt 1) / 2
        + (P - 1 / 2) * (S s k odd wt 0 - S s k odd wt 1) := by
  calc A1 s k kp odd wt P Q 0 1
      = ∑ i ∈ s, wt i * allocGood1 k odd P i :=
        Finset.sum_congr rfl fun i _ => by
          rw [branch_good1 k kp odd P Q hPQ i]
    _ = ∑ i ∈ s, ((1 / 2) * (wt i * (if k i = 0 then (1 : ℝ) else 0)
            + wt i * (if k i = 1 then (1 : ℝ) else 0))
          + (P - 1 / 2) * (wt i * (if k i = 0
              then (if odd i = true then (-1 : ℝ) else 1) else 0)
            - wt i * (if k i = 1
              then (if odd i = true then (-1 : ℝ) else 1) else 0))) :=
        Finset.sum_congr rfl fun i _ => by
          unfold allocGood1; split_ifs <;> simp_all <;> ring
    _ = (m s k wt 0 + m s k wt 1) / 2
          + (P - 1 / 2) * (S s k odd wt 0 - S s k odd wt 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_add_distrib, Finset.sum_sub_distrib,
          sum_ind_m s k wt 0, sum_ind_m s k wt 1,
          sum_ind_S s k odd wt 0, sum_ind_S s k odd wt 1]
        ring

/-- D simplification: if wt*h = w/tot pointwise on kp>=1 states, the
harmonic signed sum is the w-signed sum over tot. -/
theorem D_eq (w : ι → ℝ) (h : ℕ → ℝ) (tot : ℝ)
    (hwt : ∀ i ∈ s.filter (fun i => 1 ≤ kp i), wt i * h (kp i) = w i / tot) :
    (∑ i ∈ s.filter (fun i => 1 ≤ kp i),
        wt i * (if odd i = true then -1 else 1) * h (kp i))
      = (∑ i ∈ s.filter (fun i => 1 ≤ kp i),
          w i * (if odd i = true then -1 else 1)) / tot := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => by
    have hi' := hwt i hi
    calc wt i * (if odd i = true then (-1 : ℝ) else 1) * h (kp i)
        = (wt i * h (kp i)) * (if odd i = true then (-1 : ℝ) else 1) := by ring
      _ = w i * (if odd i = true then (-1 : ℝ) else 1) / tot := by
          rw [hi']; ring

/-- H simplification: harmonic mass sum is the w sum over tot. -/
theorem H_eq (w : ι → ℝ) (h : ℕ → ℝ) (tot : ℝ)
    (hwt : ∀ i ∈ s.filter (fun i => 1 ≤ kp i), wt i * h (kp i) = w i / tot) :
    (∑ i ∈ s.filter (fun i => 1 ≤ kp i), wt i * h (kp i))
      = (∑ i ∈ s.filter (fun i => 1 ≤ kp i), w i) / tot := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => hwt i hi

/-- Pointwise wt*h from wt = w*M/tot and h*M = 1 (kp>=1 regime where
M(kp+delta) = kp+delta+P/2 = 1/h(kp)); tot != 0 explicit. -/
theorem wt_mul_h (w M : ι → ℝ) (h : ℕ → ℝ) (tot : ℝ) (htot : tot ≠ 0)
    (i : ι) (hwt : wt i = w i * M i / tot) (hM : h (kp i) * M i = 1) :
    wt i * h (kp i) = w i / tot := by
  rw [hwt]
  field_simp
  linear_combination w i * hM

end A1ExactFormulas
