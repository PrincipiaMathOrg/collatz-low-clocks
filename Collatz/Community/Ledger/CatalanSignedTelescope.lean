import Collatz.Community.Ledger.CatalanFirstPassage

/-!
# Catalan first passage: the exact signed telescope (n-69007cc3c5)

Lean check of the exact identity in @anton's note n-69007cc3c5 ("Catalan first passage. A signed
parity comparison over the last √n ln n steps"), on top of `CatalanFirstPassage` (the converse and
criterion (1) of n-891f4f406b).

For the shortcut map put `ε_t(x) = ±1` by the parity of `T^t x`, `h_t = 2 - Σ_{i<t} ε_i`, and let
`τ` be the first zero, so `τ = 2n` is `FirstPassage (2n) x`. `p s a` is the fair first-hit
probability from height `a` to `0` in exactly `s` steps.

* `hit_eq_telescope`: for any `±1` sequence from height `h₀ > 0`, the indicator of a first hit at
  time `N` equals the prediction `[τ ≥ N-L] p_L(h_{N-L})` at the cut plus
  `Σ_{r=1}^{L} [τ > N-r] ε_{N-r} (p_{r-1}(h_{N-r}-1) - p_{r-1}(h_{N-r}+1)) / 2`.
* `regroup`: the regrouping of one time slice by height,
  `Σ_x w_x [·] ε (p(h-1) - p(h+1))/2 = ½ Σ_{0≤a<r} p_{r-1}(a) (D(a+1) - D(a-1))`.
  It needs neither `h₀ > 0` nor `±1` steps, only `r ≥ 1`.
* `firstPassage_iff_hit`: `FirstPassage N x` is `τ = N` for the walk `h_t = 2 - excess x t`.
* `weighted_telescope`: for any finite set of starts with weights `w` (the note uses `1/x` on odd
  starts in a window), `Σ_{τ = N} w = B + ½ Σ_{r=1}^{L} Σ_{0≤a<r} p_{r-1}(a) (D_r(a+1) - D_r(a-1))`,
  with `B = Σ w [τ ≥ N-L] p_L(h_{N-L})` and `D_r(h) = Σ_{τ > N-r, h_{N-r} = h} w ε_{N-r}`. This is
  the displayed identity of n-69007cc3c5 with `N = 2n`.
-/

namespace SignedFirstPassage

open Finset

/-- Fair first-hit probability: a simple ±1 walk started at height `a` first hits `0` at exactly
step `s`. -/
def p : ℕ → ℤ → ℚ
  | 0, a => if a = 0 then 1 else 0
  | s + 1, a => if 0 < a then (p s (a - 1) + p s (a + 1)) / 2 else 0

/-- Height after `t` steps: `h_t = h₀ - Σ_{i<t} ε_i`. -/
def ht (h0 : ℤ) (ε : ℕ → ℤ) (t : ℕ) : ℤ := h0 - ∑ i ∈ range t, ε i

/-- The walk has not hit `0` before step `t` (`τ ≥ t`). -/
def alive (h0 : ℤ) (ε : ℕ → ℤ) (t : ℕ) : Prop := ∀ i < t, ht h0 ε i ≠ 0

/-- The prediction at time `t` of a first hit at time `N`. -/
noncomputable def G (h0 : ℤ) (ε : ℕ → ℤ) (N t : ℕ) : ℚ :=
  open Classical in if alive h0 ε t then p (N - t) (ht h0 ε t) else 0

theorem ht_succ (h0 : ℤ) (ε : ℕ → ℤ) (t : ℕ) : ht h0 ε (t + 1) = ht h0 ε t - ε t := by
  unfold ht
  rw [sum_range_succ]
  ring

theorem p_succ_zero (s : ℕ) : p (s + 1) 0 = 0 := by simp [p]

theorem p_succ_pos (s : ℕ) {a : ℤ} (ha : 0 < a) :
    p (s + 1) a = (p s (a - 1) + p s (a + 1)) / 2 := by
  simp [p, ha]

theorem alive_succ (h0 : ℤ) (ε : ℕ → ℤ) (t : ℕ) :
    alive h0 ε (t + 1) ↔ alive h0 ε t ∧ ht h0 ε t ≠ 0 := by
  unfold alive
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h t (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact h1 i h
    · rw [h]
      exact h2

/-- With `h₀ > 0` and `±1` steps, a walk that has not hit `0` stays positive. -/
theorem ht_pos {h0 : ℤ} (hh0 : 0 < h0) {ε : ℕ → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∀ t, alive h0 ε (t + 1) → 0 < ht h0 ε t
  | 0, _ => by simpa [ht] using hh0
  | t + 1, h => by
      have h' := (alive_succ h0 ε (t + 1)).mp h
      have hpos := ht_pos hh0 hε t h'.1
      have hne := h'.2
      rw [ht_succ] at hne ⊢
      rcases hε t with e | e <;> rw [e] at hne ⊢ <;> omega

/-- One step of the telescope: the change in prediction. -/
theorem G_succ_sub {h0 : ℤ} (hh0 : 0 < h0) {ε : ℕ → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    {N t : ℕ} (ht' : t < N) :
    G h0 ε N (t + 1) - G h0 ε N t =
      open Classical in if alive h0 ε (t + 1) then
        (ε t : ℚ) * (p (N - t - 1) (ht h0 ε t - 1) - p (N - t - 1) (ht h0 ε t + 1)) / 2
      else 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, N - t = s + 1 := ⟨N - t - 1, by omega⟩
  have hs' : N - (t + 1) = s := by omega
  have hs'' : N - t - 1 = s := by omega
  unfold G
  rw [hs'', hs', hs]
  by_cases ha : alive h0 ε (t + 1)
  · have ha' := (alive_succ h0 ε t).mp ha
    have hpos := ht_pos hh0 hε t ha
    simp only [ha, ha'.1, ↓reduceIte]
    rw [p_succ_pos s hpos, ht_succ]
    rcases hε t with e | e <;> rw [e] <;> push_cast <;> ring_nf
  · simp only [ha, ↓reduceIte]
    by_cases ha1 : alive h0 ε t
    · simp only [ha1, ↓reduceIte]
      have hz : ht h0 ε t = 0 := by
        by_contra hne
        exact ha ((alive_succ h0 ε t).mpr ⟨ha1, hne⟩)
      rw [hz, p_succ_zero]
      ring
    · simp only [ha1, ↓reduceIte]
      ring

/-- **Exact signed telescope** (n-69007cc3c5). For a `±1` sequence from height `h₀ > 0`, the
indicator of a first hit at time `N` equals the prediction at the cut `N - L` plus the sum over
the last `L` steps of the signed changes of prediction. -/
theorem hit_eq_telescope {h0 : ℤ} (hh0 : 0 < h0) {ε : ℕ → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (N L : ℕ) (hL : L ≤ N) :
    G h0 ε N N = G h0 ε N (N - L) +
      ∑ r ∈ Icc 1 L, (open Classical in if alive h0 ε (N - r + 1) then
        (ε (N - r) : ℚ) * (p (r - 1) (ht h0 ε (N - r) - 1) - p (r - 1) (ht h0 ε (N - r) + 1)) / 2
      else 0) := by
  classical
  induction L with
  | zero => simp
  | succ L ih =>
      rw [sum_Icc_succ_top (by omega), ih (by omega)]
      have hstep := G_succ_sub hh0 hε (N := N) (t := N - (L + 1)) (by omega)
      rw [show N - (L + 1) + 1 = N - L by omega,
        show N - (N - (L + 1)) - 1 = L + 1 - 1 by omega] at hstep
      rw [show N - (L + 1) + 1 = N - L by omega]
      linear_combination hstep

/-- At the deadline the prediction is the indicator of a first hit at time `N`. -/
theorem G_self (h0 : ℤ) (ε : ℕ → ℤ) (N : ℕ) :
    G h0 ε N N = open Classical in if alive h0 ε N ∧ ht h0 ε N = 0 then 1 else 0 := by
  classical
  unfold G
  simp only [Nat.sub_self, p]
  by_cases ha : alive h0 ε N <;> by_cases hz : ht h0 ε N = 0 <;> simp [ha, hz]

/-- `p s a` vanishes outside `0 ≤ a ≤ s`. -/
theorem p_eq_zero_of_not_mem : ∀ (s : ℕ) (a : ℤ), (a < 0 ∨ (s : ℤ) < a) → p s a = 0
  | 0, a, h => by
      have : a ≠ 0 := by rcases h with h | h <;> push_cast at h <;> omega
      simp [p, this]
  | s + 1, a, h => by
      by_cases ha : 0 < a
      · rw [p_succ_pos s ha, p_eq_zero_of_not_mem s (a - 1) (by push_cast at h; omega),
          p_eq_zero_of_not_mem s (a + 1) (by push_cast at h; omega)]
        ring
      · simp [p, ha]

/-- **Regrouping by height** (n-69007cc3c5). For weights `w` on a finite set of starts, each with
its own `±1` sequence, the signed change at one time `t` with `r = N - t` steps left equals
`½ Σ_{0 ≤ a < r} p_{r-1}(a) (D(a+1) - D(a-1))`, where `D h` sums `w x ε_x(t)` over the starts
alive after step `t` at height `h`. -/
theorem regroup {ι : Type*} [DecidableEq ι] (X : Finset ι) (w : ι → ℚ) (h0 : ι → ℤ)
    (ε : ι → ℕ → ℤ) (t r : ℕ) (hr : 0 < r) :
    (∑ i ∈ X, w i * (open Classical in if alive (h0 i) (ε i) (t + 1) then
        (ε i t : ℚ) * (p (r - 1) (ht (h0 i) (ε i) t - 1) - p (r - 1) (ht (h0 i) (ε i) t + 1)) / 2
      else 0)) =
      (1 / 2) * ∑ a ∈ range r, p (r - 1) a *
        ((∑ i ∈ X, open Classical in if alive (h0 i) (ε i) (t + 1) ∧
            ht (h0 i) (ε i) t = (a : ℤ) + 1 then w i * ε i t else 0) -
          (∑ i ∈ X, open Classical in if alive (h0 i) (ε i) (t + 1) ∧
            ht (h0 i) (ε i) t = (a : ℤ) - 1 then w i * ε i t else 0)) := by
  classical
  -- move the sum over `a` inside the sum over starts
  have key : ∀ i ∈ X, w i * (if alive (h0 i) (ε i) (t + 1) then
        (ε i t : ℚ) * (p (r - 1) (ht (h0 i) (ε i) t - 1) - p (r - 1) (ht (h0 i) (ε i) t + 1)) / 2
      else 0) =
      (1 / 2) * ∑ a ∈ range r, p (r - 1) a *
        ((if alive (h0 i) (ε i) (t + 1) ∧ ht (h0 i) (ε i) t = (a : ℤ) + 1 then w i * ε i t else 0) -
          (if alive (h0 i) (ε i) (t + 1) ∧ ht (h0 i) (ε i) t = (a : ℤ) - 1 then
            w i * ε i t else 0)) := by
    intro i _
    by_cases ha : alive (h0 i) (ε i) (t + 1)
    · simp only [ha, true_and, ↓reduceIte]
      set h := ht (h0 i) (ε i) t with hh
      -- `Σ_a p(a) [h = a + 1] = p(h - 1)` and `Σ_a p(a) [h = a - 1] = p(h + 1)`
      have s1 : ∑ a ∈ range r, p (r - 1) a * (if h = (a : ℤ) + 1 then w i * ε i t else 0) =
          p (r - 1) (h - 1) * (w i * ε i t) := by
        by_cases hm : 0 ≤ h - 1 ∧ h - 1 < r
        · obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = h - 1 := ⟨(h - 1).toNat, by omega⟩
          have hbr : b ∈ range r := mem_range.mpr (by omega)
          have hcb : h = (b : ℤ) + 1 := by omega
          rw [sum_eq_single_of_mem b hbr (fun a _ hab => by
            have hca : ¬ (h = (a : ℤ) + 1) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hca)]; ring),
            ite_eq_left_of_eq_true _ _ (eq_true hcb), ← hb]
        · rw [p_eq_zero_of_not_mem _ _ (by omega), zero_mul]
          apply sum_eq_zero
          intro a ha'
          have := mem_range.mp ha'
          have hca : ¬ (h = (a : ℤ) + 1) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hca), mul_zero]
      have s2 : ∑ a ∈ range r, p (r - 1) a * (if h = (a : ℤ) - 1 then w i * ε i t else 0) =
          p (r - 1) (h + 1) * (w i * ε i t) := by
        by_cases hm : 0 ≤ h + 1 ∧ h + 1 < r
        · obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = h + 1 := ⟨(h + 1).toNat, by omega⟩
          have hbr : b ∈ range r := mem_range.mpr (by omega)
          have hcb : h = (b : ℤ) - 1 := by omega
          rw [sum_eq_single_of_mem b hbr (fun a _ hab => by
            have hca : ¬ (h = (a : ℤ) - 1) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hca)]; ring),
            ite_eq_left_of_eq_true _ _ (eq_true hcb), ← hb]
        · rw [p_eq_zero_of_not_mem _ _ (by omega), zero_mul]
          apply sum_eq_zero
          intro a ha'
          have := mem_range.mp ha'
          have hca : ¬ (h = (a : ℤ) - 1) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hca), mul_zero]
      simp only [mul_sub, sum_sub_distrib, s1, s2]
      ring
    · simp [ha]
  rw [sum_congr rfl key, ← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [← mul_sum, sum_sub_distrib]


/-! ## The Collatz walk -/

open CatalanFirstPassage

/-- The step `ε_t(x) = ±1` by the parity of the `t`-th shortcut iterate. -/
def eps (x t : ℕ) : ℤ := if bit x t = true then 1 else -1

theorem eps_pm (x t : ℕ) : eps x t = 1 ∨ eps x t = -1 := by
  unfold eps
  split <;> simp

theorem ht_eq (x : ℕ) : ∀ t, ht 2 (eps x) t = 2 - excess x t
  | 0 => by simp [ht, excess_zero]
  | t + 1 => by
      rw [ht_succ, ht_eq x t, excess_succ]
      unfold eps
      ring

/-- `FirstPassage N x` is the first zero of `h_t = 2 - excess x t` at time `N`. -/
theorem firstPassage_iff_hit (x N : ℕ) :
    FirstPassage N x ↔ alive 2 (eps x) N ∧ ht 2 (eps x) N = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [ht_eq]
      have := h2 i hi
      omega
    · rw [ht_eq, h1]
      ring
  · rintro ⟨ha, hz⟩
    refine ⟨?_, fun j hj => ?_⟩
    · rw [ht_eq] at hz
      linarith
    · have hpos := ht_pos (h0 := 2) (by norm_num) (eps_pm x) j (fun i hi => ha i (by omega))
      rw [ht_eq] at hpos
      linarith

/-- The identity for one start. -/
theorem firstPassage_telescope (x N L : ℕ) (hL : L ≤ N) :
    (open Classical in if FirstPassage N x then (1 : ℚ) else 0) = G 2 (eps x) N (N - L) +
      ∑ r ∈ Icc 1 L, (open Classical in if alive 2 (eps x) (N - r + 1) then
        (eps x (N - r) : ℚ) *
          (p (r - 1) (ht 2 (eps x) (N - r) - 1) - p (r - 1) (ht 2 (eps x) (N - r) + 1)) / 2
      else 0) := by
  classical
  rw [← hit_eq_telescope (h0 := 2) (by norm_num) (eps_pm x) N L hL, G_self]
  by_cases h : FirstPassage N x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true ((firstPassage_iff_hit x N).mp h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _
        (eq_false (fun h' => h ((firstPassage_iff_hit x N).mpr h')))]

/-- `D_r(h)`: the weighted signed steps at time `N - r` of the starts that have not hit `0` by
then (`τ > N - r`) and sit at height `h`. -/
noncomputable def D (X : Finset ℕ) (w : ℕ → ℚ) (N r : ℕ) (h : ℤ) : ℚ :=
  open Classical in
  ∑ x ∈ X, if alive 2 (eps x) (N - r + 1) ∧ ht 2 (eps x) (N - r) = h then w x * eps x (N - r)
    else 0

/-- **The identity of n-69007cc3c5** for any finite set of starts with weights `w`. -/
theorem weighted_telescope (X : Finset ℕ) (w : ℕ → ℚ) (N L : ℕ) (hL : L ≤ N) :
    (open Classical in ∑ x ∈ X.filter (fun x => FirstPassage N x), w x) =
      (∑ x ∈ X, w x * G 2 (eps x) N (N - L)) +
      (1 / 2) * ∑ r ∈ Icc 1 L, ∑ a ∈ range r,
        p (r - 1) a * (D X w N r ((a : ℤ) + 1) - D X w N r ((a : ℤ) - 1)) := by
  classical
  rw [sum_filter]
  have per : ∀ x ∈ X, (if FirstPassage N x then w x else 0) =
      w x * G 2 (eps x) N (N - L) +
      ∑ r ∈ Icc 1 L, w x * (if alive 2 (eps x) (N - r + 1) then
        (eps x (N - r) : ℚ) *
          (p (r - 1) (ht 2 (eps x) (N - r) - 1) - p (r - 1) (ht 2 (eps x) (N - r) + 1)) / 2
      else 0) := by
    intro x _
    have e : (if FirstPassage N x then w x else 0) =
        w x * (if FirstPassage N x then (1 : ℚ) else 0) := by
      split_ifs <;> ring
    rw [e, firstPassage_telescope x N L hL, mul_add, mul_sum]
  rw [sum_congr rfl per, sum_add_distrib, sum_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  have hr1 : 0 < r := (mem_Icc.mp hr).1
  have hreg := regroup X w (fun _ => 2) eps (N - r) r hr1
  rw [hreg]
  rfl

end SignedFirstPassage

#print axioms SignedFirstPassage.hit_eq_telescope
#print axioms SignedFirstPassage.G_self
#print axioms SignedFirstPassage.p_eq_zero_of_not_mem
#print axioms SignedFirstPassage.regroup
#print axioms SignedFirstPassage.firstPassage_iff_hit
#print axioms SignedFirstPassage.firstPassage_telescope
#print axioms SignedFirstPassage.weighted_telescope
