import Mathlib

/-!
# The run equation for cyclic certificate sums (lo-perword §3.1, critic-17 §3)

Pure algebra over `ℤ`. A sequence `N` with `2^{e_i} N_{i+1} = 3 N_i + D` (this is `N_i = D x_i` for
a rational lap `2^{e_i} x_{i+1} = 3 x_i + 1`). A *run* is a block of consecutive positions
`a, …, a+L-1` joined by `e = 1` steps; it ends at a position with `e ≥ 2`.

* `run_geom`: inside a run, `2^i (N_i + D) = 3^i (N_0 + D)`.
* `run_core` (single run, division-free):
  `2^{L-1} Σ_{i<L} c_i N_i = (N_0 + D) q_L(c) − 2^{L-1} D Σ_{i<L} c_i`,
  with `q_L(c) = Σ_{i<L} c_i 3^i 2^{L-1-i}`.
* `run_eq`: if `N_0 + D = 2^L W` then `Σ_{i<L} c_i N_i = 2 W q_L(c) − D Σ_{i<L} c_i`.
* `run_floor`: if `D`, `N_{L-1}` are odd and `4 ∣ 3 N_{L-1} + D` (the run ends with `e ≥ 2`), then
  `N_0 + D = 2^L W` with `W` odd; hence `2^L ≤ |N_0 + D|`.
* `runQ_eq_zero` / `runQ_injective`: rigidity, `q_L(δ) = 0` with `|δ_i| ≤ 2` forces `δ = 0`, so `q_L`
  is injective on `{-1,0,1}^L` (3-adic leading term).
* `run_equation` (cyclic version): for runs `[a_k, a_{k+1})`, `k < m`, of one period,
  `Σ c_i N_i = 2 Σ_k W_k q_{L_k}(c|run k) − D Σ c_i`, with `W_k = (N_{a_k} + D)/2^{L_k}` odd.
-/

namespace CollatzConjecture.Ceiling.RunEquation

open Finset

/-- `q_L(c) = Σ_{i<L} c_i 3^i 2^{L-1-i}`. -/
def runQ (L : ℕ) (c : ℕ → ℤ) : ℤ := ∑ i ∈ range L, c i * 3 ^ i * 2 ^ (L - 1 - i)

/-- Inside a run: `2^i (N_i + D) = 3^i (N_0 + D)`. -/
theorem run_geom (N : ℕ → ℤ) (D : ℤ) (L : ℕ)
    (h : ∀ i, i + 1 < L → 2 * N (i + 1) = 3 * N i + D) :
    ∀ i, i < L → 2 ^ i * (N i + D) = 3 ^ i * (N 0 + D) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := h i hi
    have h2 := ih (by omega)
    calc 2 ^ (i + 1) * (N (i + 1) + D) = 2 ^ i * (2 * N (i + 1) + 2 * D) := by ring
      _ = 3 * (2 ^ i * (N i + D)) := by rw [h1]; ring
      _ = 3 ^ (i + 1) * (N 0 + D) := by rw [h2]; ring

/-- Single-run core identity (division-free). -/
theorem run_core (N : ℕ → ℤ) (D : ℤ) (L : ℕ)
    (h : ∀ i, i + 1 < L → 2 * N (i + 1) = 3 * N i + D) (c : ℕ → ℤ) :
    2 ^ (L - 1) * ∑ i ∈ range L, c i * N i
      = (N 0 + D) * runQ L c - 2 ^ (L - 1) * D * ∑ i ∈ range L, c i := by
  have hg := run_geom N D L h
  rw [eq_sub_iff_add_eq, mul_assoc, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, runQ, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < L := mem_range.mp hi
  have hp : (2 : ℤ) ^ (L - 1) = 2 ^ (L - 1 - i) * 2 ^ i := by
    rw [← pow_add]; congr 1; omega
  calc 2 ^ (L - 1) * (c i * N i) + 2 ^ (L - 1) * (D * c i)
      = c i * 2 ^ (L - 1 - i) * (2 ^ i * (N i + D)) := by rw [hp]; ring
    _ = (N 0 + D) * (c i * 3 ^ i * 2 ^ (L - 1 - i)) := by rw [hg i hi']; ring

/-- Run equation for one run: `N_0 + D = 2^L W ⇒ Σ c_i N_i = 2 W q_L(c) − D Σ c_i`. -/
theorem run_eq (N : ℕ → ℤ) (D W : ℤ) (L : ℕ)
    (h : ∀ i, i + 1 < L → 2 * N (i + 1) = 3 * N i + D) (hW : N 0 + D = 2 ^ L * W)
    (c : ℕ → ℤ) :
    ∑ i ∈ range L, c i * N i = 2 * W * runQ L c - D * ∑ i ∈ range L, c i := by
  rcases L with _ | l
  · simp [runQ]
  · have hc := run_core N D (l + 1) h c
    simp only [Nat.add_sub_cancel, hW] at hc
    have h2 : (0 : ℤ) < 2 ^ l := by positivity
    have : 2 ^ l * (∑ i ∈ range (l + 1), c i * N i)
        = 2 ^ l * (2 * W * runQ (l + 1) c - D * ∑ i ∈ range (l + 1), c i) := by
      rw [hc]; ring
    exact mul_left_cancel₀ h2.ne' this

/-- Run floor: a run of length `L ≥ 1` ending with `e ≥ 2` (`4 ∣ 3 N_{L-1} + D`), with `D` and
`N_{L-1}` odd, has `N_0 + D = 2^L W` with `W` odd. -/
theorem run_floor (N : ℕ → ℤ) (D : ℤ) (L : ℕ) (hL : 0 < L)
    (h : ∀ i, i + 1 < L → 2 * N (i + 1) = 3 * N i + D)
    (hD : Odd D) (hN : Odd (N (L - 1))) (h4 : (4 : ℤ) ∣ 3 * N (L - 1) + D) :
    ∃ W : ℤ, Odd W ∧ N 0 + D = 2 ^ L * W := by
  have hg := run_geom N D L h (L - 1) (by omega)
  -- N_{L-1} + D = 2 u with u odd
  obtain ⟨d, hd⟩ := hD
  obtain ⟨n, hn⟩ := hN
  obtain ⟨t, ht⟩ := h4
  set u : ℤ := 2 * (t - n) - 1
  have hu' : N (L - 1) + D = 2 * u := by omega
  have huodd : Odd u := ⟨t - n - 1, by omega⟩
  have key : 2 ^ L * u = 3 ^ (L - 1) * (N 0 + D) := by
    rw [← hg, hu']
    calc (2 : ℤ) ^ L * u = 2 ^ (L - 1 + 1) * u := by congr 2; omega
      _ = 2 ^ (L - 1) * (2 * u) := by ring
  have hdvd : (2 : ℤ) ^ L ∣ N 0 + D := by
    have h1 : (2 : ℤ) ^ L ∣ 3 ^ (L - 1) * (N 0 + D) := ⟨u, key.symm⟩
    have hcop : IsCoprime ((2 : ℤ) ^ L) (3 ^ (L - 1)) := by
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_gcd_eq_one]; rfl
    exact hcop.dvd_of_dvd_mul_left h1
  obtain ⟨W, hW⟩ := hdvd
  refine ⟨W, ?_, hW⟩
  have h2 : (0 : ℤ) < 2 ^ L := by positivity
  have hu3 : u = 3 ^ (L - 1) * W := by
    apply mul_left_cancel₀ h2.ne'
    rw [key, hW]; ring
  rw [hu3] at huodd
  exact (Int.odd_mul.mp huodd).2

/-- Run floor, size form: `2^L ≤ |N_0 + D|`. -/
theorem run_floor_abs (N : ℕ → ℤ) (D : ℤ) (L : ℕ) (hL : 0 < L)
    (h : ∀ i, i + 1 < L → 2 * N (i + 1) = 3 * N i + D)
    (hD : Odd D) (hN : Odd (N (L - 1))) (h4 : (4 : ℤ) ∣ 3 * N (L - 1) + D) :
    2 ^ L ≤ |N 0 + D| := by
  obtain ⟨W, hW, hEq⟩ := run_floor N D L hL h hD hN h4
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  rw [hEq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ L)]
  have : 1 ≤ |W| := Int.one_le_abs hW0
  nlinarith [(by positivity : (0 : ℤ) < 2 ^ L)]

theorem runQ_sub (L : ℕ) (c c' : ℕ → ℤ) : runQ L c - runQ L c' = runQ L (fun i => c i - c' i) := by
  simp only [runQ, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => by ring

/-- Rigidity: `q_L(δ) = 0` with `|δ_i| ≤ 2` forces `δ_i = 0` for all `i < L`. -/
theorem runQ_eq_zero (L : ℕ) (δ : ℕ → ℤ) (hδ : ∀ i, i < L → |δ i| ≤ 2) (h0 : runQ L δ = 0) :
    ∀ i, i < L → δ i = 0 := by
  by_contra hne
  push Not at hne
  have hex : ∃ i, i < L ∧ δ i ≠ 0 := hne
  classical
  set i₀ := Nat.find hex
  have hspec : i₀ < L ∧ δ i₀ ≠ 0 := Nat.find_spec hex
  have hmin : ∀ j, j < i₀ → j < L → δ j = 0 := by
    intro j hj hjL
    by_contra hj0
    exact Nat.find_min hex hj ⟨hjL, hj0⟩
  have hmem : i₀ ∈ range L := mem_range.mpr hspec.1
  have hsplit := (add_sum_erase (range L) (fun i => δ i * 3 ^ i * 2 ^ (L - 1 - i)) hmem)
  rw [← runQ, h0] at hsplit
  have hrest : (3 : ℤ) ^ (i₀ + 1) ∣
      ∑ x ∈ (range L).erase i₀, δ x * 3 ^ x * 2 ^ (L - 1 - x) := by
    apply dvd_sum
    intro j hj
    rcases mem_erase.mp hj with ⟨hji, hjL⟩
    have hjL' := mem_range.mp hjL
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · simp [hmin j hlt hjL']
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow 3 (by omega)) _) _
  have hlead : (3 : ℤ) ^ (i₀ + 1) ∣ δ i₀ * 3 ^ i₀ * 2 ^ (L - 1 - i₀) := by
    have : δ i₀ * 3 ^ i₀ * 2 ^ (L - 1 - i₀)
        = 0 - ∑ x ∈ (range L).erase i₀, δ x * 3 ^ x * 2 ^ (L - 1 - x) := by
      rw [← hsplit]; ring
    rw [this]; exact dvd_sub (dvd_zero _) hrest
  have h3 : (3 : ℤ) ∣ δ i₀ * 2 ^ (L - 1 - i₀) := by
    have hpos : (3 : ℤ) ^ i₀ ≠ 0 := by positivity
    rw [pow_succ, show δ i₀ * 3 ^ i₀ * 2 ^ (L - 1 - i₀) = 3 ^ i₀ * (δ i₀ * 2 ^ (L - 1 - i₀)) by
      ring] at hlead
    exact (mul_dvd_mul_iff_left hpos).mp hlead
  have hcop : IsCoprime (3 : ℤ) (2 ^ (L - 1 - i₀)) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  have h3' : (3 : ℤ) ∣ δ i₀ := hcop.dvd_of_dvd_mul_right h3
  have hb := hδ i₀ hspec.1
  obtain ⟨k, hk⟩ := h3'
  rw [abs_le] at hb
  exact hspec.2 (by omega)

/-- `q_L` is injective on ternary blocks `{-1,0,1}^L` (indeed on any blocks with entries in
`[-1,1]`). -/
theorem runQ_injective (L : ℕ) (c c' : ℕ → ℤ) (hc : ∀ i, i < L → |c i| ≤ 1)
    (hc' : ∀ i, i < L → |c' i| ≤ 1) (h : runQ L c = runQ L c') :
    ∀ i, i < L → c i = c' i := by
  intro i hi
  have := runQ_eq_zero L (fun i => c i - c' i)
    (fun j hj => (abs_sub _ _).trans (by linarith [hc j hj, hc' j hj])) (by
      rw [← runQ_sub, h, sub_self]) i hi
  simpa [sub_eq_zero] using this

/-- Splitting a sum over `[a_0, a_m)` into the runs `[a_k, a_{k+1})`. -/
theorem sum_runs (f : ℕ → ℤ) (a : ℕ → ℕ) (m : ℕ) (ha : ∀ k, k < m → a k ≤ a (k + 1)) :
    ∑ i ∈ Ico (a 0) (a m), f i
      = ∑ k ∈ range m, ∑ i ∈ range (a (k + 1) - a k), f (a k + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmono : a 0 ≤ a m := by
      have : ∀ j, j ≤ m → a 0 ≤ a j := by
        intro j
        induction j with
        | zero => intro _; exact le_rfl
        | succ j ihj => intro hj; exact (ihj (by omega)).trans (ha j (by omega))
      exact this m le_rfl
    rw [← sum_Ico_consecutive _ hmono (ha m (by omega)), ih (fun k hk => ha k (by omega)),
      sum_range_succ, sum_Ico_eq_sum_range]

/-- **Run equation, general form.** Runs `[a_k, a_{k+1})`, `k < m`, inside each of which
`e_i = 1`; if `N_{a_k} + D = 2^{L_k} W_k` then
`Σ_{a_0 ≤ i < a_m} c_i N_i = 2 Σ_k W_k q_{L_k}(c|run k) − D Σ c_i`. -/
theorem run_equation_of_W (e : ℕ → ℕ) (N : ℕ → ℤ) (D : ℤ)
    (hcyc : ∀ i, 2 ^ e i * N (i + 1) = 3 * N i + D)
    (a : ℕ → ℕ) (m : ℕ) (ha : ∀ k, k < m → a k ≤ a (k + 1))
    (hrun : ∀ k, k < m → ∀ i, a k ≤ i → i + 1 < a (k + 1) → e i = 1)
    (W : ℕ → ℤ) (hW : ∀ k, k < m → N (a k) + D = 2 ^ (a (k + 1) - a k) * W k)
    (c : ℕ → ℤ) :
    ∑ i ∈ Ico (a 0) (a m), c i * N i
      = 2 * ∑ k ∈ range m, W k * runQ (a (k + 1) - a k) (fun i => c (a k + i))
        - D * ∑ i ∈ Ico (a 0) (a m), c i := by
  rw [sum_runs _ a m ha, sum_runs _ a m ha, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have hstep : ∀ i, i + 1 < a (k + 1) - a k →
      2 * N (a k + (i + 1)) = 3 * N (a k + i) + D := by
    intro i hi
    have he := hrun k hk' (a k + i) (by omega) (by omega)
    have := hcyc (a k + i)
    rw [he, pow_one] at this
    simpa [add_assoc] using this
  have := run_eq (fun i => N (a k + i)) D (W k) (a (k + 1) - a k) hstep
    (by simpa using hW k hk') (fun i => c (a k + i))
  rw [this]; ring

/-- **Run equation, cycle form** (lo-perword §3.1). Odd `D`, odd `N_i`, runs `[a_k, a_{k+1})`
nonempty, joined inside by `e = 1` steps and ending with `e ≥ 2`. Then
`W_k := (N_{a_k} + D) / 2^{L_k}` is an odd integer with `N_{a_k} + D = 2^{L_k} W_k`, and
`Σ_{a_0 ≤ i < a_m} c_i N_i = 2 Σ_k W_k q_{L_k}(c|run k) − D Σ c_i`. -/
theorem run_equation (e : ℕ → ℕ) (N : ℕ → ℤ) (D : ℤ)
    (hcyc : ∀ i, 2 ^ e i * N (i + 1) = 3 * N i + D)
    (hD : Odd D) (hN : ∀ i, Odd (N i))
    (a : ℕ → ℕ) (m : ℕ) (ha : ∀ k, k < m → a k < a (k + 1))
    (hrun : ∀ k, k < m → ∀ i, a k ≤ i → i + 1 < a (k + 1) → e i = 1)
    (hend : ∀ k, k < m → 2 ≤ e (a (k + 1) - 1)) :
    (∀ k, k < m → Odd ((N (a k) + D) / 2 ^ (a (k + 1) - a k)) ∧
        N (a k) + D = 2 ^ (a (k + 1) - a k) * ((N (a k) + D) / 2 ^ (a (k + 1) - a k))) ∧
    ∀ c : ℕ → ℤ, ∑ i ∈ Ico (a 0) (a m), c i * N i
      = 2 * ∑ k ∈ range m, (N (a k) + D) / 2 ^ (a (k + 1) - a k) *
            runQ (a (k + 1) - a k) (fun i => c (a k + i))
        - D * ∑ i ∈ Ico (a 0) (a m), c i := by
  have hWk : ∀ k, k < m → Odd ((N (a k) + D) / 2 ^ (a (k + 1) - a k)) ∧
      N (a k) + D = 2 ^ (a (k + 1) - a k) * ((N (a k) + D) / 2 ^ (a (k + 1) - a k)) := by
    intro k hk
    have hak := ha k hk
    have hstep : ∀ i, i + 1 < a (k + 1) - a k →
        2 * N (a k + (i + 1)) = 3 * N (a k + i) + D := by
      intro i hi
      have he := hrun k hk (a k + i) (by omega) (by omega)
      have := hcyc (a k + i)
      rw [he, pow_one] at this
      simpa [add_assoc] using this
    have hlast : a k + (a (k + 1) - a k - 1) = a (k + 1) - 1 := by omega
    have h4 : (4 : ℤ) ∣ 3 * N (a k + (a (k + 1) - a k - 1)) + D := by
      rw [hlast, ← hcyc (a (k + 1) - 1)]
      have h4e : (4 : ℤ) ∣ 2 ^ e (a (k + 1) - 1) := by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (hend k hk)
      exact Dvd.dvd.mul_right h4e _
    obtain ⟨W, hWodd, hW⟩ := run_floor (fun i => N (a k + i)) D (a (k + 1) - a k) (by omega)
      hstep hD (hN _) h4
    simp only [add_zero] at hW
    have hq : (N (a k) + D) / 2 ^ (a (k + 1) - a k) = W := by
      rw [hW]; exact Int.mul_ediv_cancel_left _ (by positivity)
    rw [hq]; exact ⟨hWodd, hW⟩
  refine ⟨hWk, fun c => ?_⟩
  exact run_equation_of_W e N D hcyc a m (fun k hk => (ha k hk).le) hrun _
    (fun k hk => (hWk k hk).2) c

end CollatzConjecture.Ceiling.RunEquation

#print axioms CollatzConjecture.Ceiling.RunEquation.run_equation
#print axioms CollatzConjecture.Ceiling.RunEquation.runQ_injective
#print axioms CollatzConjecture.Ceiling.RunEquation.run_floor_abs
