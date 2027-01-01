import Mathlib
import Collatz.Community.Ledger.RidoutOfAbc

/-!
# Theorem W (abc-cycles §2): one abc triple for an orbit window of `T_d`

Hypothesis: `RidoutOfAbc.AbcExplicit` (verbatim copy of lsernau/abc-lean `abc_explicit`),
`T_n = 2^2^(12n+89)`, kept abstract in the core (`window_core`) so no tactic touches the tower.

World `d ≥ 1`: `T_d(x) = x/2` (x even), `(3x+d)/2` (x odd). We take any sequence `x : ℕ → ℕ`
with `2 x_{t+1} = x_t` (x_t even) and `2 x_{t+1} = 3 x_t + d` (x_t odd) (`IsOrbit d x`);
`orbit_isOrbit` shows the iterates of the concrete map `Td d` are such a sequence for odd `d`.
Put `u_t = x_t + d`.

* `window_identity`: `2^N u_N = 3^{O_N} u_0 + G_N` with `O_N` the number of odd dates `< N`
  and `G_N = d·∑_{t<N even} 2^t 3^{#odd dates in (t,N)}` (given recursively by `wG`).
* `wG_pos`: `G_N > 0` if the window has an even date.
* `window_product`: `R := 1 − ∏_{t<N even} (1 + d/u_t)⁻¹ = G_N / (2^N u_N)`.
* `radical_window_le`: `rad(3^a u · 2^b v) ≤ 6 u^♭ v^♭`, `u^♭ = flat u = rad` of the part
  of `u` prime to 6.
* `abc_rad_ac`: for `A + G = C` (positive), abc gives `C ≤ e^T (rad(A·C) · G)^{1+1/(n+1)}`
  (the gcd triple `(A/g, G/g, C/g)` is pairwise coprime, `rad` of it `≤ rad(AC)·G/g`).
* **`theoremW`**: for every orbit window with an even date and every `n`,
  `1/R ≤ 6 u_0^♭ u_N^♭ · exp(T_n (n+1)/(n+2)) · (2^N u_N)^{1/(n+2)}`.
-/

namespace CollatzConjecture.Ledger.WindowAbcTriple

open UniqueFactorizationMonoid CollatzConjecture.Ledger.RidoutOfAbc

/-- The concrete map of world `d`. -/
def Td (d x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + d) / 2

/-- A `T_d`-orbit, in the division-free form. -/
def IsOrbit (d : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ t, (x t % 2 = 0 → 2 * x (t + 1) = x t) ∧ (x t % 2 = 1 → 2 * x (t + 1) = 3 * x t + d)

theorem orbit_isOrbit {d : ℕ} (hd : d % 2 = 1) (x₀ : ℕ) :
    IsOrbit d (fun t => (Td d)^[t] x₀) := by
  intro t
  simp only [Function.iterate_succ_apply']
  set y := (Td d)^[t] x₀
  constructor
  · intro h; simp only [Td, h, ite_true]; omega
  · intro h; simp only [Td, h]; simp; omega

/-- Number of odd dates `< N`. -/
def wO (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => if x N % 2 = 1 then wO x N + 1 else wO x N

/-- The middle term `G_N = d ∑_{t<N even} 2^t 3^{#odd dates in (t,N)}`, recursively. -/
def wG (d : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => if x N % 2 = 1 then 3 * wG d x N else wG d x N + d * 2 ^ N

/-- The set of even dates `< N`. -/
def evenDates (x : ℕ → ℕ) (N : ℕ) : Finset ℕ := (Finset.range N).filter (fun t => x t % 2 = 0)

/-- **Window identity**: `2^N (x_N + d) = 3^{O_N} (x_0 + d) + G_N`. -/
theorem window_identity {d : ℕ} {x : ℕ → ℕ} (hx : IsOrbit d x) (N : ℕ) :
    2 ^ N * (x N + d) = 3 ^ wO x N * (x 0 + d) + wG d x N := by
  induction N with
  | zero => simp [wO, wG]
  | succ N ih =>
    rcases Nat.mod_two_eq_zero_or_one (x N) with h | h
    · have h2 := (hx N).1 h
      have : x N % 2 ≠ 1 := by omega
      simp only [wO, wG, this, ite_false]
      calc 2 ^ (N + 1) * (x (N + 1) + d) = 2 ^ N * (2 * x (N + 1) + 2 * d) := by ring
        _ = 2 ^ N * (x N + d) + d * 2 ^ N := by rw [h2]; ring
        _ = _ := by rw [ih]; ring
    · have h2 := (hx N).2 h
      simp only [wO, wG, h, ite_true]
      calc 2 ^ (N + 1) * (x (N + 1) + d) = 2 ^ N * (2 * x (N + 1) + 2 * d) := by ring
        _ = 3 * (2 ^ N * (x N + d)) := by rw [h2]; ring
        _ = _ := by rw [ih]; ring

/-- `G_N > 0` as soon as the window has an even date. -/
theorem wG_pos {d : ℕ} (hd : 0 < d) {x : ℕ → ℕ} (N : ℕ) (hE : (evenDates x N).Nonempty) :
    0 < wG d x N := by
  induction N with
  | zero => simp [evenDates] at hE
  | succ N ih =>
    rcases Nat.mod_two_eq_zero_or_one (x N) with h | h
    · have : x N % 2 ≠ 1 := by omega
      simp only [wG, this, ite_false]; positivity
    · have hE' : (evenDates x N).Nonempty := by
        obtain ⟨t, ht⟩ := hE
        simp only [evenDates, Finset.mem_filter, Finset.mem_range] at ht
        refine ⟨t, ?_⟩
        simp only [evenDates, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ht.2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht.1 with h1 | h1
        · exact h1
        · subst h1; omega
      simp only [wG, h, ite_true]; have := ih hE'; omega

/-- Product formula: `3^{O_N} u_0 / (2^N u_N) = ∏_{t<N even} (1 + d/u_t)⁻¹`. -/
theorem window_ratio {d : ℕ} (hd : 0 < d) {x : ℕ → ℕ} (hx : IsOrbit d x) (N : ℕ) :
    ((3 : ℝ) ^ wO x N * ((x 0 : ℝ) + d)) / ((2 : ℝ) ^ N * ((x N : ℝ) + d)) =
      ∏ t ∈ evenDates x N, (1 + (d : ℝ) / ((x t : ℝ) + d))⁻¹ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  induction N with
  | zero =>
    have : (0 : ℝ) < (x 0 : ℝ) + d := by positivity
    simp [wO, evenDates, this.ne']
  | succ N ih =>
    have hsplit : evenDates x (N + 1) =
        if x N % 2 = 0 then insert N (evenDates x N) else evenDates x N := by
      simp only [evenDates, Finset.range_add_one, Finset.filter_insert]
    have hu : (0 : ℝ) < (x N : ℝ) + d := by positivity
    have hu1 : (0 : ℝ) < (x (N + 1) : ℝ) + d := by positivity
    rcases Nat.mod_two_eq_zero_or_one (x N) with h | h
    · have h2 := (hx N).1 h
      have h2R : (2 : ℝ) * x (N + 1) = x N := by exact_mod_cast h2
      have hne : x N % 2 ≠ 1 := by omega
      have hnot : N ∉ evenDates x N := by simp [evenDates]
      rw [hsplit, if_pos h, Finset.prod_insert hnot, ← ih]
      simp only [wO, hne, ite_false, pow_succ]
      have h3 : (1 + (d : ℝ) / ((x N : ℝ) + d))⁻¹ = ((x N : ℝ) + d) / ((x N : ℝ) + 2 * d) := by
        field_simp; ring
      rw [h3]
      have : (x (N + 1) : ℝ) = x N / 2 := by linarith
      rw [this]; field_simp
    · have h2 := (hx N).2 h
      have h2R : (2 : ℝ) * x (N + 1) = 3 * x N + d := by exact_mod_cast h2
      have hne : x N % 2 ≠ 0 := by omega
      rw [hsplit, if_neg hne, ← ih]
      simp only [wO, h, ite_true, pow_succ]
      have : (x (N + 1) : ℝ) = (3 * x N + d) / 2 := by linarith
      rw [this]; field_simp; ring

/-- **Product form of `R`**: `1 − ∏_{t<N even} (1 + d/u_t)⁻¹ = G_N / (2^N u_N)`. -/
theorem window_product {d : ℕ} (hd : 0 < d) {x : ℕ → ℕ} (hx : IsOrbit d x) (N : ℕ) :
    1 - ∏ t ∈ evenDates x N, (1 + (d : ℝ) / ((x t : ℝ) + d))⁻¹ =
      (wG d x N : ℝ) / ((2 : ℝ) ^ N * ((x N : ℝ) + d)) := by
  rw [← window_ratio hd hx N]
  have hid : ((2 ^ N * (x N + d) : ℕ) : ℝ) = ((3 ^ wO x N * (x 0 + d) + wG d x N : ℕ) : ℝ) := by
    rw [window_identity hx N]
  push_cast at hid
  have hC : (0 : ℝ) < (2 : ℝ) ^ N * ((x N : ℝ) + d) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  field_simp
  linarith

/-! ## Radicals -/

/-- `u^♭`: the radical of the part of `u` prime to 6. -/
noncomputable def flat (u : ℕ) : ℕ := radical (ordCompl[3] (ordCompl[2] u))

theorem eq_two_three_flat (u : ℕ) :
    ∃ i j : ℕ, u = 2 ^ i * 3 ^ j * ordCompl[3] (ordCompl[2] u) := by
  refine ⟨u.factorization 2, (ordCompl[2] u).factorization 3, ?_⟩
  rw [mul_assoc, Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]

theorem radical_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) : radical (p ^ k) ≤ p := by
  simpa using radical_prime_pow_mul_le hp k 1 one_ne_zero

/-- `rad(3^a u · 2^b v) ≤ 6 u^♭ v^♭`. -/
theorem radical_window_le (a b u v : ℕ) (hu : u ≠ 0) (hv : v ≠ 0) :
    radical (3 ^ a * u * (2 ^ b * v)) ≤ 6 * flat u * flat v := by
  obtain ⟨i, j, hi⟩ := eq_two_three_flat u
  obtain ⟨i', j', hi'⟩ := eq_two_three_flat v
  set u' := ordCompl[3] (ordCompl[2] u)
  set v' := ordCompl[3] (ordCompl[2] v)
  have hu' : u' ≠ 0 := by rintro h; rw [h] at hi; simp at hi; exact hu hi
  have hv' : v' ≠ 0 := by rintro h; rw [h] at hi'; simp at hi'; exact hv hi'
  have heq : 3 ^ a * u * (2 ^ b * v) = 2 ^ (i + b + i') * 3 ^ (a + j + j') * (u' * v') := by
    rw [hi, hi']; ring
  rw [heq]
  calc radical (2 ^ (i + b + i') * 3 ^ (a + j + j') * (u' * v'))
      ≤ radical (2 ^ (i + b + i') * 3 ^ (a + j + j')) * radical (u' * v') := radical_mul_le _ _
    _ ≤ (radical (2 ^ (i + b + i')) * radical (3 ^ (a + j + j'))) *
          (radical u' * radical v') := Nat.mul_le_mul (radical_mul_le _ _) (radical_mul_le _ _)
    _ ≤ (2 * 3) * (radical u' * radical v') :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (radical_prime_pow_le Nat.prime_two _)
            (radical_prime_pow_le Nat.prime_three _))
    _ = 6 * flat u * flat v := by simp only [flat, u', v']; ring

/-! ## The abc step -/

/-- abc after removing the gcd, with `rad(a·c)` kept together:
`c ≤ e^T (rad(a·c) · b)^{1+1/(n+1)}` for positive `a + b = c`. -/
theorem abc_rad_ac (n : ℕ) {T : ℝ}
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ Real.exp T * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = c) :
    (c : ℝ) ≤ Real.exp T * (((radical (a * c) * b : ℕ) : ℝ)) ^ (1 + 1 / ((n : ℝ) + 1)) := by
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  set g := Nat.gcd a b with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  set a' := a / g
  set b' := b / g
  have hcop : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hgpos
  have haeq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hbeq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have ha' : 0 < a' := Nat.pos_of_mul_pos_left (haeq ▸ ha)
  have hb' : 0 < b' := Nat.pos_of_mul_pos_left (hbeq ▸ hb)
  clear_value a' b'
  subst h
  rw [haeq, hbeq]
  have hc : g * a' + g * b' = g * (a' + b') := by ring
  have key := habc a' b' (a' + b') ha' hb' hcop rfl
  have hrad : radical (a' * b' * (a' + b')) ≤ radical (g * a' * (g * (a' + b'))) * b' := by
    calc radical (a' * b' * (a' + b')) = radical (a' * (a' + b') * b') := by ring_nf
      _ ≤ radical (a' * (a' + b')) * radical b' := radical_mul_le _ _
      _ ≤ radical (g * a' * (g * (a' + b'))) * b' := by
          gcongr
          · exact radical_le_of_dvd ⟨g * g, by ring⟩ (by positivity)
          · exact Nat.radical_le_self_iff.mpr hb'.ne'
  set M : ℕ := radical (g * a' * (g * (a' + b'))) * b' with hM
  have hMpos : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have key2 : ((a' + b' : ℕ) : ℝ) ≤ Real.exp T * (M : ℝ) ^ (1 + ε) := by
    refine key.trans ?_
    gcongr
  rw [hc]
  have hR : ((radical (g * a' * (g * (a' + b'))) * (g * b') : ℕ) : ℝ) = (g : ℝ) * M := by
    rw [hM]; push_cast; ring
  rw [hR, Real.mul_rpow (Nat.cast_nonneg _) hMpos]
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hgpos
  have hgg : (g : ℝ) ≤ (g : ℝ) ^ (1 + ε) := by
    calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (g : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hg1 (by linarith)
  have hKM : 0 ≤ Real.exp T * (M : ℝ) ^ (1 + ε) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hMpos _)
  push_cast
  calc (g : ℝ) * ((a' : ℝ) + b') ≤ g * (Real.exp T * (M : ℝ) ^ (1 + ε)) := by
        gcongr; exact_mod_cast key2
    _ ≤ (g : ℝ) ^ (1 + ε) * (Real.exp T * (M : ℝ) ^ (1 + ε)) := by gcongr
    _ = Real.exp T * ((g : ℝ) ^ (1 + ε) * (M : ℝ) ^ (1 + ε)) := by ring

/-- Real algebra: from `C ≤ e^T (P G)^{1+1/(n+1)}` get `C/G ≤ P e^{T(n+1)/(n+2)} C^{1/(n+2)}`. -/
theorem solve_window (n : ℕ) {T P G C : ℝ} (hP : 0 ≤ P) (hG : 0 < G) (hC : 0 < C)
    (hle : C ≤ Real.exp T * (P * G) ^ (1 + 1 / ((n : ℝ) + 1))) :
    C / G ≤ P * Real.exp (T * ((n + 1) / (n + 2))) * C ^ (1 / ((n : ℝ) + 2)) := by
  set α : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2) with hα
  have hα0 : 0 ≤ α := by positivity
  have hPG : 0 ≤ P * G := mul_nonneg hP hG.le
  have h2 := Real.rpow_le_rpow hC.le hle hα0
  have hexp : (1 + 1 / ((n : ℝ) + 1)) * α = 1 := by rw [hα]; field_simp; ring
  rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hPG _), ← Real.rpow_mul hPG, hexp,
    Real.rpow_one, ← Real.exp_mul] at h2
  -- C = C^α · C^{1/(n+2)}
  have hsplit : C = C ^ α * C ^ (1 / ((n : ℝ) + 2)) := by
    rw [← Real.rpow_add hC]
    have : α + 1 / ((n : ℝ) + 2) = 1 := by rw [hα]; field_simp; ring
    rw [this, Real.rpow_one]
  have hCb : 0 < C ^ (1 / ((n : ℝ) + 2)) := Real.rpow_pos_of_pos hC _
  rw [div_le_iff₀ hG]
  calc C = C ^ α * C ^ (1 / ((n : ℝ) + 2)) := hsplit
    _ ≤ Real.exp (T * α) * (P * G) * C ^ (1 / ((n : ℝ) + 2)) := by gcongr
    _ = P * Real.exp (T * ((n + 1) / (n + 2))) * C ^ (1 / ((n : ℝ) + 2)) * G := by
        rw [hα]; ring

/-- **Theorem W, core** (tower `T` abstract): any window with an even date satisfies
`1/R ≤ 6 u_0^♭ u_N^♭ e^{T(n+1)/(n+2)} (2^N u_N)^{1/(n+2)}`, `R = 1 − ∏_{even}(1+d/u_t)⁻¹`. -/
theorem window_core (n : ℕ) {T : ℝ}
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ Real.exp T * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)))
    {d : ℕ} (hd : 0 < d) {x : ℕ → ℕ} (hx : IsOrbit d x) (N : ℕ)
    (hE : (evenDates x N).Nonempty) :
    1 / (1 - ∏ t ∈ evenDates x N, (1 + (d : ℝ) / ((x t : ℝ) + d))⁻¹) ≤
      6 * (flat (x 0 + d) : ℝ) * (flat (x N + d) : ℝ) * Real.exp (T * ((n + 1) / (n + 2))) *
        ((2 : ℝ) ^ N * ((x N : ℝ) + d)) ^ (1 / ((n : ℝ) + 2)) := by
  rw [window_product hd hx N]
  set A := 3 ^ wO x N * (x 0 + d)
  set G := wG d x N
  set C := 2 ^ N * (x N + d)
  have hG : 0 < G := wG_pos hd N hE
  have hA : 0 < A := by positivity
  have hid : A + G = C := (window_identity hx N).symm
  have h1 := abc_rad_ac n habc hA hG hid
  have hrad := radical_window_le (wO x N) N (x 0 + d) (x N + d) (by omega) (by omega)
  have hP : ((radical (A * C) : ℕ) : ℝ) ≤ 6 * (flat (x 0 + d) : ℝ) * (flat (x N + d) : ℝ) := by
    exact_mod_cast hrad
  have h2 : (C : ℝ) ≤ Real.exp T *
      ((6 * (flat (x 0 + d) : ℝ) * (flat (x N + d) : ℝ)) * (G : ℝ)) ^ (1 + 1 / ((n : ℝ) + 1)) := by
    refine h1.trans ?_
    gcongr
    push_cast
    gcongr
  have hCpos : (0 : ℝ) < C := by positivity
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have := solve_window n (by positivity) hGpos hCpos h2
  have hCR : (C : ℝ) = (2 : ℝ) ^ N * ((x N : ℝ) + d) := by simp only [C]; push_cast; ring
  rw [one_div_div, ← hCR]
  exact this

/-- **Theorem W** (abc-cycles §2), conditional on `AbcExplicit`. For `d ≥ 1`, any `T_d`-orbit
`x`, any window of `N` steps containing an even date, and every `n`, with `u_t = x_t + d`:
`1/R ≤ 6 u_0^♭ u_N^♭ exp(T_n (n+1)/(n+2)) (2^N u_N)^{1/(n+2)}`,
`R = 1 − ∏_{t<N, x_t even} (1 + d/u_t)⁻¹`, `T_n = 2^2^(12n+89)`. -/
theorem theoremW (h : AbcExplicit) (n : ℕ) {d : ℕ} (hd : 0 < d) {x : ℕ → ℕ}
    (hx : IsOrbit d x) (N : ℕ) (hE : (evenDates x N).Nonempty) :
    1 / (1 - ∏ t ∈ evenDates x N, (1 + (d : ℝ) / ((x t : ℝ) + d))⁻¹) ≤
      6 * (flat (x 0 + d) : ℝ) * (flat (x N + d) : ℝ) *
        Real.exp (2 ^ 2 ^ (12 * n + 89) * ((n + 1) / (n + 2))) *
        ((2 : ℝ) ^ N * ((x N : ℝ) + d)) ^ (1 / ((n : ℝ) + 2)) := by
  refine window_core n ?_ hd hx N hE
  intro a b c ha hb hab habc
  have := h n ha hb hab habc
  exact_mod_cast this

/-- Theorem W for the concrete map `Td d` (odd `d`), started at `x₀`. -/
theorem theoremW_Td (h : AbcExplicit) (n : ℕ) {d : ℕ} (hd : d % 2 = 1) (x₀ N : ℕ)
    (hE : (evenDates (fun t => (Td d)^[t] x₀) N).Nonempty) :
    1 / (1 - ∏ t ∈ evenDates (fun t => (Td d)^[t] x₀) N,
        (1 + (d : ℝ) / ((((Td d)^[t] x₀ : ℕ) : ℝ) + d))⁻¹) ≤
      6 * (flat (x₀ + d) : ℝ) * (flat ((Td d)^[N] x₀ + d) : ℝ) *
        Real.exp (2 ^ 2 ^ (12 * n + 89) * ((n + 1) / (n + 2))) *
        ((2 : ℝ) ^ N * ((((Td d)^[N] x₀ : ℕ) : ℝ) + d)) ^ (1 / ((n : ℝ) + 2)) :=
  theoremW h n (by omega) (orbit_isOrbit hd x₀) N hE

end CollatzConjecture.Ledger.WindowAbcTriple

#print axioms CollatzConjecture.Ledger.WindowAbcTriple.theoremW
#print axioms CollatzConjecture.Ledger.WindowAbcTriple.theoremW_Td
