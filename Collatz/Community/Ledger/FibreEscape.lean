import Mathlib

/-! # FIBRE world: escape on the invariant line `u = 1`, with an aperiodic word

The map `fibre` on `ℤ × ℤ`:
* `u` odd:  `(u, a) ↦ ((3u − 1)/2, gA a)`, where
  `gA a = (5a+1)/2` (a odd), `3a/2` (a ≡ 0 mod 4), `a/2` (a ≡ 2 mod 4);
* `u` even: `(u, a) ↦ (⌊u/2⌋, ⌊a/2⌋)`.

(Integer `/` is Euclidean division, i.e. floor division by `2`.)

Results (Theorem F1 of the aperiodic-fake note):
* `fibre_u_one`, `fibre_iterate_u_one`: the line `u = 1` is invariant and `a` follows `gA`.
* `fibre_growth`: `5^⌊n/2⌋ · a₀ ≤ 2 · 4^⌊n/2⌋ · a_n` for `a₀ ≥ 1` (sharp at `a₀ = 2, n = 1`);
  `fibre_growth_rat` is the same over `ℚ`.
* `fibre_escape`: `a_n → ∞`.
* `fibre_word_aperiodic`: the letter word of the orbit of `(1, a₀)` is not eventually periodic.
-/

namespace CollatzConjecture.FibreEscape

/-- The fibre map `g` on the `a`-coordinate. -/
def gA (a : ℤ) : ℤ :=
  if a % 2 = 1 then (5 * a + 1) / 2 else if a % 4 = 0 then 3 * a / 2 else a / 2

/-- The FIBRE map on `ℤ × ℤ`. -/
def fibre (p : ℤ × ℤ) : ℤ × ℤ :=
  if p.1 % 2 = 1 then ((3 * p.1 - 1) / 2, gA p.2) else (p.1 / 2, p.2 / 2)

/-- The multiplier of `gA` at `a`: 5, 3 or 1. -/
def mult (a : ℤ) : ℕ :=
  if a % 2 = 1 then 5 else if a % 4 = 0 then 3 else 1

/-- The growth letter of FIBRE at a point: the pair of multipliers (u-multiplier, a-multiplier). -/
def fibreLetter (p : ℤ × ℤ) : ℕ × ℕ :=
  if p.1 % 2 = 1 then (3, mult p.2) else (1, 1)

/-! ## 1. The invariant line `u = 1` -/

theorem fibre_u_one (a : ℤ) : fibre (1, a) = (1, gA a) := by
  simp [fibre]

theorem fibre_iterate_u_one (n : ℕ) (a : ℤ) :
    fibre^[n] (1, a) = (1, gA^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, fibre_u_one, ih, ← Function.iterate_succ_apply]

theorem fibreLetter_u_one (a : ℤ) : fibreLetter (1, a) = (3, mult a) := by
  simp [fibreLetter]

/-! ## Basic facts about `gA` -/

theorem gA_odd {a : ℤ} (h : a % 2 = 1) : 2 * gA a = 5 * a + 1 := by
  unfold gA; split_ifs; omega

theorem gA_zero {a : ℤ} (h : a % 4 = 0) : 2 * gA a = 3 * a := by
  unfold gA; split_ifs <;> omega

theorem gA_two {a : ℤ} (h : a % 4 = 2) : 2 * gA a = a := by
  unfold gA; split_ifs <;> omega

theorem gA_pos {a : ℤ} (ha : 1 ≤ a) : 1 ≤ gA a := by
  rcases (show a % 2 = 1 ∨ a % 4 = 0 ∨ a % 4 = 2 by omega) with h | h | h
  · have := gA_odd h; omega
  · have := gA_zero h; omega
  · have := gA_two h; omega

theorem gA_iterate_pos {a : ℤ} (ha : 1 ≤ a) (n : ℕ) : 1 ≤ gA^[n] a := by
  induction n generalizing a with
  | zero => simpa using ha
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (gA_pos ha)

/-! ## 2. Growth: pair each halving with the following `×5/2` step -/

theorem fibre_growth_int (n : ℕ) :
    ∀ a : ℤ, 1 ≤ a → 5 ^ (n / 2) * a ≤ 2 * 4 ^ (n / 2) * gA^[n] a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha
  rcases n with _ | n
  · simp; omega
  · by_cases h2 : a % 4 = 2
    · rcases n with _ | m
      · simp
        have := gA_two h2; omega
      · -- halving followed by a ×5/2 step
        have hb := gA_two h2
        have hbodd : gA a % 2 = 1 := by omega
        have hc := gA_odd hbodd
        set c := gA (gA a) with hcdef
        have hc1 : 1 ≤ c := gA_pos (gA_pos ha)
        have h4c : 5 * a ≤ 4 * c := by omega
        have IH := ih m (by omega) c hc1
        have hiter : gA^[m + 1 + 1] a = gA^[m] c := by
          simp only [Function.iterate_succ_apply]; rfl
        rw [hiter, show (m + 1 + 1) / 2 = m / 2 + 1 by omega, pow_succ, pow_succ]
        have h5 : (0 : ℤ) ≤ 5 ^ (m / 2) := by positivity
        nlinarith
    · -- a single step with factor ≥ 3/2
      have hb : 3 * a ≤ 2 * gA a := by
        rcases (show a % 2 = 1 ∨ a % 4 = 0 by omega) with h | h
        · have := gA_odd h; omega
        · have := gA_zero h; omega
      have IH := ih n (by omega) (gA a) (gA_pos ha)
      rw [Function.iterate_succ_apply]
      have h5 : (0 : ℤ) ≤ 5 ^ (n / 2) := by positivity
      rcases (show (n + 1) / 2 = n / 2 ∨ (n + 1) / 2 = n / 2 + 1 by omega) with h | h
      · rw [h]; nlinarith
      · rw [h, pow_succ, pow_succ]; nlinarith

/-- **Growth bound** (integer form): for `a₀ ≥ 1`, along the line `u = 1`,
`5^⌊n/2⌋ · a₀ ≤ 2 · 4^⌊n/2⌋ · a_n`. -/
theorem fibre_growth (a₀ : ℤ) (ha : 1 ≤ a₀) (n : ℕ) :
    5 ^ (n / 2) * a₀ ≤ 2 * 4 ^ (n / 2) * (fibre^[n] (1, a₀)).2 := by
  rw [fibre_iterate_u_one]; exact fibre_growth_int n a₀ ha

/-- **Growth bound** over `ℚ`: `a_n ≥ (5/4)^⌊n/2⌋ · a₀ / 2`. -/
theorem fibre_growth_rat (a₀ : ℤ) (ha : 1 ≤ a₀) (n : ℕ) :
    (5 / 4 : ℚ) ^ (n / 2) * a₀ / 2 ≤ ((fibre^[n] (1, a₀)).2 : ℚ) := by
  have h := fibre_growth a₀ ha n
  have hq : ((5 : ℚ) ^ (n / 2) * a₀) ≤ 2 * 4 ^ (n / 2) * ((fibre^[n] (1, a₀)).2 : ℚ) := by
    exact_mod_cast h
  have h4 : (0 : ℚ) < 4 ^ (n / 2) := by positivity
  rw [div_pow, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Sharpness of the growth bound: equality at `a₀ = 2`, `n = 1`. -/
theorem fibre_growth_sharp :
    5 ^ (1 / 2) * (2 : ℤ) = 2 * 4 ^ (1 / 2) * (fibre^[1] (1, 2)).2 := by
  decide

/-! ## 3. Escape -/

theorem four_pow_mul_le (k : ℕ) : (4 : ℤ) ^ k * (4 + k) ≤ 4 * 5 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ, pow_succ]
    have h4 : (0 : ℤ) ≤ 4 ^ k := by positivity
    nlinarith

/-- A linear lower bound: `n ≤ 16 · a_n` along `gA` from `a₀ ≥ 1`. -/
theorem gA_iterate_linear (a : ℤ) (ha : 1 ≤ a) (n : ℕ) : (n : ℤ) ≤ 16 * gA^[n] a := by
  have hg := fibre_growth_int n a ha
  have hk := four_pow_mul_le (n / 2)
  have h4 : (0 : ℤ) < 4 ^ (n / 2) := by positivity
  have h5 : (5 : ℤ) ^ (n / 2) ≤ 5 ^ (n / 2) * a := le_mul_of_one_le_right (by positivity) ha
  have key : (4 : ℤ) ^ (n / 2) * (4 + (n / 2 : ℕ)) ≤ 4 ^ (n / 2) * (8 * gA^[n] a) := by
    nlinarith
  have := le_of_mul_le_mul_left key h4
  have : ((n / 2 : ℕ) : ℤ) * 2 + 1 ≥ n := by omega
  omega

/-- **Escape**: every start `(1, a₀)` with `a₀ ≥ 1` has `a_n → ∞`. -/
theorem fibre_escape (a₀ : ℤ) (ha : 1 ≤ a₀) :
    Filter.Tendsto (fun n => (fibre^[n] (1, a₀)).2) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨16 * M.toNat, fun n hn => ?_⟩
  rw [fibre_iterate_u_one]
  have := gA_iterate_linear a₀ ha n
  omega

/-! ## 4. The word determines the point; aperiodicity -/

/-- If two integers have the same `mult`-word under `gA`, they agree modulo every `2^k`. -/
theorem dvd_of_same_word (k : ℕ) :
    ∀ x y : ℤ, (∀ n, mult (gA^[n] x) = mult (gA^[n] y)) → (2 : ℤ) ^ k ∣ x - y := by
  induction k with
  | zero => intro x y _; simp
  | succ k ih =>
    intro x y h
    have hs : ∀ n, mult (gA^[n] (gA x)) = mult (gA^[n] (gA y)) := by
      intro n; have := h (n + 1); simpa only [Function.iterate_succ_apply] using this
    obtain ⟨d, hd⟩ := ih (gA x) (gA y) hs
    have h0 := h 0
    simp only [Function.iterate_zero, id] at h0
    unfold mult at h0
    -- in each class, 2 (gA x - gA y) = m (x - y) with m ∈ {5, 3, 1}
    have hrel : ∃ m : ℤ, (m = 5 ∨ m = 3 ∨ m = 1) ∧ 2 * (gA x - gA y) = m * (x - y) := by
      split_ifs at h0 <;> first
        | omega
        | exact ⟨5, by norm_num, by
            have := gA_odd (a := x) (by omega); have := gA_odd (a := y) (by omega); linarith⟩
        | exact ⟨3, by norm_num, by
            have := gA_zero (a := x) (by omega); have := gA_zero (a := y) (by omega); linarith⟩
        | exact ⟨1, by norm_num, by
            have := gA_two (a := x) (by omega); have := gA_two (a := y) (by omega); linarith⟩
    obtain ⟨m, hm, hrel⟩ := hrel
    rw [hd] at hrel
    -- 2^(k+1) ∣ m (x - y), and m is odd
    have hdiv : (2 : ℤ) ^ (k + 1) ∣ m * (x - y) := ⟨d, by rw [← hrel]; ring⟩
    have hcop : IsCoprime ((2 : ℤ) ^ (k + 1)) m := by
      apply IsCoprime.pow_left
      rcases hm with rfl | rfl | rfl
      · exact ⟨-2, 1, by norm_num⟩
      · exact ⟨-1, 1, by norm_num⟩
      · exact ⟨0, 1, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left hdiv

/-- The `gA`-word is a complete invariant: equal words force equal points. -/
theorem eq_of_same_word (x y : ℤ) (h : ∀ n, mult (gA^[n] x) = mult (gA^[n] y)) : x = y := by
  have hd := dvd_of_same_word (x - y).natAbs x y h
  by_contra hne
  have hne' : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hle := Int.le_of_dvd (by positivity) ((dvd_abs _ _).mpr hd)
  have hlt : ((x - y).natAbs : ℤ) < 2 ^ (x - y).natAbs := by
    exact_mod_cast Nat.lt_two_pow_self
  rw [Int.abs_eq_natAbs] at hle
  omega

/-- **Aperiodicity**: for `a₀ ≥ 1`, the growth word `n ↦ fibreLetter (fibre^[n] (1, a₀))`
is not eventually periodic. -/
theorem fibre_word_aperiodic (a₀ : ℤ) (ha : 1 ≤ a₀) :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n →
      fibreLetter (fibre^[n + p] (1, a₀)) = fibreLetter (fibre^[n] (1, a₀)) := by
  rintro ⟨N, p, hp, hper⟩
  simp only [fibre_iterate_u_one, fibreLetter_u_one, Prod.mk.injEq, true_and] at hper
  -- the points a_N and a_{N+p} have the same word, hence coincide
  have hfix : gA^[p] (gA^[N] a₀) = gA^[N] a₀ := by
    apply eq_of_same_word
    intro n
    have := hper (n + N) (by omega)
    have e1 : gA^[n] (gA^[p] (gA^[N] a₀)) = gA^[n + N + p] a₀ := by
      rw [show n + N + p = n + (p + N) by omega, Function.iterate_add_apply,
        Function.iterate_add_apply]
    have e2 : gA^[n] (gA^[N] a₀) = gA^[n + N] a₀ := by rw [Function.iterate_add_apply]
    rw [e1, e2]; exact this
  -- so the orbit returns to a_N forever
  have hret : ∀ j, gA^[N + j * p] a₀ = gA^[N] a₀ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show N + (j + 1) * p = p + (N + j * p) by ring, Function.iterate_add_apply, ih, hfix]
  set A := gA^[N] a₀
  have hA : 1 ≤ A := gA_iterate_pos ha N
  have hlin := gA_iterate_linear a₀ ha (N + (16 * A.toNat + 1) * p)
  rw [hret] at hlin
  push_cast at hlin
  have : (1 : ℤ) ≤ p := by exact_mod_cast hp
  nlinarith [Int.self_le_toNat A]

end CollatzConjecture.FibreEscape
