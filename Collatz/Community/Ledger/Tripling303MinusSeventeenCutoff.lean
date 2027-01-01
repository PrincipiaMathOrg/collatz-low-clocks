import Collatz.Community.Ledger.TriplingClockTwo225Retained

/-! # (3;0,3) H=4: arithmetic core of the finite cutoff at the −17 mixed point

Formalizes the quantitative part of findings n-57d3883b20 (@williamblount). In the mixed
coordinates (x, y = x + 96α, α = 2^p 3^q) at the upper start (−17, 307, 27/8), write the
ratio R = (y − x)/|x|. The note's combinatorial normal form (macro expansion of selected forks,
least-f forward-then-inverse representation, distinct signed tail vertices ≥ 17) is NOT
formalized here; it enters through the explicit hypothesis
  (324/17)·λ^n ≤ R·∏_{a∈S}(1 + 1/(2a)),   λ = 2187/2048,
with S the (distinct, ≥ 17) input magnitudes of the inverse `I` letters, n = ⌊f/11⌋.

Proved: the squared factor bound (1+1/(2a))² ≤ a/(a−1); the telescoping product bound
∏ a/(a−1) ≤ (16+|S|)/16; λ^n ≥ 1 + n/16; the ratio floor R ≥ 162/17 for |S| ≤ 11n+10
(`ratio_floor`); for n ≥ 125, |x|(R−1) > 125252 (`high_clearing`, sharp: the underlying
integer inequality fails at n = 124); the kernel table over 1..864 (`table`: reach 1 within
108 shortcut steps, never above 125252); and the resulting f ≤ 1374, inverse length ≤ 1480
(`cutoff`). -/

namespace CollatzConjecture.Tripling303MinusSeventeenCutoff

/-- One inverse `I` letter divides the ratio `(y-x)/|x|` by `1+1/(2a)`; its square is at most `a/(a-1)`. -/
theorem factor_sq_le {a : ℝ} (ha : 1 < a) : (1 + 1 / (2 * a)) ^ 2 ≤ a / (a - 1) := by
  have h0 : 0 < a - 1 := by linarith
  have h1 : 0 < a := by linarith
  rw [le_div_iff₀ h0]
  have e : (1 + 1 / (2 * a)) ^ 2 * (a - 1) = a - (3 * a + 1) / (4 * a ^ 2) := by
    field_simp
    ring
  rw [e]
  have : 0 ≤ (3 * a + 1) / (4 * a ^ 2) := by positivity
  linarith

/-- Telescoping over distinct integers `≥ 17`: `∏ a/(a-1) ≤ (16+|S|)/16`. -/
theorem prod_ratio_le (S : Finset ℕ) (hS : ∀ a ∈ S, 17 ≤ a) :
    ∏ a ∈ S, ((a : ℝ) / ((a : ℝ) - 1)) ≤ (16 + (S.card : ℝ)) / 16 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m S hlt ih =>
    have hm : 17 ≤ m := hS m (Finset.mem_insert_self m S)
    have hS' : ∀ a ∈ S, 17 ≤ a := fun a ha => hS a (Finset.mem_insert_of_mem ha)
    have hnot : m ∉ S := fun h => lt_irrefl m (hlt m h)
    rw [Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
    -- S ⊆ [17, m), so |S| ≤ m - 17
    have hsub : S ⊆ Finset.Ico 17 m := by
      intro a ha
      simp only [Finset.mem_Ico]
      exact ⟨hS' a ha, hlt a ha⟩
    have hcard : S.card ≤ m - 17 := by
      have := Finset.card_le_card hsub
      simpa using this
    have hcardR : (S.card : ℝ) + 17 ≤ (m : ℝ) := by
      have : S.card + 17 ≤ m := by omega
      exact_mod_cast this
    have hmR : (17 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : 0 < (m : ℝ) / ((m : ℝ) - 1) := by
      apply div_pos <;> linarith
    have ih' := ih hS'
    calc (m : ℝ) / ((m : ℝ) - 1) * ∏ a ∈ S, ((a : ℝ) / ((a : ℝ) - 1))
        ≤ (m : ℝ) / ((m : ℝ) - 1) * ((16 + (S.card : ℝ)) / 16) :=
          mul_le_mul_of_nonneg_left ih' hpos.le
      _ ≤ (16 + ((S.card + 1 : ℕ) : ℝ)) / 16 := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by norm_num)]
          nlinarith

/-- Squared product of inverse-`I` factors over distinct magnitudes `≥ 17`. -/
theorem prod_factor_sq_le (S : Finset ℕ) (hS : ∀ a ∈ S, 17 ≤ a) :
    (∏ a ∈ S, (1 + 1 / (2 * (a : ℝ)))) ^ 2 ≤ (16 + (S.card : ℝ)) / 16 := by
  rw [← Finset.prod_pow]
  refine le_trans ?_ (prod_ratio_le S hS)
  gcongr with a ha
  have : (17 : ℝ) ≤ a := by exact_mod_cast hS a ha
  exact factor_sq_le (by linarith)

/-- `λ = 2187/2048` (one signed lap of the `-17` cycle: 7 odd moves in 11 steps). -/
theorem lam_pow_ge (n : ℕ) : 1 + (n : ℝ) / 16 ≤ ((2187 : ℝ) / 2048) ^ n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 139 / 2048 by norm_num) n
  have e : (1 : ℝ) + 139 / 2048 = 2187 / 2048 := by norm_num
  rw [e] at h
  have : (n : ℝ) / 16 ≤ (n : ℝ) * (139 / 2048) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  linarith

/-- The ratio floor on the denominator-clearing segment: with `f = 11n + r` forward moves
(`r ≤ 10`) and any `j ≤ 11n+10` inverse `I` divisions at distinct magnitudes `≥ 17`, a ratio
starting at `(324/17) λ^n` stays `≥ 162/17`. -/
theorem ratio_floor (n : ℕ) (S : Finset ℕ) (hS : ∀ a ∈ S, 17 ≤ a) (hj : S.card ≤ 11 * n + 10)
    {R : ℝ} (hR : (324 / 17) * ((2187 : ℝ) / 2048) ^ n ≤ R * ∏ a ∈ S, (1 + 1 / (2 * (a : ℝ)))) :
    162 / 17 ≤ R := by
  set P := ∏ a ∈ S, (1 + 1 / (2 * (a : ℝ))) with hPdef
  have hP0 : 0 < P := Finset.prod_pos (fun a _ => by positivity)
  have hP2 := prod_factor_sq_le S hS
  rw [← hPdef] at hP2
  have hjR : (S.card : ℝ) ≤ 11 * n + 10 := by exact_mod_cast hj
  have hl := lam_pow_ge n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hq : (16 + (S.card : ℝ)) / 16 ≤ (2 * (1 + (n : ℝ) / 16)) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) - 6)]
  have hsq : P ^ 2 ≤ (2 * (1 + (n : ℝ) / 16)) ^ 2 := le_trans hP2 hq
  have hP : P ≤ 2 * (1 + (n : ℝ) / 16) := by
    have h1 : 0 ≤ 2 * (1 + (n : ℝ) / 16) := by positivity
    exact (pow_le_pow_iff_left₀ hP0.le h1 (by norm_num)).mp hsq
  have hL0 : 0 < ((2187 : ℝ) / 2048) ^ n := by positivity
  have hRpos : 0 ≤ R := by
    by_contra hneg
    push Not at hneg
    have : R * P < 0 := mul_neg_of_neg_of_pos hneg hP0
    have : 0 < (324 / 17) * ((2187 : ℝ) / 2048) ^ n := by positivity
    linarith
  have key : (324 / 17) * ((2187 : ℝ) / 2048) ^ n ≤ R * (2 * ((2187 : ℝ) / 2048) ^ n) := by
    calc (324 / 17) * ((2187 : ℝ) / 2048) ^ n ≤ R * P := hR
      _ ≤ R * (2 * ((2187 : ℝ) / 2048) ^ n) := by
          apply mul_le_mul_of_nonneg_left _ hRpos; linarith
  nlinarith


/-- The cutoff inequality at `n = 125` (it fails at `n = 124`). -/
theorem cutoff_nat_base :
    324 ^ 2 * 16 * 2187 ^ (2 * 125) > 125269 ^ 2 * (26 + 11 * 125) * 2048 ^ (2 * 125) := by
  norm_num

theorem cutoff_nat (n : ℕ) (hn : 125 ≤ n) :
    324 ^ 2 * 16 * 2187 ^ (2 * n) > 125269 ^ 2 * (26 + 11 * n) * 2048 ^ (2 * n) := by
  induction n, hn using Nat.le_induction with
  | base => exact cutoff_nat_base
  | succ n hn ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, pow_add]
    generalize hA : 2187 ^ (2 * n) = A at ih ⊢
    generalize hB : 2048 ^ (2 * n) = B at ih ⊢
    have step : 2048 ^ 2 * (26 + 11 * (n + 1)) ≤ 2187 ^ 2 * (26 + 11 * n) := by nlinarith
    calc 125269 ^ 2 * (26 + 11 * (n + 1)) * (B * 2048 ^ 2)
        = 125269 ^ 2 * B * (2048 ^ 2 * (26 + 11 * (n + 1))) := by ring
      _ ≤ 125269 ^ 2 * B * (2187 ^ 2 * (26 + 11 * n)) := Nat.mul_le_mul_left _ step
      _ = 2187 ^ 2 * (125269 ^ 2 * (26 + 11 * n) * B) := by ring
      _ < 2187 ^ 2 * (324 ^ 2 * 16 * A) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 324 ^ 2 * 16 * (A * 2187 ^ 2) := by ring

/-- Large forward runs are excluded: for `n ≥ 125` every point of the clearing segment has
`y = |x|(R-1) > 125252`, above every value reached from `1..864`. -/
theorem high_clearing (n : ℕ) (hn : 125 ≤ n) (S : Finset ℕ) (hS : ∀ a ∈ S, 17 ≤ a)
    (hj : S.card ≤ 11 * n + 10) {R X : ℝ} (hX : 17 ≤ X)
    (hR : (324 / 17) * ((2187 : ℝ) / 2048) ^ n ≤ R * ∏ a ∈ S, (1 + 1 / (2 * (a : ℝ)))) :
    125252 < X * (R - 1) := by
  set P := ∏ a ∈ S, (1 + 1 / (2 * (a : ℝ))) with hPdef
  have hP0 : 0 < P := Finset.prod_pos (fun a _ => by positivity)
  have hP2 := prod_factor_sq_le S hS
  rw [← hPdef] at hP2
  have hjR : (S.card : ℝ) ≤ 11 * n + 10 := by exact_mod_cast hj
  have hR0 : 162 / 17 ≤ R := ratio_floor n S hS hj hR
  have hcut : ((125269 : ℝ) ^ 2 * (26 + 11 * n) * 2048 ^ (2 * n)) <
      324 ^ 2 * 16 * 2187 ^ (2 * n) := by exact_mod_cast cutoff_nat n hn
  have hlam : ((2187 : ℝ) / 2048) ^ n * ((2187 : ℝ) / 2048) ^ n * 2048 ^ (2 * n) =
      2187 ^ (2 * n) := by
    rw [← mul_pow, pow_mul, ← mul_pow, pow_mul]; norm_num
  have hB0 : (0 : ℝ) < 2048 ^ (2 * n) := by positivity
  set L := ((2187 : ℝ) / 2048) ^ n with hL
  have hLsq : (125269 : ℝ) ^ 2 * (26 + 11 * n) < 324 ^ 2 * 16 * (L * L) := by
    have : (125269 : ℝ) ^ 2 * (26 + 11 * n) * 2048 ^ (2 * n) <
        324 ^ 2 * 16 * (L * L) * 2048 ^ (2 * n) := by
      rw [mul_assoc (324 ^ 2 * 16 : ℝ), hlam]; linarith
    exact lt_of_mul_lt_mul_right this hB0.le
  have hL0 : 0 < L := by positivity
  -- square hR: (324/17)^2 L^2 ≤ R^2 P^2 ≤ R^2 (26+11n)/16
  have hsq : ((324 / 17) * L) ^ 2 ≤ (R * P) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hR 2
  have hPP : P ^ 2 ≤ (26 + 11 * (n : ℝ)) / 16 := by linarith
  have hRR : ((324 / 17) * L) ^ 2 ≤ R ^ 2 * ((26 + 11 * (n : ℝ)) / 16) := by
    calc ((324 / 17) * L) ^ 2 ≤ (R * P) ^ 2 := hsq
      _ = R ^ 2 * P ^ 2 := by ring
      _ ≤ R ^ 2 * ((26 + 11 * (n : ℝ)) / 16) :=
          mul_le_mul_of_nonneg_left hPP (sq_nonneg R)
  have hbig : (125269 / 17 : ℝ) < R := by
    have hpos : (0 : ℝ) < 26 + 11 * n := by positivity
    have : ((125269 / 17 : ℝ)) ^ 2 < R ^ 2 := by
      have h1 : ((125269 / 17 : ℝ)) ^ 2 * ((26 + 11 * (n : ℝ)) / 16) <
          R ^ 2 * ((26 + 11 * (n : ℝ)) / 16) := by nlinarith
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    nlinarith
  nlinarith

/-- With at most `124` full laps (`n ≤ 124`), the forward count is `f = 11n + r ≤ 1374`; the
inverse tail is at most `k₀ + 108 ≤ (f - 2) + 108 ≤ 1480`. -/
theorem length_bounds (n r j : ℕ) (hn : n ≤ 124) (hr : r ≤ 10) (hj : j ≤ (11 * n + r) - 2) :
    11 * n + r ≤ 1374 ∧ j + 108 ≤ 1480 := by omega


/-- `cutRun f x cap`: `x` reaches `1` within `f` shortcut steps while every visited value is `≤ cap`. -/
def cutRun : ℕ → ℕ → ℕ → Bool
  | 0, x, cap => x == 1 && decide (x ≤ cap)
  | f + 1, x, cap => decide (x ≤ cap) && (x == 1 || cutRun f (shortcutStep x) cap)

theorem cutRun_sound : ∀ (f x cap : ℕ), cutRun f x cap = true →
    ∃ t ≤ f, shortcutStep^[t] x = 1 ∧ ∀ i ≤ t, shortcutStep^[i] x ≤ cap
  | 0, x, cap, h => by
    simp only [cutRun, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨0, le_rfl, h.1, fun i hi => by
      rw [Nat.le_zero.mp hi]; exact h.2⟩
  | f + 1, x, cap, h => by
    simp only [cutRun, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hx, h1 | hr⟩ := h
    · exact ⟨0, Nat.zero_le _, h1, fun i hi => by rw [Nat.le_zero.mp hi]; exact hx⟩
    · obtain ⟨t, ht, ht1, hcap⟩ := cutRun_sound f (shortcutStep x) cap hr
      refine ⟨t + 1, by omega, by rw [Function.iterate_succ_apply]; exact ht1, ?_⟩
      intro i hi
      cases i with
      | zero => exact hx
      | succ i => rw [Function.iterate_succ_apply]; exact hcap i (by omega)

set_option maxRecDepth 100000 in
theorem table_check : ((List.range 864).map (· + 1)).all (fun m => cutRun 108 m 125252) = true := by
  decide +kernel

/-- Every `1 ≤ m ≤ 864` reaches `1` within `108` shortcut steps, never exceeding `125252`. -/
theorem table (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 864) :
    ∃ t ≤ 108, shortcutStep^[t] m = 1 ∧ ∀ i ≤ t, shortcutStep^[i] m ≤ 125252 := by
  apply cutRun_sound
  have := List.all_eq_true.mp table_check m (by
    simp only [List.mem_map, List.mem_range]; exact ⟨m - 1, by omega, by omega⟩)
  exact this

/-- The cutoff: a clearing value `y = |x|(R−1) ≤ 125252` (as forced for any candidate `y ≤ 864`
by `table`) is possible only with `n ≤ 124`; then `f = 11n + r ≤ 1374` and an inverse tail of
length `≤ (f−2) + 108` is at most `1480`. -/
theorem cutoff (n r j : ℕ) (hr : r ≤ 10) (hj : j ≤ (11 * n + r) - 2) (S : Finset ℕ)
    (hS : ∀ a ∈ S, 17 ≤ a) (hcard : S.card ≤ 11 * n + 10) {R X : ℝ} (hX : 17 ≤ X)
    (hR : (324 / 17) * ((2187 : ℝ) / 2048) ^ n ≤ R * ∏ a ∈ S, (1 + 1 / (2 * (a : ℝ))))
    (hlow : X * (R - 1) ≤ 125252) :
    n ≤ 124 ∧ 11 * n + r ≤ 1374 ∧ j + 108 ≤ 1480 := by
  have hn : n ≤ 124 := by
    by_contra h
    have := high_clearing n (by omega) S hS hcard hX hR
    linarith
  exact ⟨hn, length_bounds n r j hn hr hj⟩

#print axioms ratio_floor
#print axioms high_clearing
#print axioms table
#print axioms cutoff
end CollatzConjecture.Tripling303MinusSeventeenCutoff
