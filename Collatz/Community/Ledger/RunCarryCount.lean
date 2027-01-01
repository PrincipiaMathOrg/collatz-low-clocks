import Mathlib
import Collatz.Community.Ledger.SegmentRunChain
import Collatz.Community.Ledger.CycleRunChain

/-!
# Counting large run starts: the carry bound

`T = shortcutStep`, `δ = log₂ 3`, `V : ℕ` a threshold. A *run start* is a value `T z` with `z` even
and `T z` odd; it is *small* if `T z + 1 < 2^V` and *large* otherwise. Along a segment `[0, N)`
from an odd run start `y` to a run start `T^N y`, let `sm` and `lg` count the small and large
run starts reached at dates `1, …, N`.

**Carry bound** (`carry_bound`). If `log₂(y+1) ≤ δ^c V`, then
`odds N y ≤ V (δ^c + Σ_{d<lg} δ^(c+1+d) + sm)`.

The proof peels one maximal odd run at a time, as in `SegmentRunChain.segment_chain`. A run of
`k` odd steps from `a` has `k ≤ log₂(a+1)`, and the next run start `a'` has
`log₂(a'+1) ≤ δ log₂(a+1)` (Hercher's step). After a small run start the exponent `c` restarts
at `0`; after a large one it grows by one. So the worst case puts all large run starts in one
geometric block, `V (δ + δ² + ⋯ + δ^lg)`, and every other run costs at most `V`.

**Cycle form** (`cycle_carry`). For a positive cycle started at its minimum `x` with
`x + 1 < 2^V`: `K ≤ V (1 + Σ_{d<lg} δ^(d+1) + sm)`, with `K = odds p x`.

This corrects the counting step in Hercher, *There are no Collatz m-cycles with m ≤ 91*
(arXiv:2201.00406v3, proof of Theorem 15), where later minima of a window are bounded below
using an upper bound (`n_{i+ℓ} < n_i^{δ^ℓ}`). The carry bound is the correct replacement.
-/

namespace CollatzConjecture.RunCarryCount

open Function Finset Real SegmentRunChain

/-- An even value whose image is a small odd run start. -/
def smallStart (V z : ℕ) : ℕ :=
  if z % 2 = 0 ∧ shortcutStep z % 2 = 1 ∧ shortcutStep z + 1 < 2 ^ V then 1 else 0

/-- An even value whose image is a large odd run start. -/
def largeStart (V z : ℕ) : ℕ :=
  if z % 2 = 0 ∧ shortcutStep z % 2 = 1 ∧ 2 ^ V ≤ shortcutStep z + 1 then 1 else 0

/-- Small run starts reached at dates `1, …, N`. -/
def sm (V N y : ℕ) : ℕ := ∑ i ∈ range N, smallStart V (shortcutStep^[i] y)

/-- Large run starts reached at dates `1, …, N`. -/
def lg (V N y : ℕ) : ℕ := ∑ i ∈ range N, largeStart V (shortcutStep^[i] y)

/-- `carry δ c t = Σ_{d<t} δ^(c+1+d)`. -/
noncomputable def carry (δ : ℝ) (c t : ℕ) : ℝ := ∑ d ∈ range t, δ ^ (c + 1 + d)

theorem carry_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (c t : ℕ) : 0 ≤ carry δ c t :=
  sum_nonneg fun _ _ => pow_nonneg hδ _

theorem carry_mono {δ : ℝ} (hδ : 1 ≤ δ) {c c' : ℕ} (h : c ≤ c') (t : ℕ) :
    carry δ c t ≤ carry δ c' t :=
  sum_le_sum fun d _ => pow_le_pow_right₀ hδ (by omega)

theorem carry_succ (δ : ℝ) (c t : ℕ) : carry δ c (t + 1) = δ ^ (c + 1) + carry δ (c + 1) t := by
  unfold carry
  rw [sum_range_succ', Nat.add_zero, add_comm]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [show c + 1 + (d + 1) = c + 1 + 1 + d by omega]

theorem fin_one {k a X V : ℝ} (hk : k ≤ a * V) (h1 : 0 ≤ V * X) : k + 0 ≤ V * (a + X) := by
  have e : V * (a + X) = a * V + V * X := by ring
  linarith

theorem fin_small {k o a cc c0 s V : ℝ} (hk : k ≤ a * V) (ho : o ≤ V * (1 + c0 + s))
    (hc : V * c0 ≤ V * cc) : k + o ≤ V * (a + cc + (1 + s)) := by
  have e1 : V * (a + cc + (1 + s)) = a * V + V * cc + V * (1 + s) := by ring
  have e2 : V * (1 + c0 + s) = V * c0 + V * (1 + s) := by ring
  linarith

theorem fin_large {k o a b cc s V : ℝ} (hk : k ≤ a * V) (ho : o ≤ V * (b + cc + s)) :
    k + o ≤ V * (a + (b + cc) + (0 + s)) := by
  have e : V * (a + (b + cc) + (0 + s)) = a * V + V * (b + cc + s) := by ring
  linarith

/-- In a single run block `[0, l)` (odd up to `k`, even from `k` to `l`), a count that only sees
even-to-odd transitions picks up exactly the transition at `l - 1`. -/
theorem block_sum (g : ℕ → ℕ)
    (hg : ∀ z, ¬ (z % 2 = 0 ∧ shortcutStep z % 2 = 1) → g z = 0)
    (y k l : ℕ) (hkl : k < l)
    (hodd : ∀ i < k, shortcutStep^[i] y % 2 = 1)
    (hev : ∀ i, k ≤ i → i < l → shortcutStep^[i] y % 2 = 0) :
    ∑ i ∈ range l, g (shortcutStep^[i] y) = g (shortcutStep^[l - 1] y) := by
  rw [show l = (l - 1) + 1 by omega, sum_range_succ, Nat.add_sub_cancel]
  have h0 : ∑ i ∈ range (l - 1), g (shortcutStep^[i] y) = 0 := by
    refine sum_eq_zero fun i hi => hg _ ?_
    have hi' := mem_range.mp hi
    rintro ⟨h1, h2⟩
    have h2' : shortcutStep^[i + 1] y % 2 = 1 := by rw [iterate_succ_apply']; exact h2
    rcases Nat.lt_or_ge i k with hik | hik
    · have := hodd i hik; omega
    · have := hev (i + 1) (by omega) (by omega); omega
  rw [h0, zero_add]

theorem smallStart_at {V z : ℕ} (hz : z % 2 = 0) (hTz : shortcutStep z % 2 = 1) :
    smallStart V z = if shortcutStep z + 1 < 2 ^ V then 1 else 0 := by
  unfold smallStart
  by_cases h : shortcutStep z + 1 < 2 ^ V
  · rw [if_pos ⟨hz, hTz, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2.2), if_neg h]

theorem largeStart_at {V z : ℕ} (hz : z % 2 = 0) (hTz : shortcutStep z % 2 = 1) :
    largeStart V z = if shortcutStep z + 1 < 2 ^ V then 0 else 1 := by
  unfold largeStart
  by_cases h : shortcutStep z + 1 < 2 ^ V
  · rw [if_neg (fun h' => by have := h'.2.2; omega), if_pos h]
  · rw [if_pos ⟨hz, hTz, by omega⟩, if_neg h]

/-- **Carry bound.** -/
theorem carry_bound (V : ℕ) : ∀ (N y c : ℕ), y % 2 = 1 → 0 < N →
    shortcutStep^[N] y % 2 = 1 → shortcutStep^[N - 1] y % 2 = 0 →
    Real.logb 2 ((y : ℝ) + 1) ≤ Real.logb 2 3 ^ c * V →
    (odds N y : ℝ) ≤ V * (Real.logb 2 3 ^ c + carry (Real.logb 2 3) c (lg V N y) + sm V N y) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro y c hy hN hend hpen hc
  set δ := Real.logb 2 3 with hδdef
  have hδ : 1 < δ := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
  have ex1 : ∃ k, shortcutStep^[k] y % 2 = 0 := ⟨N - 1, hpen⟩
  set k := Nat.find ex1 with hkdef
  have hkev : shortcutStep^[k] y % 2 = 0 := Nat.find_spec ex1
  have hkodd : ∀ i < k, shortcutStep^[i] y % 2 = 1 := fun i hi => by
    have := Nat.find_min ex1 hi; omega
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hkev; simp at hkev; omega
    · exact h0
  have hkN : k ≤ N - 1 := Nat.find_min' ex1 hpen
  have ex2 : ∃ l, k < l ∧ shortcutStep^[l] y % 2 = 1 := ⟨N, by omega, hend⟩
  set l := Nat.find ex2 with hldef
  have hl := Nat.find_spec ex2
  have hlN : l ≤ N := Nat.find_min' ex2 ⟨by omega, hend⟩
  have hev : ∀ i, k ≤ i → i < l → shortcutStep^[i] y % 2 = 0 := by
    intro i h1 h2
    rcases Nat.lt_or_ge k i with h | h
    · have := Nat.find_min ex2 h2; push_neg at this; have := this h; omega
    · have : i = k := by omega
      rw [this]; exact hkev
  obtain ⟨hodds, -⟩ := first_run y k l hk1 hl.1 hkodd hev
  obtain ⟨h, hh, he⟩ := RunDecomp.run_decomp k y hkodd hkev
  have kle : (k : ℝ) ≤ Real.logb 2 ((y : ℝ) + 1) := by
    have s := OddRunExact.start_ge k h (by omega)
    rw [← he] at s
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast s
  set y' := shortcutStep^[l] y with hy'def
  have mono : y' ≤ shortcutStep^[k + 1] (2 ^ k * h - 1) := by
    rw [← he]
    have hm := OrbitRunChain.halvings_mono y (k + 1) (l - (k + 1))
      (fun s h1 h2 => hev s (by omega) (by omega))
    rw [show k + 1 + (l - (k + 1)) = l by omega] at hm
    exact hm
  have b := RunStepOrbit.orbit_step_le k h y' hh mono
  rw [← he] at b
  have e := RunChainBound.succ_le b (RunChainBound.rpow_ge_two (by omega))
  have step : Real.logb 2 ((y' : ℝ) + 1) ≤ δ * Real.logb 2 ((y : ℝ) + 1) :=
    calc Real.logb 2 ((y' : ℝ) + 1) ≤ Real.logb 2 (((y : ℝ) + 1) ^ δ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) e
      _ = δ * Real.logb 2 ((y : ℝ) + 1) := Real.logb_rpow_eq_mul_logb_of_pos (by positivity)
  -- the transition into `y'` at date `l`
  have hpre : shortcutStep^[l - 1] y % 2 = 0 := hev (l - 1) (by omega) (by omega)
  have hTpre : shortcutStep (shortcutStep^[l - 1] y) = y' := by
    rw [← iterate_succ_apply' shortcutStep (l - 1) y, show (l - 1).succ = l by omega]
  have hy'odd : y' % 2 = 1 := hl.2
  have smb : sm V l y = if y' + 1 < 2 ^ V then 1 else 0 := by
    unfold sm
    rw [block_sum (smallStart V) (fun z hz => by unfold smallStart; rw [if_neg]; tauto)
      y k l hl.1 hkodd hev, smallStart_at hpre (by rw [hTpre]; exact hy'odd), hTpre]
  have lgb : lg V l y = if y' + 1 < 2 ^ V then 0 else 1 := by
    unfold lg
    rw [block_sum (largeStart V) (fun z hz => by unfold largeStart; rw [if_neg]; tauto)
      y k l hl.1 hkodd hev, largeStart_at hpre (by rw [hTpre]; exact hy'odd), hTpre]
  -- split the segment at `l`
  have so : odds N y = k + odds (N - l) y' := by
    unfold odds; rw [show N = l + (N - l) by omega, sum_shift (fun z => z % 2)]
    unfold odds at hodds; rw [hodds]; simp only [y', Nat.add_sub_cancel_left]
  have ssm : sm V N y = sm V l y + sm V (N - l) y' := by
    unfold sm; rw [show N = l + (N - l) by omega, sum_shift (smallStart V)]
    simp only [y', Nat.add_sub_cancel_left]
  have slg : lg V N y = lg V l y + lg V (N - l) y' := by
    unfold lg; rw [show N = l + (N - l) by omega, sum_shift (largeStart V)]
    simp only [y', Nat.add_sub_cancel_left]
  have hcar0 : ∀ c t, 0 ≤ carry δ c t := fun c t => carry_nonneg (by linarith) c t
  have kc : (k : ℝ) ≤ δ ^ c * V := kle.trans hc
  rw [so, ssm, slg]
  rcases Nat.eq_or_lt_of_le hlN with hlN' | hlN'
  · -- the segment is one run
    rw [hlN', Nat.sub_self]
    have z1 : odds 0 y' = 0 := by simp [odds]
    have z2 : sm V 0 y' = 0 := by simp [sm]
    have z3 : lg V 0 y' = 0 := by simp [lg]
    rw [z1, z2, z3, Nat.add_zero, Nat.add_zero, Nat.add_zero]
    have h1 : 0 ≤ (V : ℝ) * (carry δ c (lg V N y) + (sm V N y : ℝ)) :=
      mul_nonneg hV0 (add_nonneg (hcar0 _ _) (Nat.cast_nonneg _))
    have := fin_one kc h1
    rw [add_zero, ← add_assoc] at this
    exact this
  · have hrest_end : shortcutStep^[N - l] y' % 2 = 1 := by
      show shortcutStep^[N - l] (shortcutStep^[l] y) % 2 = 1
      rw [← iterate_add_apply, show N - l + l = N by omega]; exact hend
    have hrest_pen : shortcutStep^[N - l - 1] y' % 2 = 0 := by
      show shortcutStep^[N - l - 1] (shortcutStep^[l] y) % 2 = 0
      rw [← iterate_add_apply, show N - l - 1 + l = N - 1 by omega]; exact hpen
    by_cases hs : y' + 1 < 2 ^ V
    · -- small run start: the carry restarts
      rw [smb, lgb, if_pos hs, if_pos hs]
      have hlog : Real.logb 2 ((y' : ℝ) + 1) ≤ δ ^ 0 * V := by
        rw [pow_zero, one_mul]
        refine (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mpr ?_ |>.le
        rw [Real.rpow_natCast]; exact_mod_cast hs
      have ihr := ih (N - l) (by omega) y' 0 hy'odd (by omega) hrest_end hrest_pen hlog
      have hmono := carry_mono hδ.le (Nat.zero_le c) (lg V (N - l) y')
      have hm2 : (V : ℝ) * carry δ 0 (lg V (N - l) y') ≤ V * carry δ c (lg V (N - l) y') :=
        mul_le_mul_of_nonneg_left hmono hV0
      rw [pow_zero] at ihr
      rw [zero_add]
      push_cast
      exact fin_small kc ihr hm2
    · -- large run start: the carry grows
      rw [smb, lgb, if_neg hs, if_neg hs]
      have hlog : Real.logb 2 ((y' : ℝ) + 1) ≤ δ ^ (c + 1) * V := by
        calc Real.logb 2 ((y' : ℝ) + 1) ≤ δ * Real.logb 2 ((y : ℝ) + 1) := step
          _ ≤ δ * (δ ^ c * V) := mul_le_mul_of_nonneg_left hc (by linarith)
          _ = δ ^ (c + 1) * V := by ring
      have ihr := ih (N - l) (by omega) y' (c + 1) hy'odd (by omega) hrest_end hrest_pen hlog
      rw [add_comm 1 (lg V (N - l) y'), carry_succ]
      push_cast
      exact fin_large kc ihr

/-- **Cycle form.** For a positive cycle started at its minimum `x` with `x + 1 < 2^V`,
`K ≤ V (1 + Σ_{d<lg} δ^(d+1) + sm)`. -/
theorem cycle_carry {x p V : ℕ} (hx : 0 < x) (hp : 0 < p) (hcyc : shortcutStep^[p] x = x)
    (hmin : ∀ i, x ≤ shortcutStep^[i] x) (hsmall : x + 1 < 2 ^ V) :
    (odds p x : ℝ) ≤ V * (1 + carry (Real.logb 2 3) 0 (lg V p x) + sm V p x) := by
  have ho := CycleRunChain.min_odd hx hmin
  have hlog : Real.logb 2 ((x : ℝ) + 1) ≤ Real.logb 2 3 ^ 0 * V := by
    rw [pow_zero, one_mul]
    refine (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mpr ?_ |>.le
    rw [Real.rpow_natCast]; exact_mod_cast hsmall
  have h := carry_bound V p x 0 ho hp (by rw [hcyc]; exact ho)
    (CycleRunChain.pred_even hp hcyc hmin) hlog
  rwa [pow_zero] at h

end CollatzConjecture.RunCarryCount
