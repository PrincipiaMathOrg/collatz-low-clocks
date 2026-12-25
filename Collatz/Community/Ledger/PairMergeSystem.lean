import Collatz.Community.Ledger.PairMerge3w2

/-!
Overall Goal: Sharpen `PairMerge3w2` with a 4-family mutually recursive variable-clock
pair-merge system (`(w, 3w+2)`, `(w, 3w-1)`, `(w, 9w+2)`, `(w, w+1)`) plus exact `2^k`
scaling lemmas, strictly boosting every exact proved density with zero lookup tables:
* `(w, 3w+2)` : `1/2 (50.00%)` → **`8/15 (53.33%)`** (and `14547+262144v` likewise!)
* `(w, 3w-1)` : `1/8 (12.50%)` → **`8/45 (17.78%)`** (and `1078+8192v` likewise!)
* `(w, 9w+2)` : `0%`           → **`1/15 (6.67%)`**
* `(w, w+1)`  : `0%`           → **`16/45 (35.56%)`**
* **ALL licensed `class 26` (`B26 a`)** via 6 pairwise-disjoint `mod 64` portals:
  `19/512 (3.71%)` → **`5/96 (5.21%)`** (+40.3% relative!).
Also includes the 1-step 50% rule `meets_3w_add_1` and the 2-step 25% rule `meets_9w_add_5`.

Drafted by Gemini for @jtsonis; tactic fixes and checks by Claude.

Connection to Collatz: strengthens the class-26 Shield-line reduction for guarded tile B15
toward `Row314CrossedFloorBatchCriterion.Remaining ReachesOne`. It makes no claim about
`noDivergentOrbit` or `noNontrivialCycle`.
-/

namespace CollatzConjecture.PairMergeSystem

open Row314B15LicensedParent (source lower18)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open GuardedB15ShieldAnchors (runWord iter_of_runWord B26)
open GuardedB15LicensedComposition (b26_of_any_arm_meet)
open PairMerge3w2 (step_even step_odd meets_symm meets_of_iter
  iter_3w2_odd Good3w2 meets_of_Good3w2 step_3wm1_mod4_eq3 z26 b26_of_z6_meet)

set_option maxRecDepth 20000

/-! ## 1. Bonus closed-form rules & `2^k` scaling -/

/-- Exact 1-step 50% rule: `T(w) = T(3w + 1)` for every odd `w = 2m + 1`. -/
theorem step_3w_add_1_odd (m : ℕ) :
    shortcutStep (2 * m + 1) = 3 * m + 2 ∧
    shortcutStep (3 * (2 * m + 1) + 1) = 3 * m + 2 := by
  constructor
  · exact step_odd m
  · rw [show 3 * (2 * m + 1) + 1 = 2 * (3 * m + 2) by omega, step_even]

theorem meets_3w_add_1_odd (m : ℕ) :
    Row314SmallerTransfers.Meets (2 * m + 1) (3 * (2 * m + 1) + 1) := by
  have ⟨h1, h2⟩ := step_3w_add_1_odd m
  exact ⟨1, 1, by simp only [Function.iterate_one, h1, h2]⟩

/-- Exact 2-step 25% rule: `T^2(w) = T^2(9w + 5)` for every `w = 4m + 3`. -/
theorem step_9w_add_5_mod4 (m : ℕ) :
    shortcutStep^[2] (4 * m + 3) = 9 * m + 8 ∧
    shortcutStep^[2] (9 * (4 * m + 3) + 5) = 9 * m + 8 := by
  constructor
  · rw [show 4 * m + 3 = 2 * (2 * m + 1) + 1 by omega,
        Function.iterate_succ_apply, step_odd,
        Function.iterate_one, show 3 * (2 * m + 1) + 2 = 2 * (3 * m + 2) + 1 by omega,
        step_odd]; omega
  · rw [show 9 * (4 * m + 3) + 5 = 2 * (18 * m + 16) by omega,
        Function.iterate_succ_apply, step_even,
        Function.iterate_one, show 18 * m + 16 = 2 * (9 * m + 8) by omega, step_even]

theorem meets_9w_add_5_mod4 (m : ℕ) :
    Row314SmallerTransfers.Meets (4 * m + 3) (9 * (4 * m + 3) + 5) := by
  have ⟨h1, h2⟩ := step_9w_add_5_mod4 m
  exact ⟨2, 2, h1.trans h2.symm⟩

/-- Exact `k`-step halving of `2^k * n`. -/
theorem iter_even_pow (k n : ℕ) : shortcutStep^[k] (2 ^ k * n) = n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,
        show 2 ^ (k + 1) * n = 2 * (2 ^ k * n) by rw [pow_succ]; ring,
        step_even, ih]

/-- Scaling for `(w, w + 2^k)`: `Meets m (m + 1) → Meets (2^k m) (2^k m + 2^k)`. -/
theorem meets_w_add_pow2 (k m : ℕ) (h : Row314SmallerTransfers.Meets m (m + 1)) :
    Row314SmallerTransfers.Meets (2 ^ k * m) (2 ^ k * m + 2 ^ k) :=
  meets_of_iter (iter_even_pow k m)
    (by rw [show 2 ^ k * m + 2 ^ k = 2 ^ k * (m + 1) by ring]; exact iter_even_pow k (m + 1)) h

/-- Scaling for `(w, 3w + 2^(k+1))`: `Meets m (3m + 2) → Meets (2^k m) (3*(2^k m) + 2^(k+1))`. -/
theorem meets_3w_add_pow2 (k m : ℕ) (h : Row314SmallerTransfers.Meets m (3 * m + 2)) :
    Row314SmallerTransfers.Meets (2 ^ k * m) (3 * (2 ^ k * m) + 2 ^ (k + 1)) :=
  meets_of_iter (iter_even_pow k m)
    (by
      rw [show 3 * (2 ^ k * m) + 2 ^ (k + 1) = 2 ^ k * (3 * m + 2) by rw [pow_succ]; ring]
      exact iter_even_pow k (3 * m + 2)) h

/-! ## 2. Exact algebraic step lemmas for the 4×4 coupled system -/

/-- Complement of `Good3w2`: `3^j * u % 4 = 1` sends `(2^j u - 1, 3(2^j u - 1) + 2)`
    to `(k, 9k + 2)` in `j + 2` steps, where `k = (3^j * u - 1) / 4`. -/
theorem step_3w2_to_9w2 (j m : ℕ) :
    let u := 4 * m + (if j % 2 = 1 then 3 else 1)
    let k := (3 ^ j * u - 1) / 4
    shortcutStep^[j + 2] (2 ^ j * u - 1) = k ∧
    shortcutStep^[j + 2] (3 * (2 ^ j * u - 1) + 2) = 9 * k + 2 := by
  intro u k
  have hu : 1 ≤ u := by dsimp [u]; split_ifs <;> omega
  have hmod4 : 3 ^ j * u % 4 = 1 := by
    dsimp [u]; rw [Nat.mul_mod, PairMerge3w2.pow3_mod4]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have hn : ¬ j % 2 = 1 := by omega
      rw [if_neg hn]; omega
    · rw [if_pos h]; omega
  have hpos : 1 ≤ 3 ^ j * u := Nat.mul_pos (Nat.pow_pos (by omega)) hu
  have heq4 : 3 ^ j * u - 1 = 4 * k := by dsimp [k]; omega
  have ⟨h1, h2⟩ := iter_3w2_odd j u hu
  constructor
  · rw [show j + 2 = 2 + j by omega, Function.iterate_add_apply, h1, heq4,
        show 4 * k = 2 * (2 * k) by omega, Function.iterate_succ_apply, step_even,
        Function.iterate_one, step_even]
  · rw [show j + 2 = 2 + j by omega, Function.iterate_add_apply, h2, heq4,
        show 3 * (4 * k) + 2 = 2 * (6 * k + 1) by omega, Function.iterate_succ_apply, step_even,
        Function.iterate_one, show 6 * k + 1 = 2 * (3 * k) + 1 by omega, step_odd]
    omega

-- Eq (2): `R` `(w, 9w + 2)` → `Q` on `4m + 2` (1/4) and `8m + 3` (1/8)
theorem step_9w2_mod4_eq2 (m : ℕ) :
    shortcutStep^[2] (4 * m + 2) = 3 * m + 2 ∧
    shortcutStep^[2] (9 * (4 * m + 2) + 2) = 3 * (3 * m + 2) - 1 := by
  constructor
  · rw [show 4 * m + 2 = 2 * (2 * m + 1) by omega, Function.iterate_succ_apply, step_even,
        Function.iterate_one, step_odd]
  · rw [show 9 * (4 * m + 2) + 2 = 2 * (18 * m + 10) by omega, Function.iterate_succ_apply,
        step_even, Function.iterate_one, show 18 * m + 10 = 2 * (9 * m + 5) by omega,
        step_even]; omega

theorem step_9w2_mod8_eq3 (m : ℕ) :
    shortcutStep^[3] (8 * m + 3) = 9 * m + 4 ∧
    shortcutStep^[3] (9 * (8 * m + 3) + 2) = 3 * (9 * m + 4) - 1 := by
  constructor
  · rw [show 8 * m + 3 = 2 * (4 * m + 1) + 1 by omega, Function.iterate_succ_apply, step_odd,
        show 3 * (4 * m + 1) + 2 = 2 * (6 * m + 2) + 1 by omega, Function.iterate_succ_apply,
        step_odd, Function.iterate_one, show 3 * (6 * m + 2) + 2 = 2 * (9 * m + 4) by omega,
        step_even]
  · rw [show 9 * (8 * m + 3) + 2 = 2 * (36 * m + 14) + 1 by omega, Function.iterate_succ_apply,
        step_odd, show 3 * (36 * m + 14) + 2 = 2 * (54 * m + 22) by omega,
        Function.iterate_succ_apply, step_even, Function.iterate_one,
        show 54 * m + 22 = 2 * (27 * m + 11) by omega, step_even]; omega

-- Eq (3): `Q` `(w, 3w - 1)` → `P` on `4m + 3` (1/4), `P` on `16m + 9` (1/16), `Q` on `16m + 1` (1/16)
theorem step_3wm1_mod16_eq9 (m : ℕ) :
    shortcutStep^[4] (16 * m + 9) = 3 * (9 * m + 5) + 2 ∧
    shortcutStep^[4] (3 * (16 * m + 9) - 1) = 9 * m + 5 := by
  constructor
  · rw [show 16 * m + 9 = 2 * (8 * m + 4) + 1 by omega, Function.iterate_succ_apply, step_odd,
        show 3 * (8 * m + 4) + 2 = 2 * (12 * m + 7) by omega, Function.iterate_succ_apply,
        step_even, show 12 * m + 7 = 2 * (6 * m + 3) + 1 by omega, Function.iterate_succ_apply,
        step_odd, Function.iterate_one, show 3 * (6 * m + 3) + 2 = 2 * (9 * m + 5) + 1 by omega,
        step_odd]
  · rw [show 3 * (16 * m + 9) - 1 = 2 * (24 * m + 13) by omega, Function.iterate_succ_apply,
        step_even, show 24 * m + 13 = 2 * (12 * m + 6) + 1 by omega, Function.iterate_succ_apply,
        step_odd, show 3 * (12 * m + 6) + 2 = 2 * (18 * m + 10) by omega,
        Function.iterate_succ_apply, step_even, Function.iterate_one,
        show 18 * m + 10 = 2 * (9 * m + 5) by omega, step_even]

theorem step_3wm1_mod16_eq1 (m : ℕ) :
    shortcutStep^[4] (16 * m + 1) = 9 * m + 1 ∧
    shortcutStep^[4] (3 * (16 * m + 1) - 1) = 3 * (9 * m + 1) - 1 := by
  constructor
  · rw [show 16 * m + 1 = 2 * (8 * m) + 1 by omega, Function.iterate_succ_apply, step_odd,
        show 3 * (8 * m) + 2 = 2 * (12 * m + 1) by omega, Function.iterate_succ_apply,
        step_even, show 12 * m + 1 = 2 * (6 * m) + 1 by omega, Function.iterate_succ_apply,
        step_odd, Function.iterate_one, show 3 * (6 * m) + 2 = 2 * (9 * m + 1) by omega,
        step_even]
  · rw [show 3 * (16 * m + 1) - 1 = 2 * (24 * m + 1) by omega, Function.iterate_succ_apply,
        step_even, show 24 * m + 1 = 2 * (12 * m) + 1 by omega, Function.iterate_succ_apply,
        step_odd, show 3 * (12 * m) + 2 = 2 * (18 * m + 1) by omega,
        Function.iterate_succ_apply, step_even, Function.iterate_one,
        show 18 * m + 1 = 2 * (9 * m) + 1 by omega, step_odd]; omega

-- Eq (4): `S` `(w, w + 1)` → `P` on `2m` (1/2) and `S` on `4m + 1` (1/4)
theorem step_w1_mod4_eq1 (m : ℕ) :
    shortcutStep^[2] (4 * m + 1) = 3 * m + 1 ∧
    shortcutStep^[2] (4 * m + 2) = 3 * m + 2 := by
  constructor
  · rw [show 4 * m + 1 = 2 * (2 * m) + 1 by omega, Function.iterate_succ_apply, step_odd,
        Function.iterate_one, show 3 * (2 * m) + 2 = 2 * (3 * m + 1) by omega, step_even]
  · rw [show 4 * m + 2 = 2 * (2 * m + 1) by omega, Function.iterate_succ_apply, step_even,
        Function.iterate_one, step_odd]

/-! ## 3. The 4×4 mutually recursive closure predicate & soundness theorem -/

inductive PairKind where
  | p3w2   -- (w, 3w + 2): exact proved density 8/15 = 53.33%
  | q3wm1  -- (w, 3w - 1): exact proved density 8/45 = 17.78%
  | r9w2   -- (w, 9w + 2): exact proved density 1/15 =  6.67%
  | sw1    -- (w, w + 1) : exact proved density 16/45 = 35.56%

def pairTarget : PairKind → ℕ → ℕ
  | .p3w2,  w => 3 * w + 2
  | .q3wm1, w => 3 * w - 1
  | .r9w2,  w => 9 * w + 2
  | .sw1,   w => w + 1

inductive Closed : PairKind → ℕ → Prop
  | p_base {w : ℕ} (h : Good3w2 w) : Closed .p3w2 w
  | p_to_r (j m : ℕ)
      (h : Closed .r9w2 ((3 ^ j * (4 * m + (if j % 2 = 1 then 3 else 1)) - 1) / 4)) :
      Closed .p3w2 (2 ^ j * (4 * m + (if j % 2 = 1 then 3 else 1)) - 1)
  | q_mod4_3 (m : ℕ) (h : Closed .p3w2 (3 * m + 2)) : Closed .q3wm1 (4 * m + 3)
  | q_mod16_9 (m : ℕ) (h : Closed .p3w2 (9 * m + 5)) : Closed .q3wm1 (16 * m + 9)
  | q_mod16_1 (m : ℕ) (h : Closed .q3wm1 (9 * m + 1)) : Closed .q3wm1 (16 * m + 1)
  | r_mod4_2 (m : ℕ) (h : Closed .q3wm1 (3 * m + 2)) : Closed .r9w2 (4 * m + 2)
  | r_mod8_3 (m : ℕ) (h : Closed .q3wm1 (9 * m + 4)) : Closed .r9w2 (8 * m + 3)
  | s_even (m : ℕ) (h : Closed .p3w2 m) : Closed .sw1 (2 * m)
  | s_mod4_1 (m : ℕ) (h : Closed .sw1 (3 * m + 1)) : Closed .sw1 (4 * m + 1)

/-- **Master 4×4 soundness theorem:** every `Closed k w` merges `w` with `pairTarget k w`. -/
theorem meets_of_Closed {k : PairKind} {w : ℕ} (h : Closed k w) :
    Row314SmallerTransfers.Meets w (pairTarget k w) := by
  induction h with
  | p_base hg => exact meets_of_Good3w2 hg
  | p_to_r j m _ ih =>
    have ⟨s1, s2⟩ := step_3w2_to_9w2 j m
    exact meets_of_iter s1 s2 ih
  | q_mod4_3 m _ ih =>
    have ⟨s1, s2⟩ := step_3wm1_mod4_eq3 m
    exact meets_of_iter s1 s2 (meets_symm ih)
  | q_mod16_9 m _ ih =>
    have ⟨s1, s2⟩ := step_3wm1_mod16_eq9 m
    exact meets_of_iter s1 s2 (meets_symm ih)
  | q_mod16_1 m _ ih =>
    have ⟨s1, s2⟩ := step_3wm1_mod16_eq1 m
    exact meets_of_iter s1 s2 ih
  | r_mod4_2 m _ ih =>
    have ⟨s1, s2⟩ := step_9w2_mod4_eq2 m
    exact meets_of_iter s1 s2 ih
  | r_mod8_3 m _ ih =>
    have ⟨s1, s2⟩ := step_9w2_mod8_eq3 m
    exact meets_of_iter s1 s2 ih
  | s_even m _ ih =>
    show Row314SmallerTransfers.Meets (2 * m) (2 * m + 1)
    exact meets_of_iter (x' := m) (y' := 3 * m + 2) (kx := 1) (ky := 1)
      (by simp [step_even]) (by simp [step_odd]) ih
  | s_mod4_1 m _ ih =>
    have ⟨s1, s2⟩ := step_w1_mod4_eq1 m
    exact meets_of_iter s1 s2 (by simpa [pairTarget, show 3 * m + 1 + 1 = 3 * m + 2 by omega] using ih)

/-! ## 4. Six pairwise-disjoint `mod 64` portals for `(z, z + 6)` (exact density `5/96 ≈ 5.21%`) -/

private def w_p4_8_X  : List Bool := [false, false, true]
private def w_p4_8_Y  : List Bool := [false, true, false]
private def w_p10_X   : List Bool := [false, true, false, false]
private def w_p10_Y   : List Bool := [false, false, false, false]
private def w_p5_32_X : List Bool := [true, false, false, false, true]
private def w_p5_32_Y : List Bool := [true, true, false, true, false]
private def w_p6_16_X : List Bool := [false, true, true, false]
private def w_p6_16_Y : List Bool := [false, false, true, true]
private def w_p34_X   : List Bool := [false, true, false, true, false, false]
private def w_p34_Y   : List Bool := [false, false, false, true, false, false]
private def w_p51_X   : List Bool := [true, true, false, false, true, false]
private def w_p51_Y   : List Bool := [true, false, true, true, false, true]

/-- Combined predicate covering `5/96 ≈ 5.2083%` of ALL `z : ℕ` (pairwise disjoint mod 64). -/
def ClosedZ6 (z : ℕ) : Prop :=
  (∃ u, z = 4  +  8 * u ∧ ∃ m, 2 + 3 * u = 2 * m ∧ Closed .sw1 m) ∨
  (∃ u, z = 10 + 16 * u ∧ Closed .q3wm1 (1 + u)) ∨
  (∃ u, z = 5  + 32 * u ∧ ∃ m, 2 + 9 * u = 2 * m ∧ Closed .p3w2 m) ∨
  (∃ u, z = 6  + 16 * u ∧ ∃ m, 4 + 9 * u = 4 * m ∧ Closed .sw1 m) ∨
  (∃ u, z = 34 + 64 * u ∧ Closed .q3wm1 (2 + 3 * u)) ∨
  (∃ u, z = 51 + 64 * u ∧ ∃ m, 22 + 27 * u = 4 * m ∧ Closed .p3w2 m)

theorem meets_of_ClosedZ6 {z : ℕ} (h : ClosedZ6 z) :
    Row314SmallerTransfers.Meets z (z + 6) := by
  rcases h with
    ⟨u, rfl, m, hm, hc⟩ |
    ⟨u, rfl, hc⟩ |
    ⟨u, rfl, m, hm, hc⟩ |
    ⟨u, rfl, m, hm, hc⟩ |
    ⟨u, rfl, hc⟩ |
    ⟨u, rfl, m, hm, hc⟩
  · have hx := iter_of_runWord w_p4_8_X (a := 4) (b := 8) (a' := 2) (b' := 3) (by decide) u
    have hy := iter_of_runWord w_p4_8_Y (a := 10) (b := 8) (a' := 4) (b' := 3) (by decide) u
    simp only [w_p4_8_X, w_p4_8_Y, List.length_cons, List.length_nil] at hx hy
    rw [show 4 + 8 * u + 6 = 10 + 8 * u by omega]
    refine meets_of_iter hx hy ?_
    rw [hm, show 4 + 3 * u = 2 * m + 2 by omega]
    exact meets_w_add_pow2 1 m (meets_of_Closed hc)
  · have hx := iter_of_runWord w_p10_X (a := 10) (b := 16) (a' := 2) (b' := 3) (by decide) u
    have hy := iter_of_runWord w_p10_Y (a := 16) (b := 16) (a' := 1) (b' := 1) (by decide) u
    simp only [w_p10_X, w_p10_Y, List.length_cons, List.length_nil] at hx hy
    rw [show 10 + 16 * u + 6 = 16 + 16 * u by omega]
    refine meets_of_iter hx hy ?_
    rw [show 2 + 3 * u = 3 * (1 + u) - 1 by omega, show 1 + 1 * u = 1 + u by omega]
    exact meets_symm (meets_of_Closed hc)
  · have hx := iter_of_runWord w_p5_32_X (a := 5) (b := 32) (a' := 2) (b' := 9) (by decide) u
    have hy := iter_of_runWord w_p5_32_Y (a := 11) (b := 32) (a' := 10) (b' := 27) (by decide) u
    simp only [w_p5_32_X, w_p5_32_Y, List.length_cons, List.length_nil] at hx hy
    rw [show 5 + 32 * u + 6 = 11 + 32 * u by omega]
    refine meets_of_iter hx hy ?_
    rw [hm, show 10 + 27 * u = 3 * (2 * m) + 4 by omega]
    exact meets_3w_add_pow2 1 m (meets_of_Closed hc)
  · have hx := iter_of_runWord w_p6_16_X (a := 6) (b := 16) (a' := 4) (b' := 9) (by decide) u
    have hy := iter_of_runWord w_p6_16_Y (a := 12) (b := 16) (a' := 8) (b' := 9) (by decide) u
    simp only [w_p6_16_X, w_p6_16_Y, List.length_cons, List.length_nil] at hx hy
    rw [show 6 + 16 * u + 6 = 12 + 16 * u by omega]
    refine meets_of_iter hx hy ?_
    rw [hm, show 8 + 9 * u = 4 * m + 4 by omega]
    exact meets_w_add_pow2 2 m (meets_of_Closed hc)
  · have hx := iter_of_runWord w_p34_X (a := 34) (b := 64) (a' := 5) (b' := 9) (by decide) u
    have hy := iter_of_runWord w_p34_Y (a := 40) (b := 64) (a' := 2) (b' := 3) (by decide) u
    simp only [w_p34_X, w_p34_Y, List.length_cons, List.length_nil] at hx hy
    rw [show 34 + 64 * u + 6 = 40 + 64 * u by omega]
    refine meets_of_iter hx hy ?_
    rw [show 5 + 9 * u = 3 * (2 + 3 * u) - 1 by omega]
    exact meets_symm (meets_of_Closed hc)
  · have hx := iter_of_runWord w_p51_X (a := 51) (b := 64) (a' := 22) (b' := 27) (by decide) u
    have hy := iter_of_runWord w_p51_Y (a := 57) (b := 64) (a' := 74) (b' := 81) (by decide) u
    simp only [w_p51_X, w_p51_Y, List.length_cons, List.length_nil] at hx hy
    rw [show 51 + 64 * u + 6 = 57 + 64 * u by omega]
    refine meets_of_iter hx hy ?_
    rw [hm, show 74 + 81 * u = 3 * (4 * m) + 8 by omega]
    exact meets_3w_add_pow2 2 m (meets_of_Closed hc)

/-! ## 5. Sharpened `class 26` theorems (`5/96 ≈ 5.21%`, `8/15 ≈ 53.33%`, `8/45 ≈ 17.78%`) -/

/-- **ALL licensed `class 26` (`5/96 ≈ 5.2083%`, up from `19/512 ≈ 3.7109%`):** -/
theorem b26_closed_of_ClosedZ6 {P : ℕ → Prop} (a : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (licensed : CheapSix (source a))
    (below : Below old P (B26 a))
    (hg : ClosedZ6 (z26 a)) :
    Q P (B26 a) :=
  b26_of_z6_meet a inv licensed below (meets_of_ClosedZ6 hg)

/-- **`14547 + 262144 * v` (`8/15 ≈ 53.33%`, up from `1/2 = 50.00%`):** -/
theorem b26_14547_closed_8_15 {P : ℕ → Prop} (v : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (B26 (14547 + 262144 * v)))
    (hc : Closed .p3w2 (5224900136 + 94143178827 * v)) :
    Q P (B26 (14547 + 262144 * v)) := by
  have hb := iter_of_runWord
    [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
     false, false, true, false, true, false, true, false, false, true, true, false, false, true,
     false, false, false, true, false, false, false, false, false, false, true, false, false, true,
     false, true, true]
    (a := 1423529491066642) (b := 25649407252758528)
    (a' := 15674700410) (b' := 282429536481) (by decide +kernel) v
  have hl := iter_of_runWord
    [true, false, true, false, true, true, false, false, true, false, true, true, true, true,
     true, false, true, false, false, false, true, false, false, false, false, true, true, true,
     false, true, false, false, false, true, false, true, false, false, false, false, false, false,
     false, false]
    (a := 237254915178017) (b := 4274901208793088)
    (a' := 5224900136) (b' := 94143178827) (by decide +kernel) v
  have eB : B26 (14547 + 262144 * v) = 1423529491066642 + 25649407252758528 * v := by
    unfold B26; omega
  have eL : 9 * lower18 (14547 + 262144 * v) - 1 = 237254915178017 + 4274901208793088 * v := by
    dsimp [lower18]; omega
  simp only [List.length_cons, List.length_nil] at hb hl
  have hm : Row314SmallerTransfers.Meets (B26 (14547 + 262144 * v))
      (9 * lower18 (14547 + 262144 * v) - 1) := by
    rw [eB, eL]
    refine meets_of_iter hb hl ?_
    rw [show 15674700410 + 282429536481 * v = 3 * (5224900136 + 94143178827 * v) + 2 by omega]
    exact meets_symm (meets_of_Closed hc)
  exact b26_of_any_arm_meet _ inv (Row314B15FinalLicences.cheap14547 v) below (Or.inr (Or.inl hm))

/-- **`1078 + 8192 * v` (`8/45 ≈ 17.78%`, up from `1/8 = 12.50%`):** -/
theorem b26_1078_closed_8_45 {P : ℕ → Prop} (v : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (B26 (1078 + 8192 * v)))
    (hc : Closed .q3wm1 (459625225 + 3486784401 * v)) :
    Q P (B26 (1078 + 8192 * v)) := by
  have hb := iter_of_runWord
    [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
     false, false, true, false, true, false, true, false, false, true, true, false, false, false,
     false, false, false, false, false, false, false, false, false, true, true, false]
    (a := 105658907389714) (b := 801543976648704)
    (a' := 459625225) (b' := 3486784401) (by decide +kernel) v
  have hl := iter_of_runWord
    [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
     false, true, false, true, true, false, false, false, true, true, false, true, true, true,
     true, false, true, false, false, false, true, false, false, false, true]
    (a := 1956646433170) (b := 14843406974976)
    (a' := 1378875674) (b' := 10460353203) (by decide +kernel) v
  have eB : B26 (1078 + 8192 * v) = 105658907389714 + 801543976648704 * v := by
    unfold B26; omega
  have eL : lower18 (1078 + 8192 * v) = 1956646433170 + 14843406974976 * v := by
    dsimp [lower18]; omega
  simp only [List.length_cons, List.length_nil] at hb hl
  have hm : Row314SmallerTransfers.Meets (B26 (1078 + 8192 * v))
      (lower18 (1078 + 8192 * v)) := by
    rw [eB, eL]
    refine meets_of_iter hb hl ?_
    rw [show 1378875674 + 10460353203 * v = 3 * (459625225 + 3486784401 * v) - 1 by omega]
    exact meets_of_Closed hc
  exact b26_of_any_arm_meet _ inv (Row314B15LicensedParent.cheap v) below (Or.inl hm)


end CollatzConjecture.PairMergeSystem
