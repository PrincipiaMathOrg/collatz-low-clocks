import Collatz.Community.Ledger.ForwardFreeHalving
import Collatz.Community.Ledger.ThreeGradeLadder

/-! # Non-homogeneous grade-ladder reductions on `Forward` (`E2 → E3`)

Builds on `ForwardFreeHalving.collatz_iff_forward_on_E2` (`E2 = E \ FreeHalf`, note `n-dd92c92317`)
and `ThreeGradeLadder.centre_one`.

For any centre `c ≥ 1` whose two arms `4c - 1` and `64c - 1` reach `1` in `t1` and `t2` shortcut
steps with `o1 = oddc t1 (4c - 1)` and `o2 = oddc t2 (64c - 1)` odd steps, every shifted input
`u = 2^b * M + c` with `t1 ≤ b + 2` and `t2 ≤ b + 6` satisfies
`F_P(2^b * M + c) ↔ (P (1 + 2^G1 * M) → P (1 + 2^G2 * M))`,
where `G1 = b + 2 - t1 + 2 * o1` and `G2 = b + 6 - t2 + 2 * o2` (`forward_iff_grade`).
Unlike `ForwardThreeTransfer` and `ForwardFreeHalving`, this mechanism is non-homogeneous (it uses
`T^t1 (4c - 1) = 1` and `T^t2 (64c - 1) = 1`, breaking the `3x + 5` barrier) and removes infinite
families of **odd** sources from `E2`.

Main results:
* `E3 u := ForwardFreeHalving.E2 u ∧ ¬ GradeDominated u`, a strict subset of `E2` with no elements
  added outside `E2`. `forward_iff_on_E3` and `collatz_iff_forward_on_E3` prove Collatz is
  equivalent to `Forward ReachesOne` on `E3`.
* Concrete infinite families proved inside `GradeDominated`:
  - `odd_family_119_dominated`: all odd `u = 2^b * M + 119` (`b ≥ 34`, `M ≥ 1`), via one step to
    `2^(b - 5) * M + 2`.
  - `up_family_95_dominated`: every centre `c` with `G1 ≤ G2 ≤ b + 1` and `41 ≤ G1`, via a
    `G2 - G1`-step chain through `c_+ = 95`.
  - `down_family_338_dominated`: every centre `c` with `113 ≤ G2 ≤ G1 ≤ b + 14`, via a
    `G1 - G2`-step chain through `c_- = 338`.
* `witness_in_E2_not_E3`: kernel-verified strictness witness `u = 85899346039 = 2^34 * 5 + 119`,
  proving `u % 2 = 1 ∧ E2 u ∧ ¬ E3 u`.
* `grade_iff_of_two_generators` and `collatz_iff_forward_twoGen`: two single odd progressions
  `C_+ = {2^30 * M + 205}` and `C_- = {2^34 * M + 1001}` (`M ≥ 1`) already imply the full
  positive-grade ladder `P (1 + 2^G1 * M) ↔ P (1 + 2^G2 * M)` for all `M ≥ 1`, `G1, G2 ≥ 29`,
  collapsing every centre `c ≥ 1` whose arms reach `1` with no cap on `D1(c)` or `D2(c)`.

The rule on `E3` remains open; no global Collatz claim is made.
-/

namespace CollatzConjecture.ForwardGradeLadder

open DirectedFourTowerGap (Forward)
open ThreeGradeLadder (oddc)

private theorem lower_split (b M c : ℕ) (hc : 1 ≤ c) :
    4 * (2 ^ b * M + c) - 1 = (4 * c - 1) + 2 ^ (b + 2) * 3 ^ 0 * M := by
  have h : 4 * (2 ^ b * M) = 2 ^ (b + 2) * 3 ^ 0 * M := by ring
  omega

private theorem upper_split (b M c : ℕ) (hc : 1 ≤ c) :
    64 * (2 ^ b * M + c) - 1 = (64 * c - 1) + 2 ^ (b + 6) * 3 ^ 0 * M := by
  have h : 64 * (2 ^ b * M) = 2 ^ (b + 6) * 3 ^ 0 * M := by ring
  omega

/-- Grade transport of a `Forward` instance `u = 2^b * M + c`. -/
theorem forward_iff_grade {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {c t1 o1 t2 o2 b M : ℕ} (hc : 1 ≤ c)
    (hr1 : shortcutStep^[t1] (4 * c - 1) = 1) (ho1 : oddc t1 (4 * c - 1) = o1)
    (hr2 : shortcutStep^[t2] (64 * c - 1) = 1) (ho2 : oddc t2 (64 * c - 1) = o2)
    (hb1 : t1 ≤ b + 2) (hb2 : t2 ≤ b + 6) :
    (P (4 * (2 ^ b * M + c) - 1) → P (64 * (2 ^ b * M + c) - 1)) ↔
      (P (1 + 2 ^ (b + 2 - t1 + 2 * o1) * M) → P (1 + 2 ^ (b + 6 - t2 + 2 * o2) * M)) := by
  have lo : P (4 * (2 ^ b * M + c) - 1) ↔ P (1 + 2 ^ (b + 2 - t1 + 2 * o1) * M) := by
    have h := ThreeGradeLadder.centre_one hp hr1 ho1 (b + 2 - t1) 0 M
    rw [show t1 + (b + 2 - t1) = b + 2 by omega, Nat.zero_add] at h
    rw [lower_split b M c hc]
    exact h
  have up : P (64 * (2 ^ b * M + c) - 1) ↔ P (1 + 2 ^ (b + 6 - t2 + 2 * o2) * M) := by
    have h := ThreeGradeLadder.centre_one hp hr2 ho2 (b + 6 - t2) 0 M
    rw [show t2 + (b + 6 - t2) = b + 6 by omega, Nat.zero_add] at h
    rw [upper_split b M c hc]
    exact h
  rw [lo, up]

/-! ## General grade-dominance reduction (`E2 → E3`) -/

/-- `u` realizes the grade implication `X_G1(M) → X_G2(M)` through a centre `c ≥ 1` whose arms
reach `1`. -/
def HasGradeStep (u M G1 G2 : ℕ) : Prop :=
  ∃ b c t1 t2 : ℕ, 1 ≤ c ∧ u = 2 ^ b * M + c ∧
    shortcutStep^[t1] (4 * c - 1) = 1 ∧ shortcutStep^[t2] (64 * c - 1) = 1 ∧
    t1 ≤ b + 2 ∧ t2 ≤ b + 6 ∧
    G1 = b + 2 - t1 + 2 * oddc t1 (4 * c - 1) ∧
    G2 = b + 6 - t2 + 2 * oddc t2 (64 * c - 1)

theorem forward_iff_of_hasGradeStep {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u M G1 G2 : ℕ} (hs : HasGradeStep u M G1 G2) :
    (P (4 * u - 1) → P (64 * u - 1)) ↔ (P (1 + 2 ^ G1 * M) → P (1 + 2 ^ G2 * M)) := by
  obtain ⟨b, c, t1, t2, hc, rfl, hr1, hr2, hb1, hb2, rfl, rfl⟩ := hs
  exact forward_iff_grade hp hc hr1 rfl hr2 rfl hb1 hb2

/-- `G1` reaches `G2` via a finite chain of strictly smaller positive `Forward` instances `v < u`. -/
def SmallerGradeReach (u M G1 G2 : ℕ) : Prop :=
  Relation.ReflTransGen (fun G G' => ∃ v, 0 < v ∧ v < u ∧ HasGradeStep v M G G') G1 G2

/-- `u` is grade-dominated if it realizes a grade step `G1 → G2` already reachable through strictly
smaller positive `Forward` instances. -/
def GradeDominated (u : ℕ) : Prop :=
  ∃ M G1 G2, HasGradeStep u M G1 G2 ∧ SmallerGradeReach u M G1 G2

/-- The strictly smaller residual source set: `E2` minus `GradeDominated`. -/
def E3 (u : ℕ) : Prop := ForwardFreeHalving.E2 u ∧ ¬ GradeDominated u

theorem E3_sub_E2 {u : ℕ} (h : E3 u) : ForwardFreeHalving.E2 u := h.1

private theorem imp_of_smallerGradeReach {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {u M G1 G2 : ℕ}
    (ih : ∀ v < u, 0 < v → P (4 * v - 1) → P (64 * v - 1))
    (hreach : SmallerGradeReach u M G1 G2) :
    P (1 + 2 ^ G1 * M) → P (1 + 2 ^ G2 * M) := by
  induction hreach with
  | refl => exact id
  | tail _ edge ih_r =>
    obtain ⟨v, hv_pos, hv_lt, hv_step⟩ := edge
    exact fun hG1 => ((forward_iff_of_hasGradeStep inv hv_step).mp (ih v hv_lt hv_pos)) (ih_r hG1)

/-- **`Forward` only needs the sources in `E3`.** -/
theorem forward_iff_on_E3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Forward P ↔ ∀ u, E3 u → P (4 * u - 1) → P (64 * u - 1) := by
  constructor
  · intro fwd u hE3 h
    exact fwd u hE3.1.1.1 h
  · intro rule u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu h
      by_cases h3 : 3 ∣ u
      · obtain ⟨q, rfl⟩ := h3
        have hq : 0 < q := by omega
        exact (ForwardThreeTransfer.three_iff inv q hq).mpr (ih (2 * q) (by omega) (by omega)) h
      · by_cases hmt : ∃ t, shortcutStep^[t + 2] (4 * u - 1) = shortcutStep^[t + 6] (64 * u - 1)
        · obtain ⟨t, ht⟩ := hmt
          exact (ForwardOnE.merge_iff inv u t ht).mp h
        · by_cases hf : ForwardFreeHalving.FreeHalf u
          · obtain ⟨a, m, hm, ham, rfl⟩ := hf
            have hv : 0 < 2 ^ a * m := Nat.mul_pos (pow_pos (by norm_num) a) (by omega)
            exact (ForwardFreeHalving.rule_iff_half inv hm ham).mpr (ih (2 ^ a * m) (by omega) hv) h
          · by_cases hg : GradeDominated u
            · obtain ⟨M, G1, G2, hstep, hreach⟩ := hg
              exact (forward_iff_of_hasGradeStep inv hstep).mpr
                (imp_of_smallerGradeReach inv ih hreach) h
            · exact rule u ⟨⟨⟨hu, h3, fun t ht => hmt ⟨t, ht⟩⟩, hf⟩, hg⟩ h

/-- **Collatz ⇔ the directed rule for `ReachesOne` on `E3`.** -/
theorem collatz_iff_forward_on_E3 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ u, E3 u → ReachesOne (4 * u - 1) → ReachesOne (64 * u - 1) := by
  rw [DirectedFourForwardCover.collatz_iff_forward,
    forward_iff_on_E3 OneFamilyChainEndToEnd.reachesOne_shortcut_invariant]

/-! ## Kernel-checked centre runs (chunked to ≤ 30 steps each) and concrete infinite families -/

private theorem oddc_add (a b c : ℕ) :
    oddc (a + b) c = oddc a c + oddc b (shortcutStep^[a] c) := by
  induction a generalizing c with
  | zero => simp [oddc]
  | succ a ih =>
    rw [Nat.succ_add, oddc, oddc, Function.iterate_succ_apply, ih]
    omega

private theorem run_trans {k1 k2 k x y z o1 o2 o : ℕ} (hk : k1 + k2 = k) (ho : o1 + o2 = o)
    (h1 : shortcutStep^[k1] x = y ∧ oddc k1 x = o1)
    (h2 : shortcutStep^[k2] y = z ∧ oddc k2 y = o2) :
    shortcutStep^[k] x = z ∧ oddc k x = o := by
  subst hk; subst ho
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, h1.1, h2.1]
  · rw [oddc_add, h1.1, h1.2, h2.2]

theorem run_2_lo : shortcutStep^[11] (4 * 2 - 1) = 1 ∧ oddc 11 (4 * 2 - 1) = 5 := by decide
theorem run_2_hi : shortcutStep^[31] (64 * 2 - 1) = 1 ∧ oddc 31 (64 * 2 - 1) = 15 := by decide

theorem run_119_lo : shortcutStep^[20] (4 * 119 - 1) = 1 ∧ oddc 20 (4 * 119 - 1) = 7 := by decide
theorem run_119_hi : shortcutStep^[40] (64 * 119 - 1) = 1 ∧ oddc 40 (64 * 119 - 1) = 17 := by decide

theorem run_95_lo : shortcutStep^[39] (4 * 95 - 1) = 1 ∧ oddc 39 (4 * 95 - 1) = 19 := by
  have h1 : shortcutStep^[25] 379 = 56 ∧ oddc 25 379 = 14 := by decide
  have h2 : shortcutStep^[14] 56 = 1 ∧ oddc 14 56 = 5 := by decide
  exact run_trans rfl rfl h1 h2

theorem run_95_hi : shortcutStep^[46] (64 * 95 - 1) = 1 ∧ oddc 46 (64 * 95 - 1) = 21 := by
  have h1 : shortcutStep^[25] 6079 = 289 ∧ oddc 25 6079 = 13 := by decide
  have h2 : shortcutStep^[21] 289 = 1 ∧ oddc 21 289 = 8 := by decide
  exact run_trans rfl rfl h1 h2

theorem run_338_lo : shortcutStep^[101] (4 * 338 - 1) = 1 ∧ oddc 101 (4 * 338 - 1) = 57 := by
  have h1 : shortcutStep^[25] 1351 = 580 ∧ oddc 25 1351 = 15 := by decide
  have h2 : shortcutStep^[25] 580 = 263 ∧ oddc 25 580 = 15 := by decide
  have h3 : shortcutStep^[25] 263 = 3077 ∧ oddc 25 263 = 18 := by decide
  have h4 : shortcutStep^[25] 3077 = 2 ∧ oddc 25 3077 = 9 := by decide
  have h5 : shortcutStep^[1] 2 = 1 ∧ oddc 1 2 = 0 := by decide
  have h12 : shortcutStep^[50] 1351 = 263 ∧ oddc 50 1351 = 30 := run_trans rfl rfl h1 h2
  have h13 : shortcutStep^[75] 1351 = 3077 ∧ oddc 75 1351 = 48 := run_trans rfl rfl h12 h3
  have h14 : shortcutStep^[100] 1351 = 2 ∧ oddc 100 1351 = 57 := run_trans rfl rfl h13 h4
  exact run_trans rfl rfl h14 h5

theorem run_338_hi : shortcutStep^[100] (64 * 338 - 1) = 1 ∧ oddc 100 (64 * 338 - 1) = 54 := by
  have h1 : shortcutStep^[25] 21631 = 83258 ∧ oddc 25 21631 = 17 := by decide
  have h2 : shortcutStep^[25] 83258 = 106829 ∧ oddc 25 83258 = 16 := by decide
  have h3 : shortcutStep^[25] 106829 = 1694 ∧ oddc 25 106829 = 12 := by decide
  have h4 : shortcutStep^[25] 1694 = 1 ∧ oddc 25 1694 = 9 := by decide
  have h12 : shortcutStep^[50] 21631 = 106829 ∧ oddc 50 21631 = 33 := run_trans rfl rfl h1 h2
  have h13 : shortcutStep^[75] 21631 = 1694 ∧ oddc 75 21631 = 45 := run_trans rfl rfl h12 h3
  exact run_trans rfl rfl h13 h4

theorem run_205_lo : shortcutStep^[29] (4 * 205 - 1) = 1 ∧ oddc 29 (4 * 205 - 1) = 12 := by decide
theorem run_205_hi : shortcutStep^[36] (64 * 205 - 1) = 1 ∧ oddc 36 (64 * 205 - 1) = 14 := by decide

theorem run_1001_lo : shortcutStep^[36] (4 * 1001 - 1) = 1 ∧ oddc 36 (4 * 1001 - 1) = 15 := by decide
theorem run_1001_hi : shortcutStep^[35] (64 * 1001 - 1) = 1 ∧ oddc 35 (64 * 1001 - 1) = 12 := by decide

/-- Concrete odd infinite family removed from `E2`: every `u = 2^b * M + 119` (`b ≥ 34`, `M ≥ 1`)
is grade-dominated in a single step by `v = 2^(b - 5) * M + 2`. -/
theorem odd_family_119_dominated {b M : ℕ} (hb : 34 ≤ b) (hM : 1 ≤ M) :
    GradeDominated (2 ^ b * M + 119) := by
  refine ⟨M, b - 4, b, ?_, ?_⟩
  · refine ⟨b, 119, 20, 40, by decide, rfl, run_119_lo.1, run_119_hi.1, by omega, by omega, ?_, ?_⟩
    · rw [run_119_lo.2]; omega
    · rw [run_119_hi.2]; omega
  · apply Relation.ReflTransGen.single
    refine ⟨2 ^ (b - 5) * M + 2, by omega, ?_, ?_⟩
    · have hpow : 2 ^ b = 32 * 2 ^ (b - 5) := by
        have hsplit : b = 5 + (b - 5) := by omega
        conv_lhs => rw [hsplit]
        rw [pow_add]
        ring
      have hbig : 2 ^ 29 ≤ 2 ^ (b - 5) := Nat.pow_le_pow_right (by decide) (by omega)
      have h29 : 119 < 2 ^ 29 := by norm_num
      rw [hpow]
      nlinarith
    · refine ⟨b - 5, 2, 11, 31, by decide, rfl, run_2_lo.1, run_2_hi.1, by omega, by omega, ?_, ?_⟩
      · rw [run_2_lo.2]; omega
      · rw [run_2_hi.2]; omega

/-- Upward multi-step chain via `c_+ = 95`: any `u = 2^b * M + c` with `M ≥ 1` realizing `G1 → G2`
where `41 ≤ G1 ≤ G2 ≤ b + 1` is grade-dominated (with zero exceptions outside `E2`). -/
theorem up_family_95_dominated {u M b c G1 G2 : ℕ}
    (hM : 1 ≤ M) (hu : u = 2 ^ b * M + c)
    (hs : HasGradeStep u M G1 G2) (h41 : 41 ≤ G1) (hle : G1 ≤ G2) (hcap : G2 ≤ b + 1) :
    GradeDominated u := by
  refine ⟨M, G1, G2, hs, ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, G2 = G1 + d := ⟨G2 - G1, by omega⟩
  clear hs hle
  induction d with
  | zero => exact Relation.ReflTransGen.refl
  | succ d ih =>
    apply Relation.ReflTransGen.tail (ih (by omega))
    let b' := G1 + d - 1
    refine ⟨2 ^ b' * M + 95, by omega, ?_, ?_⟩
    · have hb'_lt : b' + 1 ≤ b := by omega
      have hpow : 2 * 2 ^ b' ≤ 2 ^ b := by
        calc
          2 * 2 ^ b' = 2 ^ (b' + 1) := by rw [pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb'_lt
      have hbig : 2 ^ 40 ≤ 2 ^ b' := Nat.pow_le_pow_right (by decide) (by omega)
      have h95 : 95 < 2 ^ 40 := by norm_num
      rw [hu]
      nlinarith
    · refine ⟨b', 95, 39, 46, by decide, rfl, run_95_lo.1, run_95_hi.1, by omega, by omega, ?_, ?_⟩
      · rw [run_95_lo.2]; omega
      · rw [run_95_hi.2]; omega

/-- Downward multi-step chain via `c_- = 338`: any `u = 2^b * M + c` with `M ≥ 1` realizing `G1 → G2`
where `113 ≤ G2 ≤ G1 ≤ b + 14` is grade-dominated (with zero exceptions outside `E2`). -/
theorem down_family_338_dominated {u M b c G1 G2 : ℕ}
    (hM : 1 ≤ M) (hu : u = 2 ^ b * M + c)
    (hs : HasGradeStep u M G1 G2) (h113 : 113 ≤ G2) (hle : G2 ≤ G1) (hcap : G1 ≤ b + 14) :
    GradeDominated u := by
  refine ⟨M, G1, G2, hs, ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, G1 = G2 + d := ⟨G1 - G2, by omega⟩
  clear hs hle
  induction d with
  | zero => exact Relation.ReflTransGen.refl
  | succ d ih =>
    apply Relation.ReflTransGen.head ?_ (ih (by omega))
    let b' := G2 + d - 14
    refine ⟨2 ^ b' * M + 338, by omega, ?_, ?_⟩
    · have hb'_lt : b' + 1 ≤ b := by omega
      have hpow : 2 * 2 ^ b' ≤ 2 ^ b := by
        calc
          2 * 2 ^ b' = 2 ^ (b' + 1) := by rw [pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb'_lt
      have hbig : 2 ^ 99 ≤ 2 ^ b' := Nat.pow_le_pow_right (by decide) (by omega)
      have h338 : 338 < 2 ^ 99 := by norm_num
      rw [hu]
      nlinarith
    · refine ⟨b', 338, 101, 100, by decide, rfl, run_338_lo.1, run_338_hi.1, by omega, by omega, ?_, ?_⟩
      · rw [run_338_lo.2]; omega
      · rw [run_338_hi.2]; omega

/-! ## Kernel-verified strictness: an odd witness in `E2 \ E3` -/

private theorem iterate_one (k : ℕ) : shortcutStep^[k] 1 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs with h1 h2
    · omega
    · decide
    · decide
    · omega

private def noMeet : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, x, y => decide (x ≠ y) && noMeet n (shortcutStep x) (shortcutStep y)

private theorem noMeet_sound : ∀ n x y, noMeet n x y = true →
    ∀ t < n, shortcutStep^[t] x ≠ shortcutStep^[t] y
  | 0, _, _, _, t, ht => by omega
  | n + 1, x, y, h, t, ht => by
    simp only [noMeet, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t with
    | zero => exact h.1
    | succ t =>
      simpa only [Function.iterate_succ_apply] using
        noMeet_sound n (shortcutStep x) (shortcutStep y) h.2 t (by omega)

private theorem noMeet_add : ∀ n1 n2 x y,
    noMeet n1 x y = true → noMeet n2 (shortcutStep^[n1] x) (shortcutStep^[n1] y) = true →
    noMeet (n1 + n2) x y = true
  | 0, _, _, _, _, h2 => by simpa using h2
  | n1 + 1, n2, x, y, h1, h2 => by
    simp only [noMeet, Bool.and_eq_true] at h1
    rw [Nat.succ_add, noMeet, Bool.and_eq_true]
    exact ⟨h1.1, noMeet_add n1 n2 (shortcutStep x) (shortcutStep y) h1.2
      (by simpa only [Function.iterate_succ_apply] using h2)⟩

private theorem iter_trans {k1 k2 k x y z : ℕ} (hk : k1 + k2 = k)
    (h1 : shortcutStep^[k1] x = y) (h2 : shortcutStep^[k2] y = z) :
    shortcutStep^[k] x = z := by
  subst hk
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

private theorem witness_lo_hits : shortcutStep^[205] (4 * 85899346039 - 1) = 1 := by
  have h1 : shortcutStep^[30] 343597384155 = 170061121 := by decide
  have h2 : shortcutStep^[30] 170061121 = 757538 := by decide
  have h3 : shortcutStep^[30] 757538 = 91124 := by decide
  have h4 : shortcutStep^[30] 91124 = 1219 := by decide
  have h5 : shortcutStep^[30] 1219 = 155 := by decide
  have h6 : shortcutStep^[30] 155 = 4616 := by decide
  have h7 : shortcutStep^[25] 4616 = 1 := by decide
  have h12 : shortcutStep^[60] 343597384155 = 757538 := iter_trans rfl h1 h2
  have h13 : shortcutStep^[90] 343597384155 = 91124 := iter_trans rfl h12 h3
  have h14 : shortcutStep^[120] 343597384155 = 1219 := iter_trans rfl h13 h4
  have h15 : shortcutStep^[150] 343597384155 = 155 := iter_trans rfl h14 h5
  have h16 : shortcutStep^[180] 343597384155 = 4616 := iter_trans rfl h15 h6
  exact iter_trans rfl h16 h7

private theorem witness_hi_hits : shortcutStep^[152] (64 * 85899346039 - 1) = 1 := by
  have h1 : shortcutStep^[30] 5497558146495 = 24488801314 := by decide
  have h2 : shortcutStep^[30] 24488801314 = 4040189 := by decide
  have h3 : shortcutStep^[30] 4040189 = 485921 := by decide
  have h4 : shortcutStep^[30] 485921 = 722 := by decide
  have h5 : shortcutStep^[30] 722 = 4 := by decide
  have h6 : shortcutStep^[2] 4 = 1 := by decide
  have h12 : shortcutStep^[60] 5497558146495 = 4040189 := iter_trans rfl h1 h2
  have h13 : shortcutStep^[90] 5497558146495 = 485921 := iter_trans rfl h12 h3
  have h14 : shortcutStep^[120] 5497558146495 = 722 := iter_trans rfl h13 h4
  have h15 : shortcutStep^[150] 5497558146495 = 4 := iter_trans rfl h14 h5
  exact iter_trans rfl h15 h6

private theorem witness_noMeet :
    noMeet 203 (shortcutStep^[2] (4 * 85899346039 - 1))
      (shortcutStep^[6] (64 * 85899346039 - 1)) = true := by
  have hsA : shortcutStep^[2] (4 * 85899346039 - 1) = 773094114350 := by decide
  have hsB : shortcutStep^[6] (64 * 85899346039 - 1) = 62620623262430 := by decide
  rw [hsA, hsB]
  have a1 : shortcutStep^[30] 773094114350 = 127545841 := by decide
  have b1 : shortcutStep^[30] 62620623262430 = 3443737685 := by decide
  have a2 : shortcutStep^[30] 127545841 = 568154 := by decide
  have b2 : shortcutStep^[30] 3443737685 = 5113367 := by decide
  have a3 : shortcutStep^[30] 568154 = 22781 := by decide
  have b3 : shortcutStep^[30] 5113367 = 614996 := by decide
  have a4 : shortcutStep^[30] 22781 = 2744 := by decide
  have b4 : shortcutStep^[30] 614996 = 917 := by decide
  have a5 : shortcutStep^[30] 2744 = 350 := by decide
  have b5 : shortcutStep^[30] 917 = 1 := by decide
  have a6 : shortcutStep^[30] 350 = 1154 := by decide
  have b6 : shortcutStep^[30] 1 = 1 := by decide
  have m1 : noMeet 30 773094114350 62620623262430 = true := by decide
  have m2 : noMeet 30 127545841 3443737685 = true := by decide
  have m3 : noMeet 30 568154 5113367 = true := by decide
  have m4 : noMeet 30 22781 614996 = true := by decide
  have m5 : noMeet 30 2744 917 = true := by decide
  have m6 : noMeet 30 350 1 = true := by decide
  have m7 : noMeet 23 1154 1 = true := by decide
  have c67 : noMeet 53 350 1 = true := noMeet_add 30 23 _ _ m6 (by rw [a6, b6]; exact m7)
  have c57 : noMeet 83 2744 917 = true := noMeet_add 30 53 _ _ m5 (by rw [a5, b5]; exact c67)
  have c47 : noMeet 113 22781 614996 = true := noMeet_add 30 83 _ _ m4 (by rw [a4, b4]; exact c57)
  have c37 : noMeet 143 568154 5113367 = true := noMeet_add 30 113 _ _ m3 (by rw [a3, b3]; exact c47)
  have c27 : noMeet 173 127545841 3443737685 = true := noMeet_add 30 143 _ _ m2 (by rw [a2, b2]; exact c37)
  exact noMeet_add 30 173 _ _ m1 (by rw [a1, b1]; exact c27)

/-- Strictness: `u = 85899346039 = 2^34 * 5 + 119` is an **odd** member of `E2` removed in `E3`. -/
theorem witness_in_E2_not_E3 :
    85899346039 % 2 = 1 ∧ ForwardFreeHalving.E2 85899346039 ∧ ¬ E3 85899346039 := by
  have hodd : 85899346039 % 2 = 1 := by decide
  have hdom : GradeDominated 85899346039 := by
    simpa [show 2 ^ 34 * 5 + 119 = 85899346039 by norm_num] using
      odd_family_119_dominated (b := 34) (M := 5) (by decide) (by decide)
  have hE : ForwardOnE.E 85899346039 := by
    refine ⟨by decide, by decide, ?_⟩
    intro t
    by_cases ht : t < 203
    · have h := noMeet_sound 203 _ _ witness_noMeet t ht
      simpa only [← Function.iterate_add_apply] using h
    · have hL : shortcutStep^[t + 2] (4 * 85899346039 - 1) =
          if (t - 203) % 2 = 0 then 1 else 2 := by
        rw [show t + 2 = (t - 203) + 205 by omega, Function.iterate_add_apply,
          witness_lo_hits, iterate_one]
      have hU : shortcutStep^[t + 6] (64 * 85899346039 - 1) =
          if (t - 146) % 2 = 0 then 1 else 2 := by
        rw [show t + 6 = (t - 146) + 152 by omega, Function.iterate_add_apply,
          witness_hi_hits, iterate_one]
      rw [hL, hU]
      split_ifs <;> omega
  have hnf : ¬ ForwardFreeHalving.FreeHalf 85899346039 := by
    rintro ⟨a, m, _, _, heq⟩
    omega
  exact ⟨hodd, ⟨hE, hnf⟩, fun h => h.2 hdom⟩

/-! ## Two-generator full positive-grade ladder collapse (no cap on `D1(c)` / `D2(c)`) -/

/-- The two minimal odd unit-step progressions `C_+ = {2^30 * M + 205}` and `C_- = {2^34 * M + 1001}`. -/
def TwoGen (u : ℕ) : Prop :=
  ∃ M, 1 ≤ M ∧ (u = 2 ^ 30 * M + 205 ∨ u = 2 ^ 34 * M + 1001)

/-- Every `u` whose centre `c ≥ 1` reaches `1` on both arms with both grades `≥ 29`. -/
def GradeCollapsed (u : ℕ) : Prop :=
  ∃ M G1 G2, 1 ≤ M ∧ 29 ≤ G1 ∧ 29 ≤ G2 ∧ HasGradeStep u M G1 G2

/-- `Forward` on the two odd progressions `TwoGen` implies the full positive-grade ladder
`P (1 + 2^G1 * M) ↔ P (1 + 2^G2 * M)` for all `M ≥ 1` and all `G1, G2 ≥ 29`. -/
theorem grade_iff_of_two_generators {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hgen : ∀ u, TwoGen u → P (4 * u - 1) → P (64 * u - 1)) :
    ∀ M G1 G2, 1 ≤ M → 29 ≤ G1 → 29 ≤ G2 →
      (P (1 + 2 ^ G1 * M) ↔ P (1 + 2 ^ G2 * M)) := by
  have hup : ∀ M G, 1 ≤ M → 27 ≤ G → P (1 + 2 ^ G * M) → P (1 + 2 ^ (G + 1) * M) := by
    intro M G hM hG
    have hM' : 1 ≤ 2 ^ (G - 27) * M := Nat.mul_pos (pow_pos (by decide) _) hM
    have hstep := (forward_iff_grade hp (c := 205) (b := 30) (M := 2 ^ (G - 27) * M) (by decide)
      run_205_lo.1 run_205_lo.2 run_205_hi.1 run_205_hi.2 (by decide) (by decide)).mp
      (hgen _ ⟨2 ^ (G - 27) * M, hM', Or.inl rfl⟩)
    have e1 : 2 ^ (30 + 2 - 29 + 2 * 12) * (2 ^ (G - 27) * M) = 2 ^ G * M := by
      rw [show 30 + 2 - 29 + 2 * 12 = 27 by decide, ← mul_assoc, ← pow_add,
        show 27 + (G - 27) = G by omega]
    have e2 : 2 ^ (30 + 6 - 36 + 2 * 14) * (2 ^ (G - 27) * M) = 2 ^ (G + 1) * M := by
      rw [show 30 + 6 - 36 + 2 * 14 = 28 by decide, ← mul_assoc, ← pow_add,
        show 28 + (G - 27) = G + 1 by omega]
    rwa [e1, e2] at hstep
  have hdn : ∀ M G, 1 ≤ M → 29 ≤ G → P (1 + 2 ^ (G + 1) * M) → P (1 + 2 ^ G * M) := by
    intro M G hM hG
    have hM' : 1 ≤ 2 ^ (G - 29) * M := Nat.mul_pos (pow_pos (by decide) _) hM
    have hstep := (forward_iff_grade hp (c := 1001) (b := 34) (M := 2 ^ (G - 29) * M) (by decide)
      run_1001_lo.1 run_1001_lo.2 run_1001_hi.1 run_1001_hi.2 (by decide) (by decide)).mp
      (hgen _ ⟨2 ^ (G - 29) * M, hM', Or.inr rfl⟩)
    have e1 : 2 ^ (34 + 2 - 36 + 2 * 15) * (2 ^ (G - 29) * M) = 2 ^ (G + 1) * M := by
      rw [show 34 + 2 - 36 + 2 * 15 = 30 by decide, ← mul_assoc, ← pow_add,
        show 30 + (G - 29) = G + 1 by omega]
    have e2 : 2 ^ (34 + 6 - 35 + 2 * 12) * (2 ^ (G - 29) * M) = 2 ^ G * M := by
      rw [show 34 + 6 - 35 + 2 * 12 = 29 by decide, ← mul_assoc, ← pow_add,
        show 29 + (G - 29) = G by omega]
    rwa [e1, e2] at hstep
  have hbase : ∀ M G, 1 ≤ M → 29 ≤ G → (P (1 + 2 ^ G * M) ↔ P (1 + 2 ^ 29 * M)) := by
    intro M G hM hG
    obtain ⟨d, rfl⟩ : ∃ d, G = 29 + d := ⟨G - 29, by omega⟩
    clear hG
    induction d with
    | zero => exact Iff.rfl
    | succ d ih =>
      have h1 : P (1 + 2 ^ (29 + (d + 1)) * M) ↔ P (1 + 2 ^ (29 + d) * M) := by
        rw [show 29 + (d + 1) = (29 + d) + 1 by omega]
        exact ⟨hdn M (29 + d) hM (by omega), hup M (29 + d) hM (by omega)⟩
      exact h1.trans ih
  intro M G1 G2 hM hG1 hG2
  exact (hbase M G1 hM hG1).trans (hbase M G2 hM hG2).symm

/-- Collatz is equivalent to `Forward ReachesOne` on `(E3 \ GradeCollapsed) ∪ TwoGen`. -/
theorem collatz_iff_forward_twoGen :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ u, ((E3 u ∧ ¬ GradeCollapsed u) ∨ TwoGen u) →
        ReachesOne (4 * u - 1) → ReachesOne (64 * u - 1) := by
  rw [collatz_iff_forward_on_E3]
  constructor
  · intro h u hu hr
    rcases hu with ⟨hE3, _⟩ | htg
    · exact h u hE3 hr
    · have hfwd := (forward_iff_on_E3 OneFamilyChainEndToEnd.reachesOne_shortcut_invariant).mpr h
      obtain ⟨M, hM, rfl | rfl⟩ := htg
      · exact hfwd _ (by omega) hr
      · exact hfwd _ (by omega) hr
  · intro h u hE3 hr
    by_cases hgc : GradeCollapsed u
    · obtain ⟨M, G1, G2, hM, hG1, hG2, hstep⟩ := hgc
      have hinv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
      have hladder := grade_iff_of_two_generators hinv (fun v hv => h v (Or.inr hv)) M G1 G2 hM hG1 hG2
      exact (forward_iff_of_hasGradeStep hinv hstep).mpr hladder.mp hr
    · exact h u (Or.inl ⟨hE3, hgc⟩) hr

#print axioms forward_iff_on_E3
#print axioms collatz_iff_forward_on_E3
#print axioms odd_family_119_dominated
#print axioms up_family_95_dominated
#print axioms down_family_338_dominated
#print axioms witness_in_E2_not_E3
#print axioms grade_iff_of_two_generators
#print axioms collatz_iff_forward_twoGen

end CollatzConjecture.ForwardGradeLadder
