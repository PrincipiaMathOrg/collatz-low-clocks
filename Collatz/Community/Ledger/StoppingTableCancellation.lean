import Collatz.Ledger.MixedResiduesMore

/-!
# Exact ternary stopping-table cancellation, single-level product, and binary-height identities

Formalizes the algebraic core of the fixed-anchor stopping-table reduction (`n-8c7d7f1cb1`) and
binary-representative identities for Litmus Test 4 (`n-797a1a96b9`):

1. **Odd-unit predecessors & modular invariance:** `M n y` and `F n y` depend only on
   `y % 3 ^ (n + 1)`, while `R n y` depends only on `y % 3 ^ n`.
2. **Single-level normalized product (`M_n(a_n) / P_n`):** Along any genuine odd-unit trajectory,
   `M (i + 1) (a (i + 1)) / P (i + 1) = M i (a i) / P i + altM / P (i + 1)`, `0 < q i < 1`, and
   `M n (a n) / P n = ∏ i ∈ Finset.range n, (1 - q i)⁻¹`.
3. **Criticality & exact inherited-branch cancellation (`B_{l,r}(t)`):** Under `1 < P i` (`0 < i`),
   the stopping maximum never clips on ray vertices, giving the exact expansion
   `B r l k t = ∑ i ∈ Finset.Ico l k, altF r i t / P r (i + 1)`, nonnegativity, monotonicity in `t`
   and `J`, and `M J (a J) / P r J - 1 ≤ D r J`.
4. **Patched-map separation (`53 → 2275`):** Proves `M 1 2275 = 5 / 21`, `F 1 53 = 34 / 21`,
   `F 2 2275 = 1`, and `(2 / 3 : ℝ) * F 2 2275 - F 1 53 = -20 / 21 < 0`, contrasting with
   `0 < B r 0 1 1` along any genuine critical odd-unit transition.
5. **Litmus Test 4 binary-witness identities:** Congruence nesting (`binaryWitness_antitone`),
   realization of exact odd Collatz steps from a binary witness (`realizes_of_binaryWitness`),
   and terminal no-wraparound `a_n < 3^n` on genuine doubled passages (`doubled_passage_terminal_lt_three_pow`).
-/

namespace CollatzConjecture.StoppingTableCancellation

open Function Finset
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-! ## 1. Odd units, admissible gaps, and modular invariance -/

/-- An odd positive integer coprime to 3. -/
def OddUnit (y : ℕ) : Prop := y % 2 = 1 ∧ y % 3 ≠ 0

lemma OddUnit.pos {y : ℕ} (hy : OddUnit y) : 0 < y := by
  unfold OddUnit at hy
  omega

lemma OddUnit.odd {y : ℕ} (hy : OddUnit y) : Odd y := Nat.odd_iff.mpr hy.1

/-- Immediate odd-unit inverse step `(2^e * y - 1) / 3`. -/
def parentPred (y e : ℕ) : ℕ := (2 ^ e * y - 1) / 3

/-- Gap `e ≥ 1` is admissible at `y` when `(2^e * y - 1) / 3` is an integer coprime to 3. -/
def Admissible (y e : ℕ) : Prop :=
  1 ≤ e ∧ (2 ^ e * y - 1) % 3 = 0 ∧ ((2 ^ e * y - 1) / 3) % 3 ≠ 0

lemma two_pow_ge_two {e : ℕ} (he : 1 ≤ e) : 2 ≤ 2 ^ e := by
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he

lemma two_pow_even {e : ℕ} (he : 1 ≤ e) : 2 ∣ 2 ^ e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [pow_succ]
  exact dvd_mul_left 2 _

lemma forward_eq_of_admissible {y e : ℕ} (hy : 0 < y) (ha : Admissible y e) :
    3 * parentPred y e + 1 = 2 ^ e * y := by
  have hge : 1 ≤ 2 ^ e * y := by nlinarith [two_pow_ge_two ha.1]
  have hdiv : (2 ^ e * y - 1) % 3 = 0 := ha.2.1
  have hmul : 3 * parentPred y e = 2 ^ e * y - 1 := by
    dsimp [parentPred]
    omega
  omega

lemma parentPred_oddUnit {y e : ℕ} (hy : 0 < y) (ha : Admissible y e) :
    OddUnit (parentPred y e) := by
  have hfeq := forward_eq_of_admissible hy ha
  have h2 : 2 ∣ 2 ^ e * y := dvd_mul_of_dvd_left (two_pow_even ha.1) y
  have hpar : (3 * parentPred y e + 1) % 2 = 0 := by rw [hfeq]; omega
  refine ⟨by omega, ha.2.2⟩

lemma admissible_of_forward {x y e : ℕ} (hx : OddUnit x) (he : 1 ≤ e)
    (hfeq : 3 * x + 1 = 2 ^ e * y) :
    Admissible y e ∧ parentPred y e = x := by
  have hsub : 2 ^ e * y - 1 = 3 * x := by omega
  have hp : parentPred y e = x := by
    dsimp [parentPred]
    rw [hsub]
    omega
  refine ⟨⟨he, by rw [hsub]; omega, by rw [hsub]; have := hx.2; omega⟩, hp⟩

lemma parentPred_inj {y e₁ e₂ : ℕ} (hy : 0 < y)
    (ha₁ : Admissible y e₁) (ha₂ : Admissible y e₂)
    (heq : parentPred y e₁ = parentPred y e₂) : e₁ = e₂ := by
  have h1 := forward_eq_of_admissible hy ha₁
  have h2 := forward_eq_of_admissible hy ha₂
  rw [heq] at h1
  have hpow : 2 ^ e₁ * y = 2 ^ e₂ * y := h1.symm.trans h2
  have h2eq : 2 ^ e₁ = 2 ^ e₂ := Nat.eq_of_mul_eq_mul_right hy hpow
  exact Nat.pow_right_injective (by norm_num : 1 < 2) h2eq

private lemma two_pow_six_mul_mod_nine (m : ℕ) : 2 ^ (6 * m) % 9 = 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 6 * (m + 1) = 6 * m + 6 by omega, pow_add, Nat.mul_mod, ih]
    norm_num

lemma admissible_exists_ne {y : ℕ} (hy : y % 3 ≠ 0) (e0 : ℕ) :
    ∃ f, Admissible y f ∧ f ≠ e0 := by
  have hpow (r : ℕ) : 2 ^ (6 * (e0 + 1) + r) % 9 = 2 ^ r % 9 := by
    rw [pow_add, Nat.mul_mod, two_pow_six_mul_mod_nine, one_mul, Nat.mod_mod]
  have make (r : ℕ) (hr1 : 1 ≤ r)
      (hmod : (2 ^ r % 9 * (y % 9)) % 9 = 4 ∨ (2 ^ r % 9 * (y % 9)) % 9 = 7) :
      ∃ f, Admissible y f ∧ f ≠ e0 := by
    let f := 6 * (e0 + 1) + r
    have hmul9 : (2 ^ f * y) % 9 = (2 ^ r % 9 * (y % 9)) % 9 := by
      rw [Nat.mul_mod, hpow r, ← Nat.mul_mod]
    have hpos : 1 ≤ 2 ^ f * y := by
      have hypos : 1 ≤ y := by omega
      nlinarith [two_pow_ge_two (e := f) (by omega)]
    refine ⟨f, ⟨by omega, ?_, ?_⟩, by omega⟩ <;> omega
  have hy9 : y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 4 ∨ y % 9 = 5 ∨ y % 9 = 7 ∨ y % 9 = 8 := by
    omega
  rcases hy9 with h | h | h | h | h | h
  · exact make 2 (by omega) (by rw [h]; norm_num)
  · exact make 1 (by omega) (by rw [h]; norm_num)
  · exact make 2 (by omega) (by rw [h]; norm_num)
  · exact make 3 (by omega) (by rw [h]; norm_num)
  · exact make 4 (by omega) (by rw [h]; norm_num)
  · exact make 1 (by omega) (by rw [h]; norm_num)

lemma admissible_modEq {y₁ y₂ e : ℕ} (hmod : y₁ % 9 = y₂ % 9) :
    Admissible y₁ e ↔ Admissible y₂ e := by
  have h1 : (2 ^ e * y₁) % 9 = (2 ^ e * y₂) % 9 := by
    rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
  constructor <;> rintro ⟨he, hm3, hn3⟩ <;> refine ⟨he, ?_, ?_⟩ <;> omega

lemma mod_three_mul_modEq {y₁ y₂ M : ℕ} (_hM : 0 < M)
    (hmod : y₁ % (3 * M) = y₂ % (3 * M)) : y₁ % 3 = y₂ % 3 := by
  have hd : 3 ∣ 3 * M := dvd_mul_right 3 M
  rw [← Nat.mod_mod_of_dvd y₁ hd, hmod, Nat.mod_mod_of_dvd y₂ hd]

lemma mod_nine_of_mod_three_pow {y₁ y₂ n : ℕ} (hn : 1 ≤ n)
    (hmod : y₁ % 3 ^ (n + 1) = y₂ % 3 ^ (n + 1)) : y₁ % 9 = y₂ % 9 := by
  have hd : 9 ∣ 3 ^ (n + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 1 + 1 = 2 + k by omega, pow_add]
    exact ⟨3 ^ k, by norm_num⟩
  rw [← Nat.mod_mod_of_dvd y₁ hd, hmod, Nat.mod_mod_of_dvd y₂ hd]

private lemma div_three_mod_eq (a M : ℕ) (hM : 0 < M) :
    (a / 3) % M = (a % (3 * M)) / 3 := by
  let q := a / (3 * M)
  let r := a % (3 * M)
  have hr : r < 3 * M := Nat.mod_lt a (by omega)
  have hdecomp : a = 3 * (M * q) + r := by
    have h := Nat.div_add_mod a (3 * M)
    dsimp [q, r]; linarith
  have hdiv3 : a / 3 = M * q + r / 3 := by
    rw [hdecomp, Nat.mul_add_div (by norm_num : 0 < 3)]
  have hr3 : r / 3 < M := Nat.div_lt_of_lt_mul (by linarith)
  rw [hdiv3, Nat.mul_add_mod, Nat.mod_eq_of_lt hr3]

lemma parentPred_modEq {y₁ y₂ e M : ℕ} (hM : 0 < M) (he : 1 ≤ e)
    (hy₁ : y₁ % 3 ≠ 0) (_hdiv : (2 ^ e * y₁ - 1) % 3 = 0)
    (hmod : y₁ % (3 * M) = y₂ % (3 * M)) :
    parentPred y₁ e % M = parentPred y₂ e % M := by
  have hy3 : y₁ % 3 = y₂ % 3 := mod_three_mul_modEq hM hmod
  let x₁ := 2 ^ e * y₁
  let x₂ := 2 ^ e * y₂
  have hp1 : 1 ≤ x₁ := by dsimp [x₁]; nlinarith [two_pow_ge_two he, show 1 ≤ y₁ by omega]
  have hp2 : 1 ≤ x₂ := by dsimp [x₂]; nlinarith [two_pow_ge_two he, show 1 ≤ y₂ by omega]
  have hmul : x₁ % (3 * M) = x₂ % (3 * M) := by
    dsimp [x₁, x₂]; rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
  have hsub : (x₁ - 1) % (3 * M) = (x₂ - 1) % (3 * M) := by
    have ha := Nat.div_add_mod x₁ (3 * M)
    have hb := Nat.div_add_mod x₂ (3 * M)
    by_cases h0 : x₁ % (3 * M) = 0
    · have h0' : x₂ % (3 * M) = 0 := hmul.symm.trans h0
      have ha0 : 3 * M * (x₁ / (3 * M)) = x₁ := by linarith
      have hb0 : 3 * M * (x₂ / (3 * M)) = x₂ := by linarith
      have hq1 : 1 ≤ x₁ / (3 * M) := by
        rcases Nat.eq_zero_or_pos (x₁ / (3 * M)) with hq0 | hqpos
        · rw [hq0, mul_zero] at ha0; omega
        · exact hqpos
      have hq2 : 1 ≤ x₂ / (3 * M) := by
        rcases Nat.eq_zero_or_pos (x₂ / (3 * M)) with hq0 | hqpos
        · rw [hq0, mul_zero] at hb0; omega
        · exact hqpos
      have heq1' : 3 * M * (x₁ / (3 * M) - 1) + (3 * M - 1) + 1 = x₁ := by
        conv_rhs => rw [← ha0, ← Nat.sub_add_cancel hq1, mul_add, mul_one]
        omega
      have heq2' : 3 * M * (x₂ / (3 * M) - 1) + (3 * M - 1) + 1 = x₂ := by
        conv_rhs => rw [← hb0, ← Nat.sub_add_cancel hq2, mul_add, mul_one]
        omega
      have heq1 : x₁ - 1 = 3 * M * (x₁ / (3 * M) - 1) + (3 * M - 1) := by omega
      have heq2 : x₂ - 1 = 3 * M * (x₂ / (3 * M) - 1) + (3 * M - 1) := by omega
      rw [heq1, heq2, Nat.mul_add_mod, Nat.mul_add_mod]
    · have h0' : x₂ % (3 * M) ≠ 0 := by rw [← hmul]; exact h0
      have heq1 : x₁ - 1 = 3 * M * (x₁ / (3 * M)) + (x₁ % (3 * M) - 1) := by omega
      have heq2 : x₂ - 1 = 3 * M * (x₂ / (3 * M)) + (x₂ % (3 * M) - 1) := by omega
      rw [heq1, heq2, Nat.mul_add_mod, Nat.mul_add_mod, hmul]
  dsimp [parentPred]
  change (x₁ - 1) / 3 % M = (x₂ - 1) / 3 % M
  rw [div_three_mod_eq _ M hM, hsub, ← div_three_mod_eq _ M hM]

/-! ## 2. Exact level (`M`, `R`) and stopping (`F`) tables -/

/-- Single-level unit-leaf inverse weight `M_n(y)` (zero if `3 ∣ y`). -/
noncomputable def M : ℕ → ℕ → ℝ
  | 0, y => if y % 3 ≠ 0 then 1 else 0
  | n + 1, y =>
      if y % 3 ≠ 0 then
        ∑' e : ℕ, if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * M n (parentPred y e) else 0
      else 0

/-- Optimal unit-leaf stopping table `F_n(y)` (zero if `3 ∣ y`). -/
noncomputable def F : ℕ → ℕ → ℝ
  | 0, y => if y % 3 ≠ 0 then 1 else 0
  | n + 1, y =>
      if y % 3 ≠ 0 then
        max 1
          (∑' e : ℕ, if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F n (parentPred y e) else 0)
      else 0

/-- Unrestricted odd-leaf inverse weight `R_n(y)` (allowing outermost leaves divisible by 3). -/
noncomputable def R : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, y =>
      if y % 3 ≠ 0 then
        ∑' e : ℕ,
          if 1 ≤ e ∧ (2 ^ e * y - 1) % 3 = 0 then
            (3 : ℝ) * (1 / 2 : ℝ) ^ e * R n (parentPred y e)
          else 0
      else 0

private lemma summable_half_pow : Summable (fun e : ℕ => (1 / 2 : ℝ) ^ e) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma tsum_half_pow_ge_one :
    (∑' e : ℕ, if 1 ≤ e then (3 : ℝ) * (1 / 2 : ℝ) ^ e else 0) = 3 := by
  have hsum : (∑' e : ℕ, (1 / 2 : ℝ) ^ e) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsplit :
      (∑' e : ℕ, (1 / 2 : ℝ) ^ e) =
        (1 / 2 : ℝ) ^ 0 + ∑' e : ℕ, (1 / 2 : ℝ) ^ (e + 1) :=
    summable_half_pow.tsum_eq_zero_add
  have hge1 :
      (∑' e : ℕ, if 1 ≤ e then (1 / 2 : ℝ) ^ e else 0) =
        ∑' e : ℕ, (1 / 2 : ℝ) ^ (e + 1) := by
    have hs : Summable (fun e : ℕ => if 1 ≤ e then (1 / 2 : ℝ) ^ e else 0) :=
      Summable.of_nonneg_of_le (fun e => by split_ifs <;> positivity)
        (fun e => by split_ifs <;> [exact le_rfl; positivity]) summable_half_pow
    rw [hs.tsum_eq_zero_add]
    simp
  have h1 : (∑' e : ℕ, if 1 ≤ e then (1 / 2 : ℝ) ^ e else 0) = 1 := by
    rw [hge1]; linarith [hsum, hsplit]
  have hmul :
      (∑' e : ℕ, if 1 ≤ e then (3 : ℝ) * (1 / 2 : ℝ) ^ e else 0) =
        3 * ∑' e : ℕ, if 1 ≤ e then (1 / 2 : ℝ) ^ e else 0 := by
    rw [← tsum_mul_left]
    congr 1; ext e; split_ifs <;> ring
  rw [hmul, h1]; ring

lemma F_nonneg_and_le (n y : ℕ) : 0 ≤ F n y ∧ F n y ≤ (3 : ℝ) ^ n := by
  induction n generalizing y with
  | zero =>
    dsimp [F]
    split_ifs <;> constructor <;> norm_num
  | succ n ih =>
    by_cases hy : y % 3 ≠ 0
    · dsimp [F]
      rw [ite_eq_left hy]
      have hs : Summable (fun e : ℕ =>
          if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F n (parentPred y e) else 0) := by
        refine Summable.of_nonneg_of_le ?_ ?_ (summable_half_pow.mul_left ((3 : ℝ) * (3 : ℝ) ^ n))
        · intro e; split_ifs
          · exact mul_nonneg (by positivity) (ih _).1
          · exact le_rfl
        · intro e; split_ifs
          · have hb := (ih (parentPred y e)).2
            have hb0 := (ih (parentPred y e)).1
            nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e by positivity]
          · positivity
      have hs_bound :
          Summable (fun e : ℕ => if 1 ≤ e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * (3 : ℝ) ^ n else 0) := by
        refine Summable.of_nonneg_of_le (fun e => by split_ifs <;> positivity)
          (fun e => by split_ifs <;> [exact le_of_eq (by ring); positivity])
          (summable_half_pow.mul_left ((3 : ℝ) * (3 : ℝ) ^ n))
      have htsum_le :
          (∑' e : ℕ,
            if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F n (parentPred y e) else 0) ≤
            (3 : ℝ) ^ (n + 1) := by
        calc
          _ ≤ ∑' e : ℕ, if 1 ≤ e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * (3 : ℝ) ^ n else 0 := by
            refine hs.tsum_le_tsum (fun e => ?_) hs_bound
            split_ifs with ha h1
            · exact mul_le_mul_of_nonneg_left (ih _).2 (by positivity)
            · exact (h1 ha.1).elim
            · positivity
            · exact le_rfl
          _ = (∑' e : ℕ, if 1 ≤ e then (3 : ℝ) * (1 / 2 : ℝ) ^ e else 0) * (3 : ℝ) ^ n := by
            rw [← tsum_mul_right]
            congr 1; ext e; split_ifs <;> ring
          _ = (3 : ℝ) ^ (n + 1) := by
            rw [tsum_half_pow_ge_one, pow_succ']
      constructor
      · exact le_trans (by norm_num) (le_max_left _ _)
      · have h13 : (1 : ℝ) ≤ (3 : ℝ) ^ (n + 1) := by
          exact_mod_cast Nat.one_le_pow (n + 1) 3 (by norm_num)
        exact max_le h13 htsum_le
    · dsimp [F]
      rw [ite_eq_right hy]
      exact ⟨le_rfl, by positivity⟩

lemma F_nonneg (n y : ℕ) : 0 ≤ F n y := (F_nonneg_and_le n y).1
lemma F_le_three_pow (n y : ℕ) : F n y ≤ (3 : ℝ) ^ n := (F_nonneg_and_le n y).2

lemma one_le_F {n y : ℕ} (hy : y % 3 ≠ 0) : 1 ≤ F n y := by
  cases n with
  | zero => simp [F, hy]
  | succ n => simp [F, hy]

lemma F_summable (n y : ℕ) :
    Summable (fun e : ℕ =>
      if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F n (parentPred y e) else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_half_pow.mul_left ((3 : ℝ) * (3 : ℝ) ^ n))
  · intro e; split_ifs
    · exact mul_nonneg (by positivity) (F_nonneg n _)
    · exact le_rfl
  · intro e; split_ifs
    · have hb := F_le_three_pow n (parentPred y e)
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e by positivity]
    · positivity

lemma M_nonneg_and_le_F (n y : ℕ) : 0 ≤ M n y ∧ M n y ≤ F n y := by
  induction n generalizing y with
  | zero =>
    dsimp [M, F]
    split_ifs <;> constructor <;> norm_num
  | succ n ih =>
    by_cases hy : y % 3 ≠ 0
    · dsimp [M, F]
      rw [ite_eq_left hy, ite_eq_left hy]
      have hsM : Summable (fun e : ℕ =>
          if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * M n (parentPred y e) else 0) := by
        refine Summable.of_nonneg_of_le ?_ ?_ (F_summable n y)
        · intro e; split_ifs
          · exact mul_nonneg (by positivity) (ih _).1
          · exact le_rfl
        · intro e; split_ifs
          · exact mul_le_mul_of_nonneg_left (ih _).2 (by positivity)
          · exact le_rfl
      constructor
      · exact tsum_nonneg fun e => by
          split_ifs
          · exact mul_nonneg (by positivity) (ih _).1
          · exact le_rfl
      · refine le_trans ?_ (le_max_right _ _)
        refine hsM.tsum_le_tsum (fun e => ?_) (F_summable n y)
        split_ifs
        · exact mul_le_mul_of_nonneg_left (ih _).2 (by positivity)
        · exact le_rfl
    · dsimp [M, F]
      rw [ite_eq_right hy, ite_eq_right hy]
      exact ⟨le_rfl, le_rfl⟩

lemma M_nonneg (n y : ℕ) : 0 ≤ M n y := (M_nonneg_and_le_F n y).1
lemma M_le_F (n y : ℕ) : M n y ≤ F n y := (M_nonneg_and_le_F n y).2
lemma M_le_three_pow (n y : ℕ) : M n y ≤ (3 : ℝ) ^ n := (M_le_F n y).trans (F_le_three_pow n y)

lemma M_summable (n y : ℕ) :
    Summable (fun e : ℕ =>
      if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * M n (parentPred y e) else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (F_summable n y)
  · intro e; split_ifs
    · exact mul_nonneg (by positivity) (M_nonneg n _)
    · exact le_rfl
  · intro e; split_ifs
    · exact mul_le_mul_of_nonneg_left (M_le_F n _) (by positivity)
    · exact le_rfl

lemma M_pos {n y : ℕ} (hy : y % 3 ≠ 0) : 0 < M n y := by
  induction n generalizing y with
  | zero => simp [M, hy]
  | succ n ih =>
    dsimp [M]
    rw [ite_eq_left hy]
    obtain ⟨f, hf, _⟩ := admissible_exists_ne hy 0
    have hterm : 0 < (if Admissible y f then (3 : ℝ) * (1 / 2 : ℝ) ^ f * M n (parentPred y f) else 0) := by
      rw [ite_eq_left hf]
      exact mul_pos (by positivity) (ih hf.2.2)
    have hle := (M_summable n y).le_tsum f fun e _ => by
      split_ifs
      · exact mul_nonneg (by positivity) (M_nonneg n _)
      · exact le_rfl
    exact lt_of_lt_of_le hterm hle

lemma R_nonneg_and_le (n y : ℕ) : 0 ≤ R n y ∧ R n y ≤ (3 : ℝ) ^ n := by
  induction n generalizing y with
  | zero => simp [R]
  | succ n ih =>
    by_cases hy : y % 3 ≠ 0
    · dsimp [R]
      rw [ite_eq_left hy]
      have hs : Summable (fun e : ℕ =>
          if 1 ≤ e ∧ (2 ^ e * y - 1) % 3 = 0 then
            (3 : ℝ) * (1 / 2 : ℝ) ^ e * R n (parentPred y e)
          else 0) := by
        refine Summable.of_nonneg_of_le ?_ ?_ (summable_half_pow.mul_left ((3 : ℝ) * (3 : ℝ) ^ n))
        · intro e; split_ifs
          · exact mul_nonneg (by positivity) (ih _).1
          · exact le_rfl
        · intro e; split_ifs
          · have hb := (ih (parentPred y e)).2
            nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e by positivity]
          · positivity
      have hs_bound :
          Summable (fun e : ℕ => if 1 ≤ e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * (3 : ℝ) ^ n else 0) :=
        Summable.of_nonneg_of_le (fun e => by split_ifs <;> positivity)
          (fun e => by split_ifs <;> [exact le_of_eq (by ring); positivity])
          (summable_half_pow.mul_left ((3 : ℝ) * (3 : ℝ) ^ n))
      constructor
      · exact tsum_nonneg fun e => by
          split_ifs
          · exact mul_nonneg (by positivity) (ih _).1
          · exact le_rfl
      · calc
          _ ≤ ∑' e : ℕ, if 1 ≤ e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * (3 : ℝ) ^ n else 0 := by
            refine hs.tsum_le_tsum (fun e => ?_) hs_bound
            split_ifs with hc h1
            · exact mul_le_mul_of_nonneg_left (ih _).2 (by positivity)
            · exact (h1 hc.1).elim
            · positivity
            · exact le_rfl
          _ = (∑' e : ℕ, if 1 ≤ e then (3 : ℝ) * (1 / 2 : ℝ) ^ e else 0) * (3 : ℝ) ^ n := by
            rw [← tsum_mul_right]
            congr 1; ext e; split_ifs <;> ring
          _ = (3 : ℝ) ^ (n + 1) := by
            rw [tsum_half_pow_ge_one, pow_succ']
    · dsimp [R]
      rw [ite_eq_right hy]
      exact ⟨le_rfl, by positivity⟩

lemma R_summable (n y : ℕ) :
    Summable (fun e : ℕ =>
      if 1 ≤ e ∧ (2 ^ e * y - 1) % 3 = 0 then
        (3 : ℝ) * (1 / 2 : ℝ) ^ e * R n (parentPred y e)
      else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_half_pow.mul_left ((3 : ℝ) * (3 : ℝ) ^ n))
  · intro e; split_ifs
    · exact mul_nonneg (by positivity) (R_nonneg_and_le n _).1
    · exact le_rfl
  · intro e; split_ifs
    · have hb := (R_nonneg_and_le n (parentPred y e)).2
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e by positivity]
    · positivity

lemma M_le_R (n y : ℕ) : M n y ≤ R n y := by
  induction n generalizing y with
  | zero =>
    dsimp [M, R]
    split_ifs <;> norm_num
  | succ n ih =>
    by_cases hy : y % 3 ≠ 0
    · dsimp [M, R]
      rw [ite_eq_left hy, ite_eq_left hy]
      refine (M_summable n y).tsum_le_tsum (fun e => ?_) (R_summable n y)
      split_ifs with ha hc
      · exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
      · exact (hc ⟨ha.1, ha.2.1⟩).elim
      · exact mul_nonneg (by positivity) (R_nonneg_and_le n _).1
      · exact le_rfl
    · dsimp [M, R]
      rw [ite_eq_right hy, ite_eq_right hy]

lemma F_mono_depth (n y : ℕ) : F n y ≤ F (n + 1) y := by
  induction n generalizing y with
  | zero =>
    by_cases hy : y % 3 ≠ 0
    · dsimp only [F]
      rw [ite_eq_left hy, ite_eq_left hy]
      exact le_max_left _ _
    · dsimp only [F]
      rw [ite_eq_right hy, ite_eq_right hy]
  | succ n ih =>
    by_cases hy : y % 3 ≠ 0
    · have hsum :
          (∑' e : ℕ, if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F n (parentPred y e) else 0) ≤
            ∑' e : ℕ, if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F (n + 1) (parentPred y e) else 0 := by
        refine (F_summable n y).tsum_le_tsum (fun e => ?_) (F_summable (n + 1) y)
        split_ifs
        · exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
        · exact le_rfl
      have hL : F (n + 1) y = max 1 (∑' e : ℕ,
          if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F n (parentPred y e) else 0) := by
        dsimp only [F]; rw [ite_eq_left hy]
      have hR : F (n + 2) y = max 1 (∑' e : ℕ,
          if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F (n + 1) (parentPred y e) else 0) := by
        change F (n + 1 + 1) y = _
        dsimp only [F]; rw [ite_eq_left hy]
      rw [hL, hR]
      exact max_le (le_max_left _ _) (hsum.trans (le_max_right _ _))
    · have hL : F (n + 1) y = 0 := by dsimp only [F]; rw [ite_eq_right hy]
      have hR : F (n + 2) y = 0 := by
        change F (n + 1 + 1) y = 0
        dsimp only [F]; rw [ite_eq_right hy]
      rw [hL, hR]

lemma F_mono_le {m n : ℕ} (hmn : m ≤ n) (y : ℕ) : F m y ≤ F n y := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (F_mono_depth k y)

/-! ### Modular invariance of M, F, R -/

lemma M_modEq (n : ℕ) : ∀ {y₁ y₂ : ℕ}, y₁ % 3 ^ (n + 1) = y₂ % 3 ^ (n + 1) → M n y₁ = M n y₂ := by
  induction n with
  | zero =>
    intro y₁ y₂ hmod
    have h3 : y₁ % 3 = y₂ % 3 := by simpa using hmod
    simp [M, h3]
  | succ n ih =>
    intro y₁ y₂ hmod
    have hpow_pos : 0 < 3 ^ (n + 1) := pow_pos (by norm_num) (n + 1)
    have hmod' : y₁ % (3 * 3 ^ (n + 1)) = y₂ % (3 * 3 ^ (n + 1)) := by
      simpa [pow_succ'] using hmod
    have hy3 : y₁ % 3 = y₂ % 3 := mod_three_mul_modEq hpow_pos hmod'
    have hy9 : y₁ % 9 = y₂ % 9 := mod_nine_of_mod_three_pow (by omega) hmod
    dsimp [M]
    by_cases hy : y₁ % 3 ≠ 0
    · have hy2 : y₂ % 3 ≠ 0 := by rw [← hy3]; exact hy
      rw [ite_eq_left hy, ite_eq_left hy2]
      congr 1; ext e
      by_cases ha₁ : Admissible y₁ e
      · have ha₂ : Admissible y₂ e := (admissible_modEq hy9).mp ha₁
        rw [ite_eq_left ha₁, ite_eq_left ha₂]
        have hpmod : parentPred y₁ e % 3 ^ (n + 1) = parentPred y₂ e % 3 ^ (n + 1) :=
          parentPred_modEq hpow_pos ha₁.1 hy ha₁.2.1 hmod'
        rw [ih hpmod]
      · have ha₂ : ¬ Admissible y₂ e := fun h => ha₁ ((admissible_modEq hy9).mpr h)
        rw [ite_eq_right ha₁, ite_eq_right ha₂]
    · have hy2 : ¬ y₂ % 3 ≠ 0 := by rw [← hy3]; exact hy
      rw [ite_eq_right hy, ite_eq_right hy2]

lemma F_modEq (n : ℕ) : ∀ {y₁ y₂ : ℕ}, y₁ % 3 ^ (n + 1) = y₂ % 3 ^ (n + 1) → F n y₁ = F n y₂ := by
  induction n with
  | zero =>
    intro y₁ y₂ hmod
    have h3 : y₁ % 3 = y₂ % 3 := by simpa using hmod
    simp [F, h3]
  | succ n ih =>
    intro y₁ y₂ hmod
    have hpow_pos : 0 < 3 ^ (n + 1) := pow_pos (by norm_num) (n + 1)
    have hmod' : y₁ % (3 * 3 ^ (n + 1)) = y₂ % (3 * 3 ^ (n + 1)) := by
      simpa [pow_succ'] using hmod
    have hy3 : y₁ % 3 = y₂ % 3 := mod_three_mul_modEq hpow_pos hmod'
    have hy9 : y₁ % 9 = y₂ % 9 := mod_nine_of_mod_three_pow (by omega) hmod
    dsimp [F]
    by_cases hy : y₁ % 3 ≠ 0
    · have hy2 : y₂ % 3 ≠ 0 := by rw [← hy3]; exact hy
      rw [ite_eq_left hy, ite_eq_left hy2]
      congr 2; ext e
      by_cases ha₁ : Admissible y₁ e
      · have ha₂ : Admissible y₂ e := (admissible_modEq hy9).mp ha₁
        rw [ite_eq_left ha₁, ite_eq_left ha₂]
        have hpmod : parentPred y₁ e % 3 ^ (n + 1) = parentPred y₂ e % 3 ^ (n + 1) :=
          parentPred_modEq hpow_pos ha₁.1 hy ha₁.2.1 hmod'
        rw [ih hpmod]
      · have ha₂ : ¬ Admissible y₂ e := fun h => ha₁ ((admissible_modEq hy9).mpr h)
        rw [ite_eq_right ha₁, ite_eq_right ha₂]
    · have hy2 : ¬ y₂ % 3 ≠ 0 := by rw [← hy3]; exact hy
      rw [ite_eq_right hy, ite_eq_right hy2]

lemma R_modEq (n : ℕ) : ∀ {y₁ y₂ : ℕ}, y₁ % 3 ^ n = y₂ % 3 ^ n → R n y₁ = R n y₂ := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro y₁ y₂ hmod
    have hpow_pos : 0 < 3 ^ n := pow_pos (by norm_num) n
    have hmod' : y₁ % (3 * 3 ^ n) = y₂ % (3 * 3 ^ n) := by simpa [pow_succ'] using hmod
    have hy3 : y₁ % 3 = y₂ % 3 := mod_three_mul_modEq hpow_pos hmod'
    dsimp [R]
    by_cases hy : y₁ % 3 ≠ 0
    · have hy2 : y₂ % 3 ≠ 0 := by rw [← hy3]; exact hy
      rw [ite_eq_left hy, ite_eq_left hy2]
      congr 1; ext e
      have hmul3 : (2 ^ e * y₁) % 3 = (2 ^ e * y₂) % 3 := by
        rw [Nat.mul_mod, hy3, ← Nat.mul_mod]
      have hy1p : 1 ≤ y₁ := by omega
      have hy2p : 1 ≤ y₂ := by omega
      by_cases hc₁ : 1 ≤ e ∧ (2 ^ e * y₁ - 1) % 3 = 0
      · have hp1 : 1 ≤ 2 ^ e * y₁ := by nlinarith [two_pow_ge_two hc₁.1]
        have hp2 : 1 ≤ 2 ^ e * y₂ := by nlinarith [two_pow_ge_two hc₁.1]
        have hc₂ : 1 ≤ e ∧ (2 ^ e * y₂ - 1) % 3 = 0 := ⟨hc₁.1, by omega⟩
        rw [ite_eq_left hc₁, ite_eq_left hc₂]
        have hpmod : parentPred y₁ e % 3 ^ n = parentPred y₂ e % 3 ^ n :=
          parentPred_modEq hpow_pos hc₁.1 hy hc₁.2 hmod'
        rw [ih hpmod]
      · have hc₂ : ¬ (1 ≤ e ∧ (2 ^ e * y₂ - 1) % 3 = 0) := by
          rintro ⟨he, hm⟩
          have hp1 : 1 ≤ 2 ^ e * y₁ := by nlinarith [two_pow_ge_two he]
          have hp2 : 1 ≤ 2 ^ e * y₂ := by nlinarith [two_pow_ge_two he]
          exact hc₁ ⟨he, by omega⟩
        rw [ite_eq_right hc₁, ite_eq_right hc₂]
    · have hy2 : ¬ y₂ % 3 ≠ 0 := by rw [← hy3]; exact hy
      rw [ite_eq_right hy, ite_eq_right hy2]

/-! ## 3. Genuine odd-unit trajectories, single-level product, and stopping cancellation -/

/-- A genuine forward odd-unit Collatz trajectory `(a_i)` with valuations `(e_i)`. -/
structure OddUnitRay where
  a : ℕ → ℕ
  e : ℕ → ℕ
  unit0 : OddUnit (a 0)
  step : ∀ i, 1 ≤ e i ∧ 3 * a i + 1 = 2 ^ e i * a (i + 1) ∧ OddUnit (a (i + 1))

lemma OddUnitRay.unit (r : OddUnitRay) (i : ℕ) : OddUnit (r.a i) := by
  cases i with
  | zero => exact r.unit0
  | succ i => exact (r.step i).2.2

lemma OddUnitRay.collatz_step (r : OddUnitRay) (i : ℕ) :
    collatzStep^[r.e i + 1] (r.a i) = r.a (i + 1) :=
  iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr (r.unit i).odd) (r.step i).2.1

/-- Cumulative valuation `H_i = ∑_{j < i} e_j`. -/
def H (r : OddUnitRay) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, r.e j

lemma H_zero (r : OddUnitRay) : H r 0 = 0 := by simp [H]
lemma H_succ (r : OddUnitRay) (i : ℕ) : H r (i + 1) = H r i + r.e i := Finset.sum_range_succ _ i

lemma le_H (r : OddUnitRay) (i : ℕ) : i ≤ H r i := by
  induction i with
  | zero => simp [H_zero]
  | succ i ih => rw [H_succ]; have := (r.step i).1; omega

/-- Trajectory slope `P_i = 3^i * 2^{-H_i}`. -/
noncomputable def P (r : OddUnitRay) (i : ℕ) : ℝ := (3 : ℝ) ^ i * (1 / 2 : ℝ) ^ (H r i)

lemma P_zero (r : OddUnitRay) : P r 0 = 1 := by simp [P, H_zero]

lemma P_succ (r : OddUnitRay) (i : ℕ) :
    P r (i + 1) = P r i * ((3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i)) := by
  simp only [P, H_succ, pow_succ, pow_add]
  ring

lemma P_pos (r : OddUnitRay) (i : ℕ) : 0 < P r i := by dsimp [P]; positivity

private lemma tsum_split_single (f : ℕ → ℝ) (a : ℕ) (hnonneg : ∀ e, 0 ≤ f e) (hs : Summable f) :
    (∑' e : ℕ, f e) = f a + ∑' e : ℕ, if e ≠ a then f e else 0 := by
  have h1 : Summable (fun e : ℕ => if e = a then f a else 0) :=
    (hasSum_ite_eq a (f a)).summable
  have h1eq : (∑' e : ℕ, if e = a then f a else 0) = f a := (hasSum_ite_eq a (f a)).tsum_eq
  have h2 : Summable (fun e : ℕ => if e ≠ a then f e else 0) :=
    Summable.of_nonneg_of_le (fun e => by split_ifs <;> [exact hnonneg e; exact le_rfl])
      (fun e => by split_ifs <;> [exact le_rfl; exact hnonneg e]) hs
  have hpt : f = fun e => (if e = a then f a else 0) + (if e ≠ a then f e else 0) := by
    ext e; by_cases h : e = a <;> simp [h]
  conv_lhs => rw [hpt]
  rw [h1.tsum_add h2, h1eq]

private lemma alt_summable (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x) (y e0 : ℕ)
    (hs : Summable (fun e : ℕ =>
      if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * w (parentPred y e) else 0)) :
    Summable (fun e : ℕ =>
      if Admissible y e ∧ e ≠ e0 then (3 : ℝ) * (1 / 2 : ℝ) ^ e * w (parentPred y e) else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro g
    by_cases hg : Admissible y g ∧ g ≠ e0
    · rw [ite_eq_left hg]; exact mul_nonneg (by positivity) (hw _)
    · rw [ite_eq_right hg]
  · intro g
    by_cases hg : Admissible y g ∧ g ≠ e0
    · rw [ite_eq_left hg, ite_eq_left hg.1]
    · rw [ite_eq_right hg]
      split_ifs
      · exact mul_nonneg (by positivity) (hw _)
      · exact le_rfl

/-- Alternative level-`d` mass entering `a (i + 1)` with final gap different from `e i`. -/
noncomputable def altM (r : OddUnitRay) (i d : ℕ) : ℝ :=
  ∑' f : ℕ,
    if Admissible (r.a (i + 1)) f ∧ f ≠ r.e i then
      (3 : ℝ) * (1 / 2 : ℝ) ^ f * M d (parentPred (r.a (i + 1)) f)
    else 0

lemma altM_pos (r : OddUnitRay) (i d : ℕ) : 0 < altM r i d := by
  obtain ⟨f, hf, hne⟩ := admissible_exists_ne (r.unit (i + 1)).2 (r.e i)
  have hs := alt_summable (M d) (M_nonneg d) (r.a (i + 1)) (r.e i) (M_summable d (r.a (i + 1)))
  have hterm :
      0 < (if Admissible (r.a (i + 1)) f ∧ f ≠ r.e i then
        (3 : ℝ) * (1 / 2 : ℝ) ^ f * M d (parentPred (r.a (i + 1)) f) else 0) := by
    rw [ite_eq_left ⟨hf, hne⟩]
    exact mul_pos (by positivity) (M_pos hf.2.2)
  have hle := hs.le_tsum f fun g _ => by
    split_ifs
    · exact mul_nonneg (by positivity) (M_nonneg d _)
    · exact le_rfl
  exact lt_of_lt_of_le hterm hle

lemma M_ray_step_eq (r : OddUnitRay) (i d : ℕ) :
    M (d + 1) (r.a (i + 1)) =
      (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * M d (r.a i) + altM r i d := by
  have hy := (r.unit (i + 1)).2
  obtain ⟨ha, hp⟩ := admissible_of_forward (r.unit i) (r.step i).1 (r.step i).2.1
  dsimp [M]
  rw [ite_eq_left hy]
  have hsplit := tsum_split_single
    (fun e => if Admissible (r.a (i + 1)) e then
      (3 : ℝ) * (1 / 2 : ℝ) ^ e * M d (parentPred (r.a (i + 1)) e) else 0)
    (r.e i)
    (fun e => by split_ifs <;> [exact mul_nonneg (by positivity) (M_nonneg d _); exact le_rfl])
    (M_summable d (r.a (i + 1)))
  rw [hsplit, ite_eq_left ha, hp]
  congr 1
  dsimp [altM]
  congr 1; ext f
  by_cases hf : f = r.e i <;> by_cases hadm : Admissible (r.a (i + 1)) f <;> simp [hf, hadm]

theorem M_div_P_succ (r : OddUnitRay) (i : ℕ) :
    M (i + 1) (r.a (i + 1)) / P r (i + 1) =
      M i (r.a i) / P r i + altM r i i / P r (i + 1) := by
  rw [M_ray_step_eq r i i, add_div, P_succ r i]
  have hP : P r i ≠ 0 := (P_pos r i).ne'
  have hc : (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) ≠ 0 := by positivity
  congr 1
  field_simp

theorem M_div_P_strictMono (r : OddUnitRay) (i : ℕ) :
    M i (r.a i) / P r i < M (i + 1) (r.a (i + 1)) / P r (i + 1) := by
  rw [M_div_P_succ]
  linarith [div_pos (altM_pos r i i) (P_pos r (i + 1))]

/-- Fraction `q_i` of level-`(i+1)` inverse mass at `a (i + 1)` arriving via an alternate gap. -/
noncomputable def q (r : OddUnitRay) (i : ℕ) : ℝ :=
  1 - ((3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * M i (r.a i)) / M (i + 1) (r.a (i + 1))

theorem q_pos_and_lt_one (r : OddUnitRay) (i : ℕ) : 0 < q r i ∧ q r i < 1 := by
  have hm0 : 0 < M i (r.a i) := M_pos (r.unit i).2
  have hm1 : 0 < M (i + 1) (r.a (i + 1)) := M_pos (r.unit (i + 1)).2
  have hstep := M_ray_step_eq r i i
  have halt := altM_pos r i i
  have hc : 0 < (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * M i (r.a i) := by positivity
  dsimp [q]
  constructor
  · rw [sub_pos, div_lt_one hm1]
    linarith
  · rw [sub_lt_self_iff]
    exact div_pos hc hm1

/-- Exact single-level product identity (`n-8c7d7f1cb1`): `M_n(a_n) / P_n = ∏_{i < n} (1 - q_i)⁻¹`. -/
theorem M_div_P_eq_prod_inv_one_sub_q (r : OddUnitRay) (n : ℕ) :
    M n (r.a n) / P r n = ∏ i ∈ Finset.range n, (1 - q r i)⁻¹ := by
  induction n with
  | zero => simp [M, (r.unit 0).2, P_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hm0 : 0 < M n (r.a n) := M_pos (r.unit n).2
    have hm1 : 0 < M (n + 1) (r.a (n + 1)) := M_pos (r.unit (n + 1)).2
    have hP0 : P r n ≠ 0 := (P_pos r n).ne'
    have h1sub : 1 - q r n =
        ((3 : ℝ) * (1 / 2 : ℝ) ^ (r.e n) * M n (r.a n)) / M (n + 1) (r.a (n + 1)) := by
      dsimp [q]; ring
    rw [h1sub, P_succ r n]
    field_simp

/-! ## 4. Criticality, stopping-table cancellation `B_{l,r}(t)`, and monotonicity -/

/-- Alternative stopping-table mass entering `a (i + 1)` at child depth `d`. -/
noncomputable def altF (r : OddUnitRay) (i d : ℕ) : ℝ :=
  ∑' f : ℕ,
    if Admissible (r.a (i + 1)) f ∧ f ≠ r.e i then
      (3 : ℝ) * (1 / 2 : ℝ) ^ f * F d (parentPred (r.a (i + 1)) f)
    else 0

lemma altF_pos (r : OddUnitRay) (i d : ℕ) : 0 < altF r i d := by
  obtain ⟨f, hf, hne⟩ := admissible_exists_ne (r.unit (i + 1)).2 (r.e i)
  have hs := alt_summable (F d) (F_nonneg d) (r.a (i + 1)) (r.e i) (F_summable d (r.a (i + 1)))
  have hterm :
      0 < (if Admissible (r.a (i + 1)) f ∧ f ≠ r.e i then
        (3 : ℝ) * (1 / 2 : ℝ) ^ f * F d (parentPred (r.a (i + 1)) f) else 0) := by
    rw [ite_eq_left ⟨hf, hne⟩]
    exact mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (one_le_F hf.2.2))
  have hle := hs.le_tsum f fun g _ => by
    split_ifs
    · exact mul_nonneg (by positivity) (F_nonneg d _)
    · exact le_rfl
  exact lt_of_lt_of_le hterm hle

lemma altF_mono_depth (r : OddUnitRay) (i : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    altF r i d₁ ≤ altF r i d₂ := by
  have hs (d : ℕ) :=
    alt_summable (F d) (F_nonneg d) (r.a (i + 1)) (r.e i) (F_summable d (r.a (i + 1)))
  refine (hs d₁).tsum_le_tsum (fun f => ?_) (hs d₂)
  split_ifs
  · exact mul_le_mul_of_nonneg_left (F_mono_le hd _) (by positivity)
  · exact le_rfl

lemma P_mul_F_le_F (r : OddUnitRay) (i t : ℕ) :
    P r i * F t (r.a 0) ≤ F (i + t) (r.a i) := by
  induction i with
  | zero => simp [P_zero]
  | succ i ih =>
    have hy := (r.unit (i + 1)).2
    obtain ⟨ha, hp⟩ := admissible_of_forward (r.unit i) (r.step i).1 (r.step i).2.1
    have hsplit := tsum_split_single
      (fun e => if Admissible (r.a (i + 1)) e then
        (3 : ℝ) * (1 / 2 : ℝ) ^ e * F (i + t) (parentPred (r.a (i + 1)) e) else 0)
      (r.e i)
      (fun e => by split_ifs <;> [exact mul_nonneg (by positivity) (F_nonneg (i + t) _); exact le_rfl])
      (F_summable (i + t) (r.a (i + 1)))
    have halt0 :
        0 ≤ ∑' e : ℕ, if e ≠ r.e i then
          (if Admissible (r.a (i + 1)) e then
            (3 : ℝ) * (1 / 2 : ℝ) ^ e * F (i + t) (parentPred (r.a (i + 1)) e) else 0) else 0 :=
      tsum_nonneg fun e => by
        split_ifs <;> [exact mul_nonneg (by positivity) (F_nonneg (i + t) _); exact le_rfl; exact le_rfl]
    calc
      P r (i + 1) * F t (r.a 0)
          = (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * (P r i * F t (r.a 0)) := by rw [P_succ]; ring
      _ ≤ (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * F (i + t) (r.a i) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * F (i + t) (r.a i) +
            ∑' e : ℕ, if e ≠ r.e i then
              (if Admissible (r.a (i + 1)) e then
                (3 : ℝ) * (1 / 2 : ℝ) ^ e * F (i + t) (parentPred (r.a (i + 1)) e) else 0) else 0 :=
          le_add_of_nonneg_right halt0
      _ = ∑' e : ℕ, if Admissible (r.a (i + 1)) e then
            (3 : ℝ) * (1 / 2 : ℝ) ^ e * F (i + t) (parentPred (r.a (i + 1)) e) else 0 := by
          rw [hsplit, ite_eq_left ha, hp]
      _ ≤ F (i + 1 + t) (r.a (i + 1)) := by
          rw [show i + 1 + t = (i + t) + 1 by omega]
          dsimp [F]
          rw [ite_eq_left hy]
          exact le_max_right _ _

/-- Under criticality `1 < P_i` (`i > 0`), the stopping maximum never triggers on ray vertices. -/
theorem F_ray_step_eq (r : OddUnitRay) (hcrit : ∀ i, 0 < i → 1 < P r i) (i t : ℕ) :
    F (i + 1 + t) (r.a (i + 1)) =
      (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * F (i + t) (r.a i) + altF r i (i + t) := by
  have hy := (r.unit (i + 1)).2
  obtain ⟨ha, hp⟩ := admissible_of_forward (r.unit i) (r.step i).1 (r.step i).2.1
  have hsplit := tsum_split_single
    (fun e => if Admissible (r.a (i + 1)) e then
      (3 : ℝ) * (1 / 2 : ℝ) ^ e * F (i + t) (parentPred (r.a (i + 1)) e) else 0)
    (r.e i)
    (fun e => by split_ifs <;> [exact mul_nonneg (by positivity) (F_nonneg (i + t) _); exact le_rfl])
    (F_summable (i + t) (r.a (i + 1)))
  have halt_eq :
      (∑' e : ℕ, if e ≠ r.e i then
        (if Admissible (r.a (i + 1)) e then
          (3 : ℝ) * (1 / 2 : ℝ) ^ e * F (i + t) (parentPred (r.a (i + 1)) e) else 0) else 0) =
        altF r i (i + t) := by
    dsimp [altF]; congr 1; ext f
    by_cases hf : f = r.e i <;> by_cases hadm : Admissible (r.a (i + 1)) f <;> simp [hf, hadm]
  have hsum_eq :
      (∑' e : ℕ, if Admissible (r.a (i + 1)) e then
        (3 : ℝ) * (1 / 2 : ℝ) ^ e * F (i + t) (parentPred (r.a (i + 1)) e) else 0) =
        (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * F (i + t) (r.a i) + altF r i (i + t) := by
    rw [hsplit, ite_eq_left ha, hp, halt_eq]
  have h1_le : 1 ≤ (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * F (i + t) (r.a i) + altF r i (i + t) := by
    have hP1 : 1 ≤ P r (i + 1) := (hcrit (i + 1) (Nat.succ_pos i)).le
    have hF0 : 1 ≤ F t (r.a 0) := one_le_F (r.unit 0).2
    have hlow : 1 ≤ P r (i + 1) * F t (r.a 0) := by nlinarith
    have hmul : P r (i + 1) * F t (r.a 0) ≤ (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * F (i + t) (r.a i) := by
      calc
        P r (i + 1) * F t (r.a 0)
            = (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * (P r i * F t (r.a 0)) := by rw [P_succ]; ring
        _ ≤ (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * F (i + t) (r.a i) :=
            mul_le_mul_of_nonneg_left (P_mul_F_le_F r i t) (by positivity)
    linarith [altF_pos r i (i + t)]
  rw [show i + 1 + t = (i + t) + 1 by omega]
  dsimp [F]
  rw [ite_eq_left hy, hsum_eq, max_eq_right h1_le]

/-- Normalized stopping value `G_i(t) = F_{i+t}(a_i) / P_i`. -/
noncomputable def G (r : OddUnitRay) (i t : ℕ) : ℝ := F (i + t) (r.a i) / P r i

/-- Fixed-offset block difference `B_{l,k}(t) = G_k(t) - G_l(t)`. -/
noncomputable def B (r : OddUnitRay) (l k t : ℕ) : ℝ := G r k t - G r l t

/-- Diagonal stopping diagnostic `D_J = F_{2J}(a_J) / P_J - F_J(a_0)`. -/
noncomputable def D (r : OddUnitRay) (J : ℕ) : ℝ := B r 0 J J

theorem B_step_eq (r : OddUnitRay) (hcrit : ∀ i, 0 < i → 1 < P r i) (i t : ℕ) :
    G r (i + 1) t - G r i t = altF r i (i + t) / P r (i + 1) := by
  dsimp [G]
  rw [F_ray_step_eq r hcrit i t, add_div, P_succ r i]
  have hP : P r i ≠ 0 := (P_pos r i).ne'
  have hc : (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) ≠ 0 := by positivity
  have hterm :
      (3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i) * F (i + t) (r.a i) /
          (P r i * ((3 : ℝ) * (1 / 2 : ℝ) ^ (r.e i))) =
        F (i + t) (r.a i) / P r i := by
    field_simp
  rw [hterm]
  ring

/-- Exact inherited-branch cancellation identity (`n-8c7d7f1cb1` Eq. (2)). -/
theorem B_eq_sum_alt (r : OddUnitRay) (hcrit : ∀ i, 0 < i → 1 < P r i)
    {l k : ℕ} (hlk : l ≤ k) (t : ℕ) :
    B r l k t = ∑ i ∈ Finset.Ico l k, altF r i (i + t) / P r (i + 1) := by
  induction hlk with
  | refl => simp [B]
  | @step k hlk ih =>
    rw [Finset.sum_Ico_succ_top hlk, ← ih]
    have hst := B_step_eq r hcrit k t
    dsimp [B] at *
    linarith

theorem B_nonneg (r : OddUnitRay) (hcrit : ∀ i, 0 < i → 1 < P r i)
    {l k : ℕ} (hlk : l ≤ k) (t : ℕ) : 0 ≤ B r l k t := by
  rw [B_eq_sum_alt r hcrit hlk t]
  exact Finset.sum_nonneg fun i _ => div_nonneg (altF_pos r i (i + t)).le (P_pos r (i + 1)).le

theorem B_strict_pos (r : OddUnitRay) (hcrit : ∀ i, 0 < i → 1 < P r i)
    {l k : ℕ} (hlk : l < k) (t : ℕ) : 0 < B r l k t := by
  rw [B_eq_sum_alt r hcrit hlk.le t]
  exact Finset.sum_pos (fun i _ => div_pos (altF_pos r i (i + t)) (P_pos r (i + 1)))
    ⟨l, Finset.mem_Ico.mpr ⟨le_rfl, hlk⟩⟩

theorem B_monotone_t (r : OddUnitRay) (hcrit : ∀ i, 0 < i → 1 < P r i)
    {l k : ℕ} (hlk : l ≤ k) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    B r l k t₁ ≤ B r l k t₂ := by
  rw [B_eq_sum_alt r hcrit hlk t₁, B_eq_sum_alt r hcrit hlk t₂]
  refine Finset.sum_le_sum fun i _ => ?_
  exact div_le_div_of_nonneg_right (altF_mono_depth r i (by omega)) (P_pos r (i + 1)).le

theorem D_monotone (r : OddUnitRay) (hcrit : ∀ i, 0 < i → 1 < P r i)
    {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) : D r J₁ ≤ D r J₂ := by
  have h1 : B r 0 J₁ J₁ ≤ B r 0 J₁ J₂ := B_monotone_t r hcrit (Nat.zero_le J₁) hJ
  have h2 : B r 0 J₁ J₂ ≤ B r 0 J₂ J₂ := by
    have hs := B_nonneg r hcrit hJ J₂
    dsimp [B] at *
    linarith
  exact h1.trans h2

/-- Single-level test lower bound `M_J(a_J) / P_J - 1 ≤ D_J` (`n-8c7d7f1cb1`). -/
theorem M_div_P_sub_one_le_D (r : OddUnitRay) (hcrit : ∀ i, 0 < i → 1 < P r i) (J : ℕ) :
    M J (r.a J) / P r J - 1 ≤ D r J := by
  have hMF : M J (r.a J) / P r J - 1 ≤ B r 0 J 0 := by
    have hM := M_le_F J (r.a J)
    have hdiv : M J (r.a J) / P r J ≤ F J (r.a J) / P r J :=
      div_le_div_of_nonneg_right hM (P_pos r J).le
    have hG0 : G r 0 0 = 1 := by simp [G, F, (r.unit 0).2, P_zero]
    dsimp [B, G] at *
    rw [hG0]
    simpa using sub_le_sub_right hdiv 1
  exact hMF.trans (B_monotone_t r hcrit (Nat.zero_le J) (Nat.zero_le J))

/-! ## 5. Separation from the patched `53 → 2275` control -/

private lemma tsum_period6_eval (h : ℕ → ℝ) (h0 : h 0 = 0)
    (hs : Summable h) (hper : ∀ e, h (e + 7) = (1 / 64 : ℝ) * h (e + 1)) :
    (∑' e : ℕ, h e) = (64 / 63 : ℝ) * ∑ r ∈ Finset.range 6, h (r + 1) := by
  let g : ℕ → ℝ := fun e => h (e + 1)
  have hshift : Summable g := (summable_nat_add_iff 1).mpr hs
  have hzero : (∑' e : ℕ, h e) = ∑' e : ℕ, g e := by
    rw [hs.tsum_eq_zero_add, h0, zero_add]
  have hsplit := hshift.sum_add_tsum_nat_add 6
  have htail : (∑' e : ℕ, g (e + 6)) = (1 / 64 : ℝ) * ∑' e : ℕ, g e := by
    have hpt : (fun e : ℕ => g (e + 6)) = fun e => (1 / 64 : ℝ) * g e := by
      ext e; simpa [g, Nat.add_assoc] using hper e
    rw [hpt, tsum_mul_left]
  rw [hzero]
  rw [htail] at hsplit
  linarith

private lemma two_pow_add_six_mod_nine (e : ℕ) : 2 ^ (e + 6) % 9 = 2 ^ e % 9 := by
  rw [pow_add, Nat.mul_mod, show 2 ^ 6 % 9 = 1 by norm_num, mul_one, Nat.mod_mod]

private lemma admissible_add_six (y e : ℕ) (he : 1 ≤ e) :
    Admissible y (e + 6) ↔ Admissible y e := by
  have h9 : (2 ^ (e + 6) * y) % 9 = (2 ^ e * y) % 9 := by
    rw [Nat.mul_mod, two_pow_add_six_mod_nine, ← Nat.mul_mod]
  constructor <;> rintro ⟨_, h1, h2⟩ <;> refine ⟨by omega, ?_, ?_⟩ <;> omega

private lemma M_one_eval (y : ℕ) (hy : y % 3 ≠ 0) :
    M 1 y = (64 / 63 : ℝ) *
      ∑ r ∈ Finset.range 6, if Admissible y (r + 1) then (3 : ℝ) * (1 / 2 : ℝ) ^ (r + 1) else 0 := by
  dsimp [M]
  rw [ite_eq_left hy]
  let h : ℕ → ℝ := fun e =>
    if Admissible y e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * (if parentPred y e % 3 ≠ 0 then 1 else 0) else 0
  change (∑' e : ℕ, h e) = _
  have hs : Summable h := M_summable 0 y
  have h0 : h 0 = 0 := by simp [h, Admissible]
  have hper : ∀ e, h (e + 7) = (1 / 64 : ℝ) * h (e + 1) := by
    intro e
    dsimp only [h]
    have hadm : Admissible y (e + 7) ↔ Admissible y (e + 1) := by
      simpa [Nat.add_assoc] using admissible_add_six y (e + 1) (by omega)
    by_cases ha : Admissible y (e + 1)
    · have ha7 : Admissible y (e + 7) := hadm.mpr ha
      have hp7 : ¬ parentPred y (e + 7) % 3 = 0 := ha7.2.2
      have hp1 : ¬ parentPred y (e + 1) % 3 = 0 := ha.2.2
      rw [ite_eq_left ha7, ite_eq_left ha, ite_eq_left hp7, ite_eq_left hp1]
      rw [show e + 7 = (e + 1) + 6 by omega, pow_add]
      norm_num; ring
    · have ha7 : ¬ Admissible y (e + 7) := fun h' => ha (hadm.mp h')
      rw [ite_eq_right ha7, ite_eq_right ha, mul_zero]
  rw [tsum_period6_eval h h0 hs hper]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only [h]
  by_cases ha : Admissible y (r + 1)
  · have hp : ¬ parentPred y (r + 1) % 3 = 0 := ha.2.2
    rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left hp, mul_one]
  · rw [ite_eq_right ha, ite_eq_right ha]

private lemma M_one_mod_cases (u : ℕ) (hu : u < 9) (hu3 : u % 3 ≠ 0) :
    M 1 u ≤ 40 / 21 ∧
      (u = 8 → M 1 u = 34 / 21) ∧
      (u = 7 → M 1 u = 5 / 21) := by
  have hfin : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8 := by omega
  rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [M_one_eval 1 (by decide)]
    norm_num [Finset.sum_range_succ, Admissible]
  · rw [M_one_eval 2 (by decide)]
    norm_num [Finset.sum_range_succ, Admissible]
  · rw [M_one_eval 4 (by decide)]
    norm_num [Finset.sum_range_succ, Admissible]
  · rw [M_one_eval 5 (by decide)]
    norm_num [Finset.sum_range_succ, Admissible]
  · rw [M_one_eval 7 (by decide)]
    norm_num [Finset.sum_range_succ, Admissible]
  · rw [M_one_eval 8 (by decide)]
    norm_num [Finset.sum_range_succ, Admissible]

theorem M_one_le (y : ℕ) : M 1 y ≤ 40 / 21 := by
  by_cases hy : y % 3 = 0
  · simp [M, hy]; norm_num
  · have hm : M 1 y = M 1 (y % 9) := M_modEq 1 (by simp)
    have hlt : y % 9 < 9 := Nat.mod_lt y (by norm_num)
    have hy9 : (y % 9) % 3 ≠ 0 := by omega
    rw [hm]
    exact (M_one_mod_cases (y % 9) hlt hy9).1

theorem F_one_le (y : ℕ) : F 1 y ≤ 40 / 21 := by
  by_cases hy : y % 3 = 0
  · simp [F, hy]; norm_num
  · have hF : F 1 y = max 1 (M 1 y) := by simp [F, M, hy]
    rw [hF]
    exact max_le (by norm_num) (M_one_le y)

theorem F_one_53 : F 1 53 = 34 / 21 := by
  have hm : M 1 53 = M 1 8 := M_modEq 1 (by norm_num)
  have hm8 : M 1 8 = 34 / 21 := (M_one_mod_cases 8 (by omega) (by omega)).2.1 rfl
  have hF : F 1 53 = max 1 (M 1 53) := by simp [F, M]
  rw [hF, hm, hm8]
  norm_num

theorem M_one_2275 : M 1 2275 = 5 / 21 := by
  have hm : M 1 2275 = M 1 7 := M_modEq 1 (by norm_num)
  rw [hm]
  exact (M_one_mod_cases 7 (by omega) (by omega)).2.2 rfl

theorem F_two_2275 : F 2 2275 = 1 := by
  have hF2 :
      F 2 2275 =
        max 1 (∑' e : ℕ, if Admissible 2275 e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F 1 (parentPred 2275 e) else 0) := by
    change F (1 + 1) 2275 = _
    dsimp only [F]
    rw [ite_eq_left (by norm_num : (2275 : ℕ) % 3 ≠ 0)]
  rw [hF2]
  have hbound :
      (∑' e : ℕ, if Admissible 2275 e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F 1 (parentPred 2275 e) else 0) ≤
        (5 / 21 : ℝ) * (40 / 21) := by
    have hle :
        (∑' e : ℕ, if Admissible 2275 e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F 1 (parentPred 2275 e) else 0) ≤
          ∑' e : ℕ, if Admissible 2275 e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * (40 / 21 : ℝ) else 0 := by
      have hs40 : Summable (fun e : ℕ =>
          if Admissible 2275 e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * (40 / 21 : ℝ) else 0) :=
        Summable.of_nonneg_of_le (fun e => by split_ifs <;> positivity)
          (fun e => by split_ifs <;> [exact le_of_eq (by ring); positivity])
          (summable_half_pow.mul_left ((3 : ℝ) * (40 / 21)))
      refine (F_summable 1 2275).tsum_le_tsum (fun e => ?_) hs40
      split_ifs
      · exact mul_le_mul_of_nonneg_left (F_one_le _) (by positivity)
      · exact le_rfl
    have hmul :
        (∑' e : ℕ, if Admissible 2275 e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * (40 / 21 : ℝ) else 0) =
          M 1 2275 * (40 / 21 : ℝ) := by
      have hM1 : M 1 2275 = ∑' e : ℕ, if Admissible 2275 e then (3 : ℝ) * (1 / 2 : ℝ) ^ e else 0 := by
        change M (0 + 1) 2275 = _
        dsimp only [M]
        rw [ite_eq_left (by norm_num : (2275 : ℕ) % 3 ≠ 0)]
        congr 1; ext e
        by_cases ha : Admissible 2275 e
        · have hp : ¬ parentPred 2275 e % 3 = 0 := ha.2.2
          rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left hp, mul_one]
        · rw [ite_eq_right ha, ite_eq_right ha]
      rw [hM1, ← tsum_mul_right]
      congr 1; ext e; split_ifs <;> ring
    calc
      (∑' e : ℕ, if Admissible 2275 e then (3 : ℝ) * (1 / 2 : ℝ) ^ e * F 1 (parentPred 2275 e) else 0)
          ≤ M 1 2275 * (40 / 21 : ℝ) := hle.trans_eq hmul
      _ = (5 / 21 : ℝ) * (40 / 21) := by rw [M_one_2275]
  exact max_eq_left (by linarith)

/-- On the patched `53 → 2275` jump (`KLBackwardTree.litmusStep`-style gap-1 patch), `D_1 = -20/21 < 0`,
whereas every genuine critical odd-unit transition satisfies `0 < D_1`. -/
theorem patched_53_2275_diagnostic :
    (2 / 3 : ℝ) * F 2 2275 - F 1 53 = -20 / 21 := by
  rw [F_two_2275, F_one_53]
  norm_num

theorem genuine_D1_pos (r : OddUnitRay) (hcrit : ∀ i, 0 < i → 1 < P r i) : 0 < D r 1 :=
  B_strict_pos r hcrit (by omega : 0 < 1) 1

/-! ## 6. Litmus Test 4 binary-representative nesting & doubled-passage bound -/

/-- Cumulative gap sum `H_n` of a gap script `e`. -/
def prefixH (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prefixH e n + e n

/-- Affine numerator `B_n = ∑_{j < n} 3^{n - 1 - j} 2^{H_j}`. -/
def prefixB (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * prefixB e n + 2 ^ prefixH e n

/-- Exact forward affine identity along any odd-transition script. -/
theorem binary_affine_identity (e a : ℕ → ℕ) (n : ℕ)
    (hstep : ∀ i < n, 3 * a i + 1 = 2 ^ e i * a (i + 1)) :
    2 ^ prefixH e n * a n = 3 ^ n * a 0 + prefixB e n := by
  induction n with
  | zero => simp [prefixH, prefixB]
  | succ n ih =>
    have ihn := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hcur := hstep n (Nat.lt_succ_self n)
    rw [prefixH, prefixB, pow_add, mul_assoc, ← hcur, pow_succ']
    calc
      2 ^ prefixH e n * (3 * a n + 1) = 3 * (2 ^ prefixH e n * a n) + 2 ^ prefixH e n := by ring
      _ = 3 * (3 ^ n * a 0 + prefixB e n) + 2 ^ prefixH e n := by rw [ihn]
      _ = 3 * 3 ^ n * a 0 + (3 * prefixB e n + 2 ^ prefixH e n) := by ring

/-- Binary congruence class of starts realizing the first `n` gaps of `e`. -/
def BinaryWitness (e : ℕ → ℕ) (n r : ℕ) : Prop :=
  0 < r ∧ (3 ^ n * r + prefixB e n) % 2 ^ (prefixH e n + 1) = 2 ^ prefixH e n

/-- Solution classes of `BinaryWitness` are nested as `n` increases (when `1 ≤ e n`). -/
theorem binaryWitness_antitone (e : ℕ → ℕ) {n r : ℕ} (he : 1 ≤ e n)
    (h : BinaryWitness e (n + 1) r) : BinaryWitness e n r := by
  refine ⟨h.1, ?_⟩
  have hm := h.2
  have hd : 2 ^ (prefixH e n + 1) ∣ 2 ^ (prefixH e (n + 1) + 1) := by
    apply Nat.pow_dvd_pow 2
    rw [prefixH]
    omega
  have hd0 : 2 ^ (prefixH e n + 1) ∣ 2 ^ prefixH e (n + 1) := by
    apply Nat.pow_dvd_pow 2
    rw [prefixH]
    omega
  have hmod1 : (3 ^ (n + 1) * r + prefixB e (n + 1)) % 2 ^ (prefixH e n + 1) = 0 := by
    rw [← Nat.mod_mod_of_dvd _ hd, hm]
    exact Nat.mod_eq_zero_of_dvd hd0
  have hrec : 3 ^ (n + 1) * r + prefixB e (n + 1) =
      3 * (3 ^ n * r + prefixB e n) + 2 ^ prefixH e n := by
    rw [prefixB, pow_succ']
    ring
  let M2 := 2 ^ (prefixH e n + 1)
  let X := (3 ^ n * r + prefixB e n) % M2
  have hXlt : X < M2 := Nat.mod_lt _ (pow_pos (by norm_num) _)
  have h3X : (3 * X + 2 ^ prefixH e n) % M2 = 0 := by
    have h1 : (3 * (3 ^ n * r + prefixB e n) + 2 ^ prefixH e n) % M2 =
        (3 * X + 2 ^ prefixH e n) % M2 := by
      calc
        (3 * (3 ^ n * r + prefixB e n) + 2 ^ prefixH e n) % M2
            = ((3 * (3 ^ n * r + prefixB e n)) % M2 + 2 ^ prefixH e n % M2) % M2 :=
              Nat.add_mod _ _ _
        _ = ((3 % M2 * (X % M2)) % M2 + 2 ^ prefixH e n % M2) % M2 := by
            dsimp [X]
            rw [Nat.mul_mod 3 (3 ^ n * r + prefixB e n), Nat.mod_mod]
        _ = ((3 * X) % M2 + 2 ^ prefixH e n % M2) % M2 := by rw [← Nat.mul_mod]
        _ = (3 * X + 2 ^ prefixH e n) % M2 := (Nat.add_mod _ _ _).symm
    rw [← h1, ← hrec]
    exact hmod1
  have hdvd3X : 2 ^ prefixH e n ∣ 3 * X := by
    have hM2dvd : M2 ∣ 3 * X + 2 ^ prefixH e n := Nat.dvd_of_mod_eq_zero h3X
    have hH : 2 ^ prefixH e n ∣ M2 := by
      dsimp [M2]; rw [pow_succ]; exact dvd_mul_right _ _
    have hsum : 2 ^ prefixH e n ∣ 3 * X + 2 ^ prefixH e n := hH.trans hM2dvd
    exact (Nat.dvd_add_left dvd_rfl).mp hsum
  have hcop : Nat.Coprime (2 ^ prefixH e n) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  have hdvdX : 2 ^ prefixH e n ∣ X := hcop.dvd_of_dvd_mul_left hdvd3X
  obtain ⟨k, hk⟩ := hdvdX
  have hk2 : k < 2 := by
    have hM2eq : M2 = 2 ^ prefixH e n * 2 := by dsimp [M2]; rw [pow_succ]
    rw [hk, hM2eq] at hXlt
    exact Nat.lt_of_mul_lt_mul_left hXlt
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [mul_zero] at hk
    rw [hk, mul_zero, zero_add] at h3X
    have hlt : 2 ^ prefixH e n < M2 := by
      dsimp [M2]; rw [pow_succ]; linarith [Nat.one_le_pow (prefixH e n) 2 (by norm_num)]
    have hpos : 0 < 2 ^ prefixH e n := pow_pos (by norm_num) _
    rw [Nat.mod_eq_of_lt hlt] at h3X
    exact (hpos.ne' h3X).elim
  · rw [mul_one] at hk
    exact hk

/-- A binary witness realizes the exact forward odd-step transitions for all `i < n`. -/
theorem realizes_of_binaryWitness (e : ℕ → ℕ) (n r : ℕ)
    (he : ∀ i < n, 1 ≤ e i) (h : BinaryWitness e n r) :
    let a : ℕ → ℕ := fun i => (3 ^ i * r + prefixB e i) / 2 ^ prefixH e i
    a 0 = r ∧ ∀ i < n, 3 * a i + 1 = 2 ^ e i * a (i + 1) ∧ a (i + 1) % 2 = 1 := by
  have hdown : ∀ d ≤ n, BinaryWitness e (n - d) r := by
    intro d hd
    induction d with
    | zero => simpa using h
    | succ d ih =>
      have ih' := ih (by omega)
      have hlt : n - (d + 1) < n := by omega
      have heq : n - d = n - (d + 1) + 1 := by omega
      rw [heq] at ih'
      exact binaryWitness_antitone e (he (n - (d + 1)) hlt) ih'
  have hsub : ∀ k ≤ n, BinaryWitness e k r := by
    intro k hk
    have hk' := hdown (n - k) (by omega)
    rwa [Nat.sub_sub_self hk] at hk'
  have hdiv : ∀ k ≤ n, 2 ^ prefixH e k * ((3 ^ k * r + prefixB e k) / 2 ^ prefixH e k) =
      3 ^ k * r + prefixB e k ∧ ((3 ^ k * r + prefixB e k) / 2 ^ prefixH e k) % 2 = 1 := by
    intro k hk
    have hwk := (hsub k hk).2
    let p := 2 ^ prefixH e k
    have hp : 0 < p := pow_pos (by norm_num) _
    have hpow2 : 2 ^ (prefixH e k + 1) = 2 * p := by dsimp [p]; rw [pow_succ']
    rw [hpow2] at hwk
    have hq : 3 ^ k * r + prefixB e k = 2 * p * ((3 ^ k * r + prefixB e k) / (2 * p)) + p := by
      have hm := Nat.div_add_mod (3 ^ k * r + prefixB e k) (2 * p)
      rw [hwk] at hm
      dsimp [p] at hm ⊢
      linarith
    set q := (3 ^ k * r + prefixB e k) / (2 * p)
    have hfac : 3 ^ k * r + prefixB e k = p * (2 * q + 1) := by linarith
    have hdivp : (3 ^ k * r + prefixB e k) / p = 2 * q + 1 := by
      rw [hfac, Nat.mul_div_right _ hp]
    rw [hdivp]
    exact ⟨hfac.symm, by omega⟩
  dsimp only
  refine ⟨by simp [prefixH, prefixB], fun i hi => ?_⟩
  have h1 := (hdiv i hi.le).1
  have h2 := hdiv (i + 1) hi
  refine ⟨?_, h2.2⟩
  have hpos : 0 < 2 ^ prefixH e i := pow_pos (by norm_num) _
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    2 ^ prefixH e i * (3 * ((3 ^ i * r + prefixB e i) / 2 ^ prefixH e i) + 1)
        = 3 * (2 ^ prefixH e i * ((3 ^ i * r + prefixB e i) / 2 ^ prefixH e i)) + 2 ^ prefixH e i := by ring
    _ = 3 * (3 ^ i * r + prefixB e i) + 2 ^ prefixH e i := by rw [h1]
    _ = 3 ^ (i + 1) * r + prefixB e (i + 1) := by rw [pow_succ', prefixB]; ring
    _ = 2 ^ prefixH e (i + 1) * ((3 ^ (i + 1) * r + prefixB e (i + 1)) / 2 ^ prefixH e (i + 1)) :=
        h2.1.symm
    _ = 2 ^ prefixH e i * (2 ^ e i * ((3 ^ (i + 1) * r + prefixB e (i + 1)) / 2 ^ prefixH e (i + 1))) := by
        rw [prefixH, pow_add, mul_assoc]

lemma prefixB_le_mul_three_pow (e : ℕ → ℕ) (n : ℕ)
    (hslope : ∀ j < n, 2 ^ prefixH e j ≤ 3 ^ j) :
    prefixB e n ≤ n * 3 ^ (n - 1) := by
  induction n with
  | zero => simp [prefixB]
  | succ n ih =>
    have ihn := ih (fun j hj => hslope j (Nat.lt_succ_of_lt hj))
    have hcur := hslope n (Nat.lt_succ_self n)
    rw [prefixB]
    cases n with
    | zero => simp [prefixH, prefixB]
    | succ m =>
      have hpow : 3 * 3 ^ m = 3 ^ (m + 1) := (pow_succ' 3 m).symm
      rw [Nat.add_sub_cancel] at ihn
      calc
        3 * prefixB e (m + 1) + 2 ^ prefixH e (m + 1)
            ≤ 3 * ((m + 1) * 3 ^ m) + 3 ^ (m + 1) := by nlinarith
        _ = (m + 1 + 1) * 3 ^ (m + 1) := by rw [← hpow]; ring

private lemma le_prefixH (e : ℕ → ℕ) (n : ℕ) (he : ∀ i < n, 1 ≤ e i) : n ≤ prefixH e n := by
  induction n with
  | zero => simp [prefixH]
  | succ k ih =>
    rw [prefixH]
    have := he k (Nat.lt_succ_self k)
    have := ih (fun i hi => he i (Nat.lt_succ_of_lt hi))
    omega

/-- On every genuine doubled passage (`a₀² ≤ aₙ`, `n ≥ 6`, `n < 3 * a₀`, `2^{H_j} ≤ 3^j`),
the terminal state satisfies `aₙ < 3^n` (so `Y(w) = aₙ` without modular wraparound). -/
theorem doubled_passage_terminal_lt_three_pow (e : ℕ → ℕ) (n a₀ aₙ : ℕ)
    (hn : 6 ≤ n) (he : ∀ i < n, 1 ≤ e i)
    (hslope : ∀ j < n, 2 ^ prefixH e j ≤ 3 ^ j)
    (haff : 2 ^ prefixH e n * aₙ = 3 ^ n * a₀ + prefixB e n)
    (hsmall : n < 3 * a₀) (hdoubled : a₀ ^ 2 ≤ aₙ) :
    aₙ < 3 ^ n := by
  have ha0 : 0 < a₀ := by omega
  have hB : prefixB e n < 3 ^ n * a₀ := by
    have hle := prefixB_le_mul_three_pow e n hslope
    have h3 : 3 ^ n = 3 * 3 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    calc
      prefixB e n ≤ n * 3 ^ (n - 1) := hle
      _ < (3 * a₀) * 3 ^ (n - 1) :=
          Nat.mul_lt_mul_of_pos_right hsmall (pow_pos (by norm_num) _)
      _ = 3 ^ n * a₀ := by rw [h3]; ring
  have hbound : 2 ^ prefixH e n * aₙ < 2 * (3 ^ n * a₀) := by omega
  have hHge : n ≤ prefixH e n := le_prefixH e n he
  have h2n : 2 ^ n * a₀ < 2 * 3 ^ n := by
    have h1 : 2 ^ n * a₀ ^ 2 ≤ 2 ^ prefixH e n * aₙ := by
      calc
        2 ^ n * a₀ ^ 2 ≤ 2 ^ prefixH e n * a₀ ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hHge)
        _ ≤ 2 ^ prefixH e n * aₙ := Nat.mul_le_mul_left _ hdoubled
    have h2 : 2 ^ n * a₀ ^ 2 < 2 * (3 ^ n * a₀) := h1.trans_lt hbound
    have h3 : a₀ * (2 ^ n * a₀) < a₀ * (2 * 3 ^ n) := by
      calc
        a₀ * (2 ^ n * a₀) = 2 ^ n * a₀ ^ 2 := by ring
        _ < 2 * (3 ^ n * a₀) := h2
        _ = a₀ * (2 * 3 ^ n) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  have h2nm1 : 2 ^ (n - 1) * a₀ < 3 ^ n := by
    have h2eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    rw [h2eq, mul_assoc] at h2n
    omega
  have hpow10 : (2 ^ (n - 1) * a₀) ^ 10 < 2 ^ (16 * n) := by
    have h1 : (2 ^ (n - 1) * a₀) ^ 10 < (3 ^ n) ^ 10 :=
      Nat.pow_lt_pow_left h2nm1 (by norm_num)
    have h310 : 3 ^ 10 < 2 ^ 16 := by norm_num
    have h2 : (3 ^ n) ^ 10 < (2 ^ 16) ^ n := by
      calc
        (3 ^ n) ^ 10 = (3 ^ 10) ^ n := by rw [← pow_mul, Nat.mul_comm n 10, pow_mul]
        _ < (2 ^ 16) ^ n := Nat.pow_lt_pow_left h310 (by omega)
    have h2' : (3 ^ n) ^ 10 < 2 ^ (16 * n) := by
      calc
        (3 ^ n) ^ 10 < (2 ^ 16) ^ n := h2
        _ = 2 ^ (16 * n) := (pow_mul 2 16 n).symm
    exact h1.trans h2'
  have ha010 : a₀ ^ 10 < 2 ^ (6 * n + 10) := by
    have heq1 : (2 ^ (n - 1) * a₀) ^ 10 = 2 ^ (10 * n - 10) * a₀ ^ 10 := by
      rw [mul_pow, ← pow_mul, show (n - 1) * 10 = 10 * n - 10 by omega]
    have heq2 : 2 ^ (16 * n) = 2 ^ (10 * n - 10) * 2 ^ (6 * n + 10) := by
      rw [← pow_add, show (10 * n - 10) + (6 * n + 10) = 16 * n by omega]
    rw [heq1, heq2] at hpow10
    exact Nat.lt_of_mul_lt_mul_left hpow10
  have ha0lt : a₀ < 2 ^ (n - 1) := by
    have hle : 2 ^ (6 * n + 10) ≤ (2 ^ (n - 1)) ^ 10 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 10 ≠ 0)).mp (ha010.trans_le hle)
  have h2a0 : 2 * a₀ < 2 ^ prefixH e n := by
    have h2eq : 2 * 2 ^ (n - 1) = 2 ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    calc
      2 * a₀ < 2 * 2 ^ (n - 1) := by omega
      _ = 2 ^ n := h2eq
      _ ≤ 2 ^ prefixH e n := Nat.pow_le_pow_right (by norm_num) hHge
  have hfin : 2 ^ prefixH e n * aₙ < 2 ^ prefixH e n * 3 ^ n := by
    calc
      2 ^ prefixH e n * aₙ < 2 * (3 ^ n * a₀) := hbound
      _ = 3 ^ n * (2 * a₀) := by ring
      _ < 3 ^ n * 2 ^ prefixH e n := Nat.mul_lt_mul_of_pos_left h2a0 (pow_pos (by norm_num) _)
      _ = 2 ^ prefixH e n * 3 ^ n := by ring
  exact Nat.lt_of_mul_lt_mul_left hfin

#print axioms M_modEq
#print axioms F_modEq
#print axioms R_modEq
#print axioms M_div_P_succ
#print axioms M_div_P_strictMono
#print axioms q_pos_and_lt_one
#print axioms M_div_P_eq_prod_inv_one_sub_q
#print axioms F_ray_step_eq
#print axioms B_eq_sum_alt
#print axioms B_nonneg
#print axioms B_strict_pos
#print axioms B_monotone_t
#print axioms D_monotone
#print axioms M_div_P_sub_one_le_D
#print axioms patched_53_2275_diagnostic
#print axioms genuine_D1_pos
#print axioms binaryWitness_antitone
#print axioms realizes_of_binaryWitness
#print axioms doubled_passage_terminal_lt_three_pow

end CollatzConjecture.StoppingTableCancellation
