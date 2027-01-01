import Mathlib
import Collatz.Community.Ledger.TowerPairStep21

/-!
# The lower arm is free on deep cells (n-3b6c096405, Proposition 2), and Step from h ≥ 82

For `B = 10 + 144k`, `17 + 243k = 2^h w` (so `27B + 2 = 16·2^h w`):
* `eight`: `T^8 B = 3q + 2` whenever `27B + 2 = 256q` (the forced rational trace
  `-2/27, -1/27, 4/9, 2/9, 1/9, 2/3, 1/3, 1, 2`), and `tail`: `T^(2j)(4^j n + 2) = 3^j n + 2`;
* `arm_even` / `arm_odd`: `T^(h+4) B = 3^⌊(h-2)/2⌋ w + 1 + ((h-3) mod 2)`;
* `lower_cash82`: `196609 · T^(h+4) B ≤ B` for every `h ≥ 82` (odd `h ≥ 77` as well);
* `step_sibling82`, `step21_82`: `TowerPairStep.step_sibling` and the explicit δ = 21 family of
  n-375b7a9257 with this lower payment, at every height `h ≥ 82` (was `h ≥ 230`).
-/

namespace CollatzConjecture.TowerLowerArm

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.TowerPairChain

theorem Tstep (x : ℕ) : (x % 2 = 0 ∧ T x = x / 2) ∨ (x % 2 = 1 ∧ T x = (3 * x + 1) / 2) := by
  unfold T; split_ifs <;> omega

theorem eight {B q : ℕ} (h : 27 * B + 2 = 256 * q) : T^[8] B = 3 * q + 2 := by
  obtain ⟨b1, e1, h1⟩ : ∃ b, T B = b ∧ 27 * b + 1 = 128 * q :=
    ⟨_, rfl, by rcases Tstep B with ⟨_, t⟩ | ⟨_, t⟩ <;> omega⟩
  obtain ⟨b2, e2, h2⟩ : ∃ b, T b1 = b ∧ 9 * b = 64 * q + 4 :=
    ⟨_, rfl, by rcases Tstep b1 with ⟨_, t⟩ | ⟨_, t⟩ <;> omega⟩
  obtain ⟨b3, e3, h3⟩ : ∃ b, T b2 = b ∧ 9 * b = 32 * q + 2 :=
    ⟨_, rfl, by rcases Tstep b2 with ⟨_, t⟩ | ⟨_, t⟩ <;> omega⟩
  obtain ⟨b4, e4, h4⟩ : ∃ b, T b3 = b ∧ 9 * b = 16 * q + 1 :=
    ⟨_, rfl, by rcases Tstep b3 with ⟨_, t⟩ | ⟨_, t⟩ <;> omega⟩
  obtain ⟨b5, e5, h5⟩ : ∃ b, T b4 = b ∧ 3 * b = 8 * q + 2 :=
    ⟨_, rfl, by rcases Tstep b4 with ⟨_, t⟩ | ⟨_, t⟩ <;> omega⟩
  obtain ⟨b6, e6, h6⟩ : ∃ b, T b5 = b ∧ 3 * b = 4 * q + 1 :=
    ⟨_, rfl, by rcases Tstep b5 with ⟨_, t⟩ | ⟨_, t⟩ <;> omega⟩
  obtain ⟨b7, e7, h7⟩ : ∃ b, T b6 = b ∧ b = 2 * q + 1 :=
    ⟨_, rfl, by rcases Tstep b6 with ⟨_, t⟩ | ⟨_, t⟩ <;> omega⟩
  obtain ⟨b8, e8, h8⟩ : ∃ b, T b7 = b ∧ b = 3 * q + 2 :=
    ⟨_, rfl, by rcases Tstep b7 with ⟨_, t⟩ | ⟨_, t⟩ <;> omega⟩
  show T (T (T (T (T (T (T (T B))))))) = _
  rw [e1, e2, e3, e4, e5, e6, e7, e8, h8]

theorem tail (j : ℕ) : ∀ n, T^[2 * j] (4 ^ j * n + 2) = 3 ^ j * n + 2 := by
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    intro n
    have two : T^[2] (4 ^ (j + 1) * n + 2) = 3 * (4 ^ j * n) + 2 := by
      show T (T _) = _
      have e4 : 4 ^ (j + 1) * n = 4 * (4 ^ j * n) := by rw [pow_succ]; ring
      rw [e4]
      generalize 4 ^ j * n = m
      have t1 : T (4 * m + 2) = 2 * m + 1 := by
        rcases Tstep (4 * m + 2) with ⟨_, t⟩ | ⟨_, t⟩ <;> omega
      have t2 : T (2 * m + 1) = 3 * m + 2 := by
        rcases Tstep (2 * m + 1) with ⟨_, t⟩ | ⟨_, t⟩ <;> omega
      rw [t1, t2]
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, Function.iterate_add_apply, two,
      show 3 * (4 ^ j * n) = 4 ^ j * (3 * n) by ring, ih, pow_succ]
    ring

theorem pow_even (j : ℕ) : (2 : ℕ) ^ (2 * (j + 2)) = 16 * 4 ^ j := by
  rw [show 2 * (j + 2) = 2 * j + 4 by ring, pow_add, pow_mul]; norm_num [mul_comm]

theorem arm_even {j w B : ℕ} (hB : 27 * B + 2 = 16 * (2 ^ (2 * (j + 2)) * w)) :
    T^[2 * (j + 2) + 4] B = 3 ^ (j + 1) * w + 2 := by
  have hq : 27 * B + 2 = 256 * (4 ^ j * w) := by rw [hB, pow_even]; ring
  rw [show 2 * (j + 2) + 4 = 2 * j + 8 by ring, Function.iterate_add_apply, eight hq,
    show 3 * (4 ^ j * w) + 2 = 4 ^ j * (3 * w) + 2 by ring, tail, pow_succ]
  ring

theorem arm_odd {j w B : ℕ} (hB : 27 * B + 2 = 16 * (2 ^ (2 * (j + 2) + 1) * w)) :
    T^[2 * (j + 2) + 1 + 4] B = 3 ^ (j + 1) * w + 1 := by
  have hq : 27 * B + 2 = 256 * (4 ^ j * (2 * w)) := by rw [hB, pow_succ, pow_even]; ring
  rw [show 2 * (j + 2) + 1 + 4 = (2 * j + 8) + 1 by ring, Function.iterate_succ_apply',
    Function.iterate_add_apply, eight hq,
    show 3 * (4 ^ j * (2 * w)) + 2 = 4 ^ j * (3 * (2 * w)) + 2 by ring, tail,
    show 3 ^ j * (3 * (2 * w)) + 2 = 2 * (3 ^ (j + 1) * w + 1) by rw [pow_succ]; ring]
  generalize 3 ^ (j + 1) * w = X
  rcases Tstep (2 * (X + 1)) with ⟨_, t⟩ | ⟨_, t⟩ <;> omega

theorem ineq_even {j : ℕ} (hj : 39 ≤ j) : 5308443 * 3 ^ (j + 1) + 10616888 ≤ 256 * 4 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j _ ih =>
    rw [pow_succ 3 (j + 1), pow_succ 4 j]
    omega

theorem ineq_odd {j : ℕ} (hj : 36 ≤ j) : 5308443 * 3 ^ (j + 1) + 5308445 ≤ 512 * 4 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j _ ih =>
    rw [pow_succ 3 (j + 1), pow_succ 4 j]
    omega

/-- **The lower arm is paid on every cell `h ≥ 82`** (n-3b6c096405, Proposition 2). -/
theorem lower_cash82 {h w k : ℕ} (hh : 82 ≤ h) (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k) :
    196609 * shortcutStep^[h + 4] (10 + 144 * k) ≤ 10 + 144 * k := by
  rw [← UnequalClockBothPaid.T_eq]
  have hB : 27 * (10 + 144 * k) + 2 = 16 * (2 ^ h * w) := by rw [hv]; ring
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' h
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [arm_even hB]
    have hq : 27 * (10 + 144 * k) + 2 = 256 * (4 ^ j * w) := by rw [hB, pow_even]; ring
    have I := ineq_even (j := j) (by omega)
    have I' : (5308443 * 3 ^ (j + 1) + 10616888) * w ≤ 256 * 4 ^ j * w := Nat.mul_le_mul_right w I
    have hw' : 10616888 ≤ 10616888 * w := Nat.le_mul_of_pos_right _ hw
    have E : (5308443 * 3 ^ (j + 1) + 10616888) * w =
        5308443 * (3 ^ (j + 1) * w) + 10616888 * w := by ring
    have E2 : 256 * 4 ^ j * w = 256 * (4 ^ j * w) := by ring
    rw [E, E2] at I'
    generalize 3 ^ (j + 1) * w = X at I' ⊢
    generalize 4 ^ j * w = Y at I' hq
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [arm_odd hB]
    have hq : 27 * (10 + 144 * k) + 2 = 512 * (4 ^ j * w) := by
      rw [hB, pow_succ, pow_even]; ring
    have I := ineq_odd (j := j) (by omega)
    have I' : (5308443 * 3 ^ (j + 1) + 5308445) * w ≤ 512 * 4 ^ j * w := Nat.mul_le_mul_right w I
    have hw' : 5308445 ≤ 5308445 * w := Nat.le_mul_of_pos_right _ hw
    have E : (5308443 * 3 ^ (j + 1) + 5308445) * w =
        5308443 * (3 ^ (j + 1) * w) + 5308445 * w := by ring
    have E2 : 512 * 4 ^ j * w = 512 * (4 ^ j * w) := by ring
    rw [E, E2] at I'
    generalize 3 ^ (j + 1) * w = X at I' ⊢
    generalize 4 ^ j * w = Y at I' hq
    omega

/-- **Step from a cashed sibling at every height `h ≥ 82`.** -/
theorem step_sibling82 {h w k a δ b : ℕ} (hh : 82 ≤ h) (hw : 0 < w)
    (hv : 2 ^ h * w = 17 + 243 * k) (ha : 1 ≤ a) (hδ : 21 ≤ δ) (hE : a + δ = h + 2)
    (habs : (run b (3 ^ a * w - 1, 3 ^ (h + 2) * w - 1, δ, (3 : ℤ) ^ δ - 1)).2.2 = (0, 0)) :
    196609 * shortcutStep^[h + 4] (10 + 144 * k) ≤ 10 + 144 * k ∧
    196609 * (2 ^ a * w - 1) ≤ 10 + 144 * k ∧
    shortcutStep^[2 + (h + 2) + b] (9 * (10 + 144 * k) - 1) =
      shortcutStep^[a + b] (2 ^ a * w - 1) ∧
    ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) →
      (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) := by
  have low := lower_cash82 hh hw hv
  have cash := TowerPairStep.sibling_cash hw hv hδ hE
  have meet := TowerPairStep.upper_meets hw hv ha (by omega) hE habs
  have e9 : 9 * (10 + 144 * k) - 1 = 89 + 1296 * k := by omega
  rw [e9]
  refine ⟨low, cash, meet, fun {P} hp below => ?_⟩
  have hU : 0 < 2 ^ a * w - 1 := by
    have : 2 ≤ 2 ^ a * w := by
      have : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      exact le_trans this (Nat.le_mul_of_pos_right _ hw)
    omega
  have p1 := UnequalClockAgreement.paid_agrees hp below (by omega : 0 < 10 + 144 * k)
    (Or.inr ⟨low, by omega⟩)
  have p2 : P (2 ^ a * w - 1) ↔ P 1 := below _ hU (by omega)
  have p3 : P (89 + 1296 * k) ↔ P (2 ^ a * w - 1) := by
    rw [UnequalClockAgreement.iter_iff hp (2 + (h + 2) + b) (89 + 1296 * k), meet]
    exact (UnequalClockAgreement.iter_iff hp (a + b) _).symm
  exact p1.trans (p3.trans p2).symm

/-- The explicit δ = 21 family of n-375b7a9257, at every height `h ≥ 82`. -/
theorem step21_82 {h w k : ℕ} (hh : 82 ≤ h) (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hr : (3 ^ (h - 19) * w - 1) % 2 ^ 50 = 491007206725626) :
    ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) →
      (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) :=
  (step_sibling82 hh hw hv (by omega) (le_refl 21) (by omega)
    (TowerPairStep21.absorbed_class_sibling (δ := 21) hw (by omega) hr
      TowerPairStep21.cert21)).2.2.2

end CollatzConjecture.TowerLowerArm
