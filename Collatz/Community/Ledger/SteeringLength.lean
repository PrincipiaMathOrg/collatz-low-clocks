import Mathlib
import Collatz.Community.Ledger.PairWalkEvenRun
import Collatz.Community.Ledger.PairWalkWordCount

/-!
# Steering word length bound (pair-walk tail, part (a))

lean-g, 2026-12-16, lean-bcac3d03b029 stage 2 (part (a); stage 1
PairWalkTail.lean landed parts (b) reflection and (c) even-gap).
Source: n-cc7d2be746 sec.3 explicit steering recursion, and
PairWalkEvenRun.reach_two_odd (steering existence, no length bound).

`ReachIn L s t` is reachability in exactly `L` pair-walk steps
(each `Step` is one branch choice `p`), so `L` is the steering
word length.  Main result: for odd `m` there is a steering word
from `(2, m)` to `(2, 0)` of length `L` with the exponentiated
bound `2 ^ L <= 8 * m.natAbs ^ 7`, hence
`L <= 7 * Nat.log2 m.natAbs + 10` (delegate form
`L(m) <= 7 * log |m| + 10`, log base 2; the exponentiated form is
the rational surrogate and is strictly stronger than needed for
the `+10` constant at base 2).

Proof: strong induction on `m.natAbs` following sec.3.  Each
stage costs `2 + v` (case `m = 1 mod 4`) or `2 + v + v2`
(case `m = 3 mod 4`, `v, v2` halving counts) and lands at an odd
`u` with `2 ^ (stage cost) * u.natAbs ^ 7 <= m.natAbs ^ 7`
(integer stage-ratio lemmas below; exact mirror
audit/verify_lean_g_steering_length.py).  No probability,
survival-tail, S-cover/StepOnS, Q(B), callback or ChartAsk claim.
-/

namespace CollatzConjecture.SteeringLength

open CollatzConjecture.PairWalkEvenRun
open CollatzConjecture.PairWalkWordCount

/-- Reachability in exactly `L` pair-walk steps. -/
inductive ReachIn : ℕ → ℤ × ℤ → ℤ × ℤ → Prop
  | refl (s : ℤ × ℤ) : ReachIn 0 s s
  | step {n : ℕ} {s t u : ℤ × ℤ} :
      Step s t → ReachIn n t u → ReachIn (n + 1) s u

theorem ReachIn.trans {n m : ℕ} {s t u : ℤ × ℤ}
    (h1 : ReachIn n s t) (h2 : ReachIn m t u) :
    ReachIn (n + m) s u := by
  induction h1 with
  | refl =>
    simpa using h2
  | step h _ ih =>
    have := ReachIn.step h (ih h2)
    rw [Nat.add_right_comm] at this
    exact this

theorem reachIn_one {s t : ℤ × ℤ} (h : Step s t) :
    ReachIn 1 s t :=
  ReachIn.step h (ReachIn.refl t)

theorem ReachIn.toReach {n : ℕ} {s t : ℤ × ℤ}
    (h : ReachIn n s t) : Reach s t := by
  induction h with
  | refl => exact Reach.refl _
  | step hstep _ ih => exact Reach.step hstep ih

/-- Halving at fixed `k` in exactly `v` steps, where
`x = 2 ^ v * u` with `u` odd. -/
theorem halve_in {k x : ℤ} (hx : x ≠ 0) :
    ∃ v : ℕ, ∃ u : ℤ, Odd u ∧ x = 2 ^ v * u
      ∧ ReachIn v (k, x) (k, u) := by
  obtain ⟨v, u, hu, hxu⟩ := exists_pow_mul_odd hx
  refine ⟨v, u, hu, hxu, ?_⟩
  induction v generalizing x with
  | zero =>
    simp at hxu
    rw [hxu]
    exact ReachIn.refl (k, u)
  | succ v ih =>
    have hx2 : x = 2 * (2 ^ v * u) := by
      rw [hxu, pow_succ]
      ring
    have heven : Even x := ⟨2 ^ v * u, by rw [hx2]; ring⟩
    have hdiv : x / 2 = 2 ^ v * u := by
      rw [hx2]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    have hstep : ReachIn 1 (k, x) (k, 2 ^ v * u) := by
      have h := reachIn_one (Step.even_zero (k := k) heven)
      rwa [hdiv] at h
    have hu0 : u ≠ 0 := by
      obtain ⟨s, hs⟩ := hu
      omega
    have hrest := ih (x := 2 ^ v * u)
      (mul_ne_zero (pow_ne_zero v (by norm_num)) hu0) rfl
    have := ReachIn.trans hstep hrest
    rwa [show 1 + v = v + 1 by ring] at this

/-- Stage ratio, `m = 1 mod 4` case: cost `2 + v`, next odd `u`
with `2 ^ v * U = X`, `U <= X`, `4 * X <= 3 * a + 1`, `a >= 5`
implies `2 ^ (2 + v) * U ^ 7 <= a ^ 7`. -/
theorem stage_ratio_one {a U X v : ℕ}
    (hX : 2 ^ v * U = X) (hU : U ≤ X)
    (h4X : 4 * X ≤ 3 * a + 1) (ha : 5 ≤ a) :
    2 ^ (2 + v) * U ^ 7 ≤ a ^ 7 := by
  have hgoal : 2 ^ (2 + v) * U ^ 7 ≤ 4 * X ^ 7 := by
    have heq : 2 ^ (2 + v) * U ^ 7 = 4 * X * U ^ 6 := by
      rw [pow_add]
      have : (2 : ℕ) ^ 2 * 2 ^ v * U ^ 7
          = 4 * (2 ^ v * U) * U ^ 6 := by ring
      rw [this, hX]
    rw [heq]
    have h6 : U ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ (Nat.zero_le _) hU 6
    calc 4 * X * U ^ 6 ≤ 4 * X * X ^ 6 :=
          Nat.mul_le_mul_left _ h6
      _ = 4 * X ^ 7 := by ring
  refine le_trans hgoal ?_
  refine le_of_mul_le_mul_left ?_ (show (0 : ℕ) < 4096 * 5 ^ 7 by positivity)
  calc (4096 * 5 ^ 7) * (4 * X ^ 7) = 5 ^ 7 * (4 * X) ^ 7 := by ring
    _ ≤ 5 ^ 7 * (3 * a + 1) ^ 7 :=
        Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) h4X 7)
    _ = (5 * (3 * a + 1)) ^ 7 := by ring
    _ ≤ (16 * a) ^ 7 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 7
    _ = 16 ^ 7 * a ^ 7 := by ring
    _ ≤ (4096 * 5 ^ 7) * a ^ 7 := by
        apply Nat.mul_le_mul_right
        norm_num

/-- Stage ratio, `m = 3 mod 4` case: cost `2 + v + v2`, next odd
`u2` with `2 ^ v * U = X`, `2 ^ v2 * U2 = Y`, `2 * X <= 3 * a + 1`,
`Y <= U`, `8 * U2 <= 3 * a + 5`, `a >= 3` implies
`2 ^ (2 + v + v2) * U2 ^ 7 <= a ^ 7`. -/
theorem stage_ratio_three {a U U2 X Y v v2 : ℕ}
    (hX : 2 ^ v * U = X) (hY : 2 ^ v2 * U2 = Y)
    (hU : 1 ≤ U) (h2X : 2 * X ≤ 3 * a + 1)
    (hYle : Y ≤ U) (hU2 : 8 * U2 ≤ 3 * a + 5) (ha : 3 ≤ a) :
    2 ^ (2 + v + v2) * U2 ^ 7 ≤ a ^ 7 := by
  refine le_of_mul_le_mul_left ?_ hU
  refine le_of_mul_le_mul_left ?_
    (show (0 : ℕ) < 524288 * 3 ^ 7 by positivity)
  have heq : (524288 * 3 ^ 7) * (U * (2 ^ (2 + v + v2) * U2 ^ 7))
      = 3 ^ 7 * (4 * (2 * X) * Y * (8 * U2) ^ 6) := by
    have hpow : (2 : ℕ) ^ (2 + v + v2) = 4 * 2 ^ v * 2 ^ v2 := by
      rw [pow_add, pow_add]
      ring
    rw [hpow]
    have : U * (4 * 2 ^ v * 2 ^ v2 * U2 ^ 7)
        = 4 * (2 ^ v * U) * (2 ^ v2 * U2) * U2 ^ 6 := by ring
    rw [this, hX, hY]
    ring
  rw [heq]
  calc 3 ^ 7 * (4 * (2 * X) * Y * (8 * U2) ^ 6)
      ≤ 3 ^ 7 * (4 * (3 * a + 1) * U * (3 * a + 5) ^ 6) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul
        · apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ h2X
          · exact hYle
        · exact pow_le_pow_left₀ (Nat.zero_le _) hU2 6
    _ = 4 * U * (3 * (3 * a + 1)) * (3 * (3 * a + 5)) ^ 6 := by ring
    _ ≤ 4 * U * (10 * a) * (14 * a) ^ 6 := by
        apply Nat.mul_le_mul
        · apply Nat.mul_le_mul_left
          omega
        · exact pow_le_pow_left₀ (Nat.zero_le _) (by omega) 6
    _ = (40 * 14 ^ 6) * (U * a ^ 7) := by ring
    _ ≤ (524288 * 3 ^ 7) * (U * a ^ 7) := by
        apply Nat.mul_le_mul_right
        norm_num

/-- natAbs bound helper: `c.natAbs * x.natAbs <= 3 * m.natAbs + d`
when `|c * x| <= 3 * |m| + d`. -/
theorem natAbs_bound_of_abs {c x m : ℤ} {d : ℕ}
    (habs : |(c * x : ℤ)| ≤ 3 * |m| + (d : ℤ)) :
    c.natAbs * x.natAbs ≤ 3 * m.natAbs + d := by
  have hcast : ((c.natAbs * x.natAbs : ℕ) : ℤ)
      ≤ ((3 * m.natAbs + d : ℕ) : ℤ) := by
    push_cast
    rw [← abs_mul]
    exact habs
  exact_mod_cast hcast

/-- Steering length, exponentiated form: every odd `m` reaches
`(2, 0)` from `(2, m)` in `L` steps with `2 ^ L <= 8 * |m| ^ 7`. -/
theorem steering_length_pow : ∀ m : ℤ, Odd m →
    ∃ L : ℕ, ReachIn L (2, m) (2, 0)
      ∧ 2 ^ L ≤ 8 * m.natAbs ^ 7 := by
  intro m
  induction' h : m.natAbs using Nat.strong_induction_on with n ih
    generalizing m
  intro hm
  by_cases h1 : m = 1
  · subst h1
    refine ⟨3, ?_, by rw [← h]; norm_num⟩
    exact ReachIn.step
      (Step.odd_away_low (by norm_num) (by norm_num))
      (ReachIn.step (Step.even_zero (by norm_num))
        (ReachIn.step
          (Step.odd_toward_low (by norm_num) (by norm_num))
          (ReachIn.refl _)))
  by_cases h2 : m = -1
  · subst h2
    refine ⟨3, ?_, by rw [← h]; norm_num⟩
    exact ReachIn.step
      (Step.odd_away_high (by norm_num) (by norm_num))
      (ReachIn.step (Step.even_zero (by norm_num))
        (ReachIn.step
          (Step.odd_toward_high (by norm_num) (by norm_num))
          (ReachIn.refl _)))
  by_cases h3 : m = -3
  · subst h3
    refine ⟨6, ?_, by rw [← h]; norm_num⟩
    exact ReachIn.step
      (Step.odd_away_high (by norm_num) (by norm_num))
      (ReachIn.step
        (Step.odd_toward_high (by norm_num) (by norm_num))
        (ReachIn.step (Step.even_zero (by norm_num))
          (ReachIn.step
            (Step.odd_away_high (by norm_num) (by norm_num))
            (ReachIn.step (Step.even_zero (by norm_num))
              (ReachIn.step
                (Step.odd_toward_high (by norm_num) (by norm_num))
                (ReachIn.refl _))))))
  have ha : 3 ≤ m.natAbs := by
    have habs : 3 ≤ |m| := by
      obtain ⟨t, ht⟩ := hm
      rcases abs_choice m with h' | h'
      · have hnn := abs_nonneg m
        rw [h'] at hnn ⊢
        omega
      · have hnn := abs_nonneg m
        rw [h'] at hnn ⊢
        omega
    have e : ((m.natAbs : ℕ) : ℤ) = |m| := by simp
    have hcast : ((3 : ℕ) : ℤ) ≤ ((m.natAbs : ℕ) : ℤ) := by
      rw [e]
      exact habs
    exact_mod_cast hcast
  have hmod : m % 4 = 1 ∨ m % 4 = 3 := by
    obtain ⟨t, ht⟩ := hm
    omega
  rcases hmod with hmod | hmod
  · -- m = 1 mod 4, m ≠ -3 so |m| >= 5
    obtain ⟨t, ht⟩ : ∃ t : ℤ, m = 4 * t + 1 := ⟨m / 4, by omega⟩
    have ha5 : 5 ≤ m.natAbs := by
      by_contra hlt
      push_neg at hlt
      have h34 : m.natAbs = 3 ∨ m.natAbs = 4 := by omega
      rcases h34 with hna | hna
      · have habs : |m| = 3 := by
          have e : ((m.natAbs : ℕ) : ℤ) = |m| := by simp
          rw [hna] at e
          exact e.symm
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 3)).mp habs with h' | h'
        · omega
        · exact h3 h'
      · have habs : |m| = 4 := by
          have e : ((m.natAbs : ℕ) : ℤ) = |m| := by simp
          rw [hna] at e
          exact e.symm
        obtain ⟨s, hs⟩ := hm
        rcases abs_choice m with h' | h' <;> rw [h'] at habs <;> omega
    have step1 : ReachIn 1 (2, m) (3, 6 * t + 1) := by
      have hstep := reachIn_one
        (Step.odd_away_high (k := 2) (m := m) (by norm_num) hm)
      have he : (3 * m - 1) / 2 = 6 * t + 1 := by omega
      rwa [he] at hstep
    have step2 : ReachIn 1 (3, 6 * t + 1) (2, 3 * t + 1) := by
      have hstep := reachIn_one
        (Step.odd_toward_high (k := (3 : ℤ)) (m := 6 * t + 1)
          (by norm_num) ⟨3 * t, by ring⟩)
      norm_num at hstep ⊢
      convert hstep using 2
      omega
    obtain ⟨v, u, hu, hxu, hhalve⟩ :=
      halve_in (k := 2) (x := 3 * t + 1) (by omega)
    have hU : u.natAbs < n := by
      rw [← h]
      have hle : u.natAbs ≤ (3 * t + 1).natAbs := by
        rw [hxu]
        simp [Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      have h4 : 4 * (3 * t + 1).natAbs ≤ 3 * m.natAbs + 1 := by
        have hh := natAbs_bound_of_abs (c := 4) (x := 3 * t + 1)
          (m := m) (d := 1) (by
            have he : (4 : ℤ) * (3 * t + 1) = 3 * m + 1 := by omega
            rw [he]
            calc |3 * m + 1| ≤ |3 * m| + |(1 : ℤ)| := abs_add_le _ _
              _ = 3 * |m| + 1 := by rw [abs_mul]; norm_num)
        simpa using hh
      omega
    obtain ⟨L, hreach, hbound⟩ := ih _ hU u rfl hu
    refine ⟨2 + v + L, ?_, ?_⟩
    · have hpre : ReachIn (1 + 1 + v) (2, m) (2, u) :=
        ReachIn.trans (ReachIn.trans step1 step2) hhalve
      have := ReachIn.trans hpre hreach
      rwa [show 1 + 1 + v + L = 2 + v + L by ring] at this
    · have hX : 2 ^ v * u.natAbs = (3 * t + 1).natAbs := by
        rw [hxu]
        simp [Int.natAbs_mul, Int.natAbs_pow]
      have hUle : u.natAbs ≤ (3 * t + 1).natAbs := by
        rw [← hX]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      have h4 : 4 * (3 * t + 1).natAbs ≤ 3 * m.natAbs + 1 := by
        have hh := natAbs_bound_of_abs (c := 4) (x := 3 * t + 1)
          (m := m) (d := 1) (by
            have he : (4 : ℤ) * (3 * t + 1) = 3 * m + 1 := by omega
            rw [he]
            calc |3 * m + 1| ≤ |3 * m| + |(1 : ℤ)| := abs_add_le _ _
              _ = 3 * |m| + 1 := by rw [abs_mul]; norm_num)
        simpa using hh
      have hratio := stage_ratio_one hX hUle h4 ha5
      rw [← h]
      calc 2 ^ (2 + v + L) = 2 ^ (2 + v) * 2 ^ L := by
            rw [pow_add]
        _ ≤ 2 ^ (2 + v) * (8 * u.natAbs ^ 7) :=
            Nat.mul_le_mul_left _ hbound
        _ = 8 * (2 ^ (2 + v) * u.natAbs ^ 7) := by ring
        _ ≤ 8 * m.natAbs ^ 7 := Nat.mul_le_mul_left _ hratio
  · -- m = 3 mod 4
    obtain ⟨t, ht⟩ : ∃ t : ℤ, m = 4 * t + 3 := ⟨m / 4, by omega⟩
    have step1 : ReachIn 1 (2, m) (3, 6 * t + 4) := by
      have hstep := reachIn_one
        (Step.odd_away_high (k := 2) (m := m) (by norm_num) hm)
      have he : (3 * m - 1) / 2 = 6 * t + 4 := by omega
      rwa [he] at hstep
    obtain ⟨v, u, hu, hxu, hhalve⟩ :=
      halve_in (k := 3) (x := 6 * t + 4) (by omega)
    have hv1 : 1 ≤ v := by
      by_contra hlt
      interval_cases v
      simp at hxu
      rw [← hxu] at hu
      obtain ⟨s, hs⟩ := hu
      omega
    have hX : 2 ^ v * u.natAbs = (6 * t + 4).natAbs := by
      rw [hxu]
      simp [Int.natAbs_mul, Int.natAbs_pow]
    have h2X : 2 * (6 * t + 4).natAbs ≤ 3 * m.natAbs + 1 := by
      have hh := natAbs_bound_of_abs (c := 2) (x := 6 * t + 4)
        (m := m) (d := 1) (by
          have he : (2 : ℤ) * (6 * t + 4) = 3 * m - 1 := by omega
          rw [he]
          calc |3 * m - 1| ≤ |3 * m| + |(-1 : ℤ)| := abs_add_le _ _
            _ = 3 * |m| + 1 := by rw [abs_mul]; norm_num)
      simpa using hh
    have h4U : 4 * u.natAbs ≤ 3 * m.natAbs + 1 := by
      have hge : 2 * u.natAbs ≤ (6 * t + 4).natAbs := by
        rw [← hX]
        have h2v : 2 ≤ 2 ^ v := by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) hv1
        exact Nat.mul_le_mul_right _ h2v
      omega
    by_cases hu1 : u = -1
    · subst hu1
      have step2 : ReachIn 1 (3, -1) (2, 0) := by
        have hstep := reachIn_one
          (Step.odd_toward_high (k := (3 : ℤ)) (m := (-1 : ℤ))
            (by norm_num) (by norm_num))
        norm_num at hstep ⊢
        exact hstep
      refine ⟨1 + v + 1, ?_, ?_⟩
      · exact ReachIn.trans (ReachIn.trans step1 hhalve) step2
      · have hX1 : (6 * t + 4).natAbs = 2 ^ v := by
          rw [← hX]
          simp
        have hpow : 2 ^ (1 + v + 1) = 4 * (6 * t + 4).natAbs := by
          rw [hX1]
          rw [show 1 + v + 1 = v + 2 by ring, pow_add]
          ring
        rw [hpow, ← h]
        have hle : m.natAbs ≤ m.natAbs ^ 7 :=
          Nat.le_self_pow (by norm_num) _
        omega
    · have step2 : ReachIn 1 (3, u) (2, (u + 1) / 2) := by
        have hstep := reachIn_one
          (Step.odd_toward_high (k := (3 : ℤ)) (m := u)
            (by norm_num) hu)
        norm_num at hstep ⊢
        exact hstep
      obtain ⟨v2, u2, hu2, hyu2, hhalve2⟩ :=
        halve_in (k := 2) (x := (u + 1) / 2) (by
          obtain ⟨s, hs⟩ := hu
          omega)
      have hY : 2 ^ v2 * u2.natAbs = ((u + 1) / 2).natAbs := by
        rw [hyu2]
        simp [Int.natAbs_mul, Int.natAbs_pow]
      have hU2le : u2.natAbs ≤ ((u + 1) / 2).natAbs := by
        rw [← hY]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      have h2Y : 2 * ((u + 1) / 2).natAbs ≤ u.natAbs + 1 := by
        obtain ⟨s, hs⟩ := hu
        have hdiv : (u + 1) / 2 = s + 1 := by omega
        rw [hdiv]
        have htri : |(2 : ℤ) * (s + 1)| ≤ |u| + 1 := by
          have heq : (2 : ℤ) * (s + 1) = u + 1 := by omega
          rw [heq]
          calc |u + 1| ≤ |u| + |(1 : ℤ)| := abs_add_le _ _
            _ = |u| + 1 := by norm_num
        have e1 : ((2 * (s + 1).natAbs : ℕ) : ℤ)
            = |(2 : ℤ) * (s + 1)| := by
          simp [abs_mul]
        have e2 : ((u.natAbs + 1 : ℕ) : ℤ) = |u| + 1 := by
          simp
        have hcast : ((2 * (s + 1).natAbs : ℕ) : ℤ)
            ≤ ((u.natAbs + 1 : ℕ) : ℤ) := by
          rw [e1, e2]
          exact htri
        exact_mod_cast hcast
      have hUpos : 1 ≤ u.natAbs := by
        have h0 : 0 < u.natAbs := by
          rw [Int.natAbs_pos]
          obtain ⟨s, hs⟩ := hu
          omega
        omega
      have hYle : ((u + 1) / 2).natAbs ≤ u.natAbs := by omega
      have h8U2 : 8 * u2.natAbs ≤ 3 * m.natAbs + 5 := by omega
      have hU2lt : u2.natAbs < n := by
        rw [← h]
        omega
      obtain ⟨L, hreach, hbound⟩ := ih _ hU2lt u2 rfl hu2
      refine ⟨2 + v + v2 + L, ?_, ?_⟩
      · have hpre : ReachIn (1 + v + 1 + v2) (2, m) (2, u2) :=
          ReachIn.trans
            (ReachIn.trans (ReachIn.trans step1 hhalve) step2)
            hhalve2
        have := ReachIn.trans hpre hreach
        rwa [show 1 + v + 1 + v2 + L = 2 + v + v2 + L by ring] at this
      · have hratio := stage_ratio_three hX hY hUpos h2X hYle h8U2 ha
        rw [← h]
        calc 2 ^ (2 + v + v2 + L) = 2 ^ (2 + v + v2) * 2 ^ L := by
              rw [pow_add]
          _ ≤ 2 ^ (2 + v + v2) * (8 * u2.natAbs ^ 7) :=
              Nat.mul_le_mul_left _ hbound
          _ = 8 * (2 ^ (2 + v + v2) * u2.natAbs ^ 7) := by ring
          _ ≤ 8 * m.natAbs ^ 7 := Nat.mul_le_mul_left _ hratio

/-- Steering length, delegate form: `L <= 7 * log2 |m| + 10`. -/
theorem steering_length_log {m : ℤ} (hm : Odd m) :
    ∃ L : ℕ, ReachIn L (2, m) (2, 0)
      ∧ L ≤ 7 * Nat.log2 m.natAbs + 10 := by
  obtain ⟨L, hreach, hbound⟩ := steering_length_pow m hm
  refine ⟨L, hreach, ?_⟩
  by_contra hcon
  push_neg at hcon
  have ha : m.natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    obtain ⟨s, hs⟩ := hm
    omega
  have hlt : m.natAbs < 2 * 2 ^ Nat.log2 m.natAbs := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num)
      m.natAbs
    rw [Nat.log2_eq_log_two]
    calc m.natAbs < 2 ^ (Nat.log 2 m.natAbs + 1) := h
      _ = 2 * 2 ^ Nat.log 2 m.natAbs := by
          rw [pow_succ]
          ring
  have hpow7 : m.natAbs ^ 7 < (2 * 2 ^ Nat.log2 m.natAbs) ^ 7 :=
    pow_lt_pow_left₀ hlt (Nat.zero_le _) (by norm_num)
  have hL : 2 ^ (7 * Nat.log2 m.natAbs + 11) ≤ 2 ^ L :=
    pow_le_pow_right₀ (by norm_num) hcon
  have heq : 2 ^ (7 * Nat.log2 m.natAbs + 11)
      = 2048 * (2 ^ Nat.log2 m.natAbs) ^ 7 := by
    rw [pow_add, pow_mul']
    ring
  have heq2 : (2 * 2 ^ Nat.log2 m.natAbs) ^ 7
      = 128 * (2 ^ Nat.log2 m.natAbs) ^ 7 := by ring
  omega

#print axioms ReachIn.trans
#print axioms halve_in
#print axioms stage_ratio_one
#print axioms stage_ratio_three
#print axioms steering_length_pow
#print axioms steering_length_log

end CollatzConjecture.SteeringLength
