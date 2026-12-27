import Mathlib

/-!
# Flag-kernel word-following: the 2-adic congruence lemma

Source: thinking-c note `n-1014c67cf8` section 1. Flag kernel
state `(o, o', e)`, `g = 3 + o' - o`, branches `e` even
`(0,0)/(1,1)`, `e` odd `(1,0)/(0,1)`, and the `(g,e)` branch
step case formula of `n-a4582954ea` (same `stepNum`/`stepGE`
as the landed `FlagZeroHazard.lean`; identifying it with a
consumer's kernel definition is the consumer's step).

Proved, for any fixed branch word `w` of length `R` with
entries in `{0,1} x {0,1}` and any starting `g0`:
* each step is affine, `stepNum g e a b = A * e + C` with
  `A` odd (`A` in `{1,3,-1,-3}`), and parity-admissible
  (`Even e` iff `a = b`) implies `stepNum` is even, so the
  halving in `stepGE` is exact;
* there are `M` odd and `B` depending only on `(g0, w)` such
  that every parity-admissible run satisfies
  `2^R * e_R = M * e0 + B` (and `g_R = g0 + sum (b - a)`);
* hence admissible starting values `e0` lie in a unique
  residue class modulo `2^R`;
* shift: if `e0` is admissible then so is `e0 + 2^R * k`,
  and the final `e` shifts by exactly `M * k`;
* cycle phase: if `(g0, e_cyc)` is admissible and the word
  returns it to itself, then `e0` is admissible iff
  `e0 = e_cyc` modulo `2^R`, with final `e = e_cyc + M * k`
  for `e0 = e_cyc + 2^R * k`.

Not proved: reachability of any cycle, occupation/shadowing
mass bounds, averaged hazard, S cover / StepOnS, or Collatz.
No axioms beyond the standard ones.
-/

namespace CollatzConjecture.FlagWordFollowing

/-- Numerator of the `(g,e)` branch step, case formula of
`n-a4582954ea` (as in landed `FlagZeroHazard.lean`). -/
def stepNum (g e a b : ℤ) : ℤ :=
  if g = 0 ∧ g + b - a = -1 then -3 * e + 1
  else if g = -1 ∧ g + b - a = 0 then 1 - e
  else if 0 ≤ g ∧ 0 ≤ g + b - a then
    3 ^ b.toNat * e + b - a * 3 ^ (g + b - a).toNat
  else if g < 0 ∧ g + b - a < 0 then
    3 ^ a.toNat * e + a - b * 3 ^ (-(g + b - a)).toNat
  else 0

/-- The `(g,e)` branch step. -/
def stepGE (g e a b : ℤ) : ℤ × ℤ :=
  (g + b - a, stepNum g e a b / 2)

/-- Affine coefficient of `e` in `stepNum`. -/
def coeffA (g a b : ℤ) : ℤ :=
  if g = 0 ∧ g + b - a = -1 then -3
  else if g = -1 ∧ g + b - a = 0 then -1
  else if 0 ≤ g ∧ 0 ≤ g + b - a then 3 ^ b.toNat
  else if g < 0 ∧ g + b - a < 0 then 3 ^ a.toNat
  else 0

/-- Affine constant term of `stepNum`. -/
def coeffC (g a b : ℤ) : ℤ :=
  if g = 0 ∧ g + b - a = -1 then 1
  else if g = -1 ∧ g + b - a = 0 then 1
  else if 0 ≤ g ∧ 0 ≤ g + b - a then
    b - a * 3 ^ (g + b - a).toNat
  else if g < 0 ∧ g + b - a < 0 then
    a - b * 3 ^ (-(g + b - a)).toNat
  else 0

/-- Run a branch word from a state. -/
def run : List (ℤ × ℤ) → ℤ × ℤ → ℤ × ℤ
  | [], s => s
  | p :: w, s => run w (stepGE s.1 s.2 p.1 p.2)

/-- Parity-admissibility of a word from a state: at each step
`e` is even iff the branch is diagonal (`a = b`). -/
def Admissible : List (ℤ × ℤ) → ℤ × ℤ → Prop
  | [], _ => True
  | p :: w, s =>
      (Even s.2 ↔ p.1 = p.2)
        ∧ Admissible w (stepGE s.1 s.2 p.1 p.2)

theorem odd_three_pow (n : ℕ) : Odd ((3 : ℤ) ^ n) :=
  Odd.pow ⟨1, by norm_num⟩

/-- For branch entries in `{0,1}`, the step numerator is
affine in `e` with odd coefficient: the final `else` case of
the case formula is unreachable. -/
theorem stepNum_affine {g a b : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (e : ℤ) :
    stepNum g e a b = coeffA g a b * e + coeffC g a b
      ∧ Odd (coeffA g a b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    · unfold stepNum coeffA coeffC
      split_ifs with h1 h2 h3 h4
      · exact ⟨by ring, by norm_num⟩
      · exact ⟨by ring, by norm_num⟩
      · exact ⟨by ring, odd_three_pow _⟩
      · exact ⟨by ring, odd_three_pow _⟩
      · exfalso; omega

/-- Parity-admissible steps halve exactly: `stepNum` is even. -/
theorem even_stepNum {g e a b : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hpar : Even e ↔ a = b) :
    Even (stepNum g e a b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have he : Even e := hpar.mpr rfl
    unfold stepNum
    split_ifs with h1 h2 h3 h4 <;>
      (try simp only [Int.toNat_zero, Int.toNat_one, pow_zero, pow_one,
        zero_mul, one_mul, mul_zero, mul_one, zero_sub, sub_zero,
        add_zero, zero_add, add_sub_cancel_right]) <;>
      first
        | (exfalso; obtain ⟨h1a, h1b⟩ := h1; omega)
        | (exfalso; obtain ⟨h2a, h2b⟩ := h2; omega)
        | exact he
        | exact ⟨0, rfl⟩
        | exact Odd.sub_odd (show Odd (1 : ℤ) by norm_num) he
        | exact Odd.sub_odd he (odd_three_pow _)
        | exact Odd.add_odd
            (Odd.mul (show Odd (-3 : ℤ) by norm_num) he)
            (show Odd (1 : ℤ) by norm_num)
        | exact Odd.add_odd
            (Odd.mul (show Odd (3 : ℤ) by norm_num) he)
            (show Odd (1 : ℤ) by norm_num)
        | exact Odd.sub_odd
            (show Odd (3 * e + 1) by
              obtain ⟨k, hk⟩ := he
              exact ⟨3 * k, by omega⟩)
            (odd_three_pow _)
  · have he : Odd e := by
      rcases Int.even_or_odd e with h | h
      · have hcon := hpar.mp h; norm_num at hcon
      · exact h
    unfold stepNum
    split_ifs with h1 h2 h3 h4 <;>
      (try simp only [Int.toNat_zero, Int.toNat_one, pow_zero, pow_one,
        zero_mul, one_mul, mul_zero, mul_one, zero_sub, sub_zero,
        add_zero, zero_add, add_sub_cancel_right]) <;>
      first
        | (exfalso; obtain ⟨h1a, h1b⟩ := h1; omega)
        | (exfalso; obtain ⟨h2a, h2b⟩ := h2; omega)
        | exact he
        | exact ⟨0, rfl⟩
        | exact Odd.sub_odd (show Odd (1 : ℤ) by norm_num) he
        | exact Odd.sub_odd he (odd_three_pow _)
        | exact Odd.add_odd
            (Odd.mul (show Odd (-3 : ℤ) by norm_num) he)
            (show Odd (1 : ℤ) by norm_num)
        | exact Odd.add_odd
            (Odd.mul (show Odd (3 : ℤ) by norm_num) he)
            (show Odd (1 : ℤ) by norm_num)
        | exact Odd.sub_odd
            (show Odd (3 * e + 1) by
              obtain ⟨k, hk⟩ := he
              exact ⟨3 * k, by omega⟩)
            (odd_three_pow _)
  · have he : Odd e := by
      rcases Int.even_or_odd e with h | h
      · have hcon := hpar.mp h; norm_num at hcon
      · exact h
    unfold stepNum
    split_ifs with h1 h2 h3 h4 <;>
      (try simp only [Int.toNat_zero, Int.toNat_one, pow_zero, pow_one,
        zero_mul, one_mul, mul_zero, mul_one, zero_sub, sub_zero,
        add_zero, zero_add, add_sub_cancel_right]) <;>
      first
        | (exfalso; obtain ⟨h1a, h1b⟩ := h1; omega)
        | (exfalso; obtain ⟨h2a, h2b⟩ := h2; omega)
        | exact he
        | exact ⟨0, rfl⟩
        | exact Odd.sub_odd (show Odd (1 : ℤ) by norm_num) he
        | exact Odd.sub_odd he (odd_three_pow _)
        | exact Odd.add_odd
            (Odd.mul (show Odd (-3 : ℤ) by norm_num) he)
            (show Odd (1 : ℤ) by norm_num)
        | exact Odd.add_odd
            (Odd.mul (show Odd (3 : ℤ) by norm_num) he)
            (show Odd (1 : ℤ) by norm_num)
        | exact Odd.sub_odd
            (show Odd (3 * e + 1) by
              obtain ⟨k, hk⟩ := he
              exact ⟨3 * k, by omega⟩)
            (odd_three_pow _)
  · have he : Even e := hpar.mpr rfl
    unfold stepNum
    split_ifs with h1 h2 h3 h4 <;>
      (try simp only [Int.toNat_zero, Int.toNat_one, pow_zero, pow_one,
        zero_mul, one_mul, mul_zero, mul_one, zero_sub, sub_zero,
        add_zero, zero_add, add_sub_cancel_right]) <;>
      first
        | (exfalso; obtain ⟨h1a, h1b⟩ := h1; omega)
        | (exfalso; obtain ⟨h2a, h2b⟩ := h2; omega)
        | exact he
        | exact ⟨0, rfl⟩
        | exact Odd.sub_odd (show Odd (1 : ℤ) by norm_num) he
        | exact Odd.sub_odd he (odd_three_pow _)
        | exact Odd.add_odd
            (Odd.mul (show Odd (-3 : ℤ) by norm_num) he)
            (show Odd (1 : ℤ) by norm_num)
        | exact Odd.add_odd
            (Odd.mul (show Odd (3 : ℤ) by norm_num) he)
            (show Odd (1 : ℤ) by norm_num)
        | exact Odd.sub_odd
            (show Odd (3 * e + 1) by
              obtain ⟨k, hk⟩ := he
              exact ⟨3 * k, by omega⟩)
            (odd_three_pow _)

/-- One admissible step, in exact-halving form. -/
theorem stepGE_snd_mul_two {g e a b : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hpar : Even e ↔ a = b) :
    2 * (stepGE g e a b).2 = coeffA g a b * e + coeffC g a b
      ∧ (stepGE g e a b).1 = g + b - a := by
  obtain ⟨haff, -⟩ := stepNum_affine ha hb e
  obtain ⟨m, hm⟩ := even_stepNum ha hb hpar
  constructor
  · have hdiv : stepNum g e a b / 2 = m := by
      rw [hm]
      omega
    show 2 * (stepNum g e a b / 2) = _
    rw [hdiv]
    linear_combination haff - hm
  · rfl

/-- Main affine form: for a fixed word and starting `g0`
there are `M` odd and `B` (depending only on `g0` and the
word) with `2^R * e_R = M * e0 + B` for every admissible
`e0`, and `g_R = g0 + sum (b - a)`. -/
theorem word_affine : ∀ (w : List (ℤ × ℤ)) (g0 : ℤ),
    (∀ p ∈ w, (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1)) →
    ∃ M B : ℤ, Odd M ∧ ∀ e0 : ℤ,
      Admissible w (g0, e0) →
        (2 : ℤ) ^ w.length * (run w (g0, e0)).2 = M * e0 + B
        ∧ (run w (g0, e0)).1
            = g0 + (w.map (fun p => p.2 - p.1)).sum
  | [], g0, _ => by
      exact ⟨1, 0, by norm_num, fun e0 _ => ⟨by simp [run],
        by simp [run]⟩⟩
  | p :: w, g0, hw => by
      obtain ⟨ha, hb⟩ := hw p List.mem_cons_self
      obtain ⟨M2, B2, hM2, ih'⟩ := word_affine w (g0 + p.2 - p.1)
        (fun q hq => hw q (List.mem_cons_of_mem p hq))
      refine ⟨M2 * coeffA g0 p.1 p.2,
        M2 * coeffC g0 p.1 p.2 + 2 * B2,
        hM2.mul (stepNum_affine ha hb 0).2, fun e0 hadm => ?_⟩
      obtain ⟨hpar, hadm'⟩ := hadm
      have hstep := stepGE_snd_mul_two (g := g0) (e := e0) ha hb hpar
      have hstate : stepGE g0 e0 p.1 p.2
          = (g0 + p.2 - p.1, (stepGE g0 e0 p.1 p.2).2) :=
        Prod.ext hstep.2 rfl
      have hrun : run (p :: w) (g0, e0)
          = run w (g0 + p.2 - p.1, (stepGE g0 e0 p.1 p.2).2) := by
        show run w (stepGE g0 e0 p.1 p.2) = _
        rw [hstate]
      have hadm'' : Admissible w
          (g0 + p.2 - p.1, (stepGE g0 e0 p.1 p.2).2) := by
        have h := hadm'
        rw [hstate] at h
        exact h
      obtain ⟨hmain, hg⟩ := ih' (stepGE g0 e0 p.1 p.2).2 hadm''
      constructor
      · rw [hrun]
        have hlen : (p :: w).length = w.length + 1 := rfl
        rw [hlen, pow_succ]
        calc (2 : ℤ) ^ w.length * 2
              * (run w (g0 + p.2 - p.1,
                  (stepGE g0 e0 p.1 p.2).2)).2
            = 2 * (M2 * (stepGE g0 e0 p.1 p.2).2 + B2) := by
              rw [← hmain]; ring
          _ = M2 * (2 * (stepGE g0 e0 p.1 p.2).2) + 2 * B2 := by
              ring
          _ = M2 * (coeffA g0 p.1 p.2 * e0 + coeffC g0 p.1 p.2)
              + 2 * B2 := by rw [hstep.1]
          _ = M2 * coeffA g0 p.1 p.2 * e0
              + (M2 * coeffC g0 p.1 p.2 + 2 * B2) := by ring
      · rw [hrun, hg]
        simp only [List.map_cons, List.sum_cons]
        ring

/-- Admissible starting values lie in a unique residue class
modulo `2^R`. -/
theorem admissible_unique_mod (w : List (ℤ × ℤ)) (g0 : ℤ)
    (hw : ∀ p ∈ w, (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1))
    {e0 e1 : ℤ}
    (h0 : Admissible w (g0, e0)) (h1 : Admissible w (g0, e1)) :
    e0 ≡ e1 [ZMOD (2 : ℤ) ^ w.length] := by
  obtain ⟨M, B, hM, hmain⟩ := word_affine w g0 hw
  obtain ⟨hmain0, -⟩ := hmain e0 h0
  obtain ⟨hmain1, -⟩ := hmain e1 h1
  have hdvd : (2 : ℤ) ^ w.length ∣ M * (e0 - e1) := by
    refine ⟨(run w (g0, e0)).2 - (run w (g0, e1)).2, ?_⟩
    linear_combination hmain1 - hmain0
  have hcop : IsCoprime ((2 : ℤ) ^ w.length) M := by
    apply IsCoprime.pow_left
    obtain ⟨m, hm⟩ := hM
    exact ⟨-m, 1, by omega⟩
  have hdvd' := hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨k, hk⟩ := hdvd'
  exact Int.modEq_iff_dvd.mpr ⟨-k, by linear_combination -hk⟩

/-- Shift lemma: shifting an admissible start by `2^R * k`
stays admissible, and the final `e` shifts by `M * k` for
some odd `M` (the same `M` as in `word_affine`). -/
theorem admissible_shift : ∀ (w : List (ℤ × ℤ)) (g0 : ℤ),
    (∀ p ∈ w, (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1)) →
    ∀ (e0 : ℤ), Admissible w (g0, e0) → ∀ k : ℤ,
    Admissible w (g0, e0 + (2 : ℤ) ^ w.length * k)
      ∧ ∃ M : ℤ, Odd M
          ∧ run w (g0, e0 + (2 : ℤ) ^ w.length * k)
              = ((run w (g0, e0)).1, (run w (g0, e0)).2 + M * k)
  | [], g0, _, e0, _, k => by
      refine ⟨trivial, 1, by norm_num, ?_⟩
      simp [run]
  | p :: w, g0, hw, e0, h0, k => by
      obtain ⟨ha, hb⟩ := hw p List.mem_cons_self
      obtain ⟨hpar, hadm'⟩ := h0
      have hlen : (p :: w).length = w.length + 1 := rfl
      have hshift_even :
          Even ((2 : ℤ) ^ (p :: w).length * k) := by
        rw [hlen, pow_succ]
        exact ⟨(2 : ℤ) ^ w.length * k, by ring⟩
      have hpar' : Even (e0 + (2 : ℤ) ^ (p :: w).length * k)
          ↔ p.1 = p.2 := by
        constructor
        · intro h
          apply hpar.mp
          obtain ⟨m, hm⟩ := h
          obtain ⟨n, hn⟩ := hshift_even
          exact ⟨m - n, by omega⟩
        · intro h
          obtain ⟨m, hm⟩ := hpar.mpr h
          obtain ⟨n, hn⟩ := hshift_even
          exact ⟨m + n, by omega⟩
      have hstep0 := stepGE_snd_mul_two (g := g0) (e := e0) ha hb hpar
      have hstep1 := stepGE_snd_mul_two (g := g0) ha hb hpar'
      have he' : (stepGE g0 (e0 + (2 : ℤ) ^ (p :: w).length * k)
            p.1 p.2).2
          = (stepGE g0 e0 p.1 p.2).2
            + (2 : ℤ) ^ w.length * (coeffA g0 p.1 p.2 * k) := by
        have hs1 := hstep1.1
        have hpow2 : (2 : ℤ) ^ (p :: w).length
            = 2 ^ w.length * 2 := by
          rw [hlen, pow_succ]
        have h2 : 2 * (stepGE g0
              (e0 + (2 : ℤ) ^ (p :: w).length * k) p.1 p.2).2
            = 2 * ((stepGE g0 e0 p.1 p.2).2
              + (2 : ℤ) ^ w.length * (coeffA g0 p.1 p.2 * k)) := by
          linear_combination hs1 - hstep0.1
            + coeffA g0 p.1 p.2 * k * hpow2
        omega
      have hw' : ∀ q ∈ w,
          (q.1 = 0 ∨ q.1 = 1) ∧ (q.2 = 0 ∨ q.2 = 1) :=
        fun q hq => hw q (List.mem_cons_of_mem p hq)
      have hstate0 : stepGE g0 e0 p.1 p.2
          = (g0 + p.2 - p.1, (stepGE g0 e0 p.1 p.2).2) :=
        Prod.ext hstep0.2 rfl
      have hadm'_state : Admissible w
          (g0 + p.2 - p.1, (stepGE g0 e0 p.1 p.2).2) := by
        have h := hadm'
        rw [hstate0] at h
        exact h
      obtain ⟨hadm_shift, M, hM, hrun_shift⟩ :=
        admissible_shift w (g0 + p.2 - p.1) hw'
          (stepGE g0 e0 p.1 p.2).2 hadm'_state
          (coeffA g0 p.1 p.2 * k)
      have hstate1 : stepGE g0
            (e0 + (2 : ℤ) ^ (p :: w).length * k) p.1 p.2
          = (g0 + p.2 - p.1, (stepGE g0 e0 p.1 p.2).2
            + (2 : ℤ) ^ w.length * (coeffA g0 p.1 p.2 * k)) :=
        Prod.ext hstep1.2 he'
      constructor
      · refine ⟨hpar', ?_⟩
        show Admissible w (stepGE g0
          (e0 + (2 : ℤ) ^ (p :: w).length * k) p.1 p.2)
        rw [hstate1]
        exact hadm_shift
      · refine ⟨M * coeffA g0 p.1 p.2,
          hM.mul (stepNum_affine ha hb 0).2, ?_⟩
        show run w (stepGE g0
            (e0 + (2 : ℤ) ^ (p :: w).length * k) p.1 p.2)
          = ((run (p :: w) (g0, e0)).1,
              (run (p :: w) (g0, e0)).2
                + M * coeffA g0 p.1 p.2 * k)
        rw [hstate1, hrun_shift]
        show _ = ((run w (stepGE g0 e0 p.1 p.2)).1,
          (run w (stepGE g0 e0 p.1 p.2)).2
            + M * coeffA g0 p.1 p.2 * k)
        rw [hstate0]
        congr 1
        ring

/-- Cycle phase: if `(g0, e_cyc)` is admissible and the word
returns it to itself, admissibility of `e0` is exactly the
congruence `e0 = e_cyc` modulo `2^R`, and the final state is
`(g0, e_cyc + M * k)` for `e0 = e_cyc + 2^R * k`, `M` odd. -/
theorem cycle_phase (w : List (ℤ × ℤ)) (g0 e_cyc : ℤ)
    (hw : ∀ p ∈ w, (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1))
    (hcyc_adm : Admissible w (g0, e_cyc))
    (hcyc_run : run w (g0, e_cyc) = (g0, e_cyc)) (e0 : ℤ) :
    (Admissible w (g0, e0)
      ↔ e0 ≡ e_cyc [ZMOD (2 : ℤ) ^ w.length])
    ∧ ∀ k : ℤ, e0 = e_cyc + (2 : ℤ) ^ w.length * k →
        Admissible w (g0, e0)
        ∧ ∃ M : ℤ, Odd M ∧ run w (g0, e0) = (g0, e_cyc + M * k) := by
  constructor
  · constructor
    · intro h0
      exact admissible_unique_mod w g0 hw h0 hcyc_adm
    · intro hcong
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcong
      have he0 : e0 = e_cyc + (2 : ℤ) ^ w.length * (-k) := by
        linear_combination -hk
      rw [he0]
      exact (admissible_shift w g0 hw e_cyc hcyc_adm (-k)).1
  · intro k hk
    rw [hk]
    obtain ⟨hadm, M, hM, hrun⟩ :=
      admissible_shift w g0 hw e_cyc hcyc_adm k
    refine ⟨hadm, M, hM, ?_⟩
    rw [hrun, hcyc_run]

end CollatzConjecture.FlagWordFollowing
