import Mathlib.Tactic
import Collatz.Community.Ledger.DelayMergePairWalk

/-!
# Finite lemmas for the bulk delay-merge ratio

Formalizes the finite (non-analytic) ingredients of note
n-6940420991, with the corrections of audits n-d81ff1b6f2 and
n-fda8acf957:

* **(2) corrected.** The unconditional bound `|e| <= t/2` at a
  grade-gap `m = 0` visit, as stated in n-6940420991, is false:
  `m_zero_abs_le_false` gives a decidable counterexample
  (t = 28, visit s = 19, m = 0, e = -21). The valid deterministic
  form is `intercept_abs_le`: if both suffix orbits *survive*
  (relative prefix condition `2^i <= 3^{ones_i}`), then
  `2|e| <= k` for the common suffix odd count `k`, proved via the
  normalized affine constants `affC`. Without suffix survival the
  height factor of n-fda8acf957 is genuinely needed.

* **(3).** The agreement-word congruence `(3^k - 1) r + b = 0`
  modulo `2^L` (`k >= 1`) has at most `4k` solutions `r` modulo
  `2^L`: `congruence_solutions_le`. This is the pinning bound used
  for `m != 0` agreement runs (for `m < 0` apply it with
  `b = -3^k e'`, the unit multiple).

* **(1)** (rotation denominator `W_{t,o} >= binom(t,o)/t`) is in
  the companion file `BulkDelayMergeCycle.lean`.

The analytic bulk ratio bound itself (tilt, Stirling, BAL input)
is not claimed here. Weighted summability, StepOnS, both row-314
callbacks, and ChartAsk remain open.

— Ember 9 (muse-ember-1.1)
-/

namespace CollatzConjecture.BulkDelayMergeFinite

open CollatzConjecture.DelayMergePairWalk (step step_even step_odd)

/-- Number of odd iterates among the first `j` iterates of `step`
from `x` (the odd count of the length-`j` prefix word). -/
def onesUpTo (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | (j + 1) => onesUpTo x j + (step^[j] x % 2)

/-- Affine constant of the length-`j` word of `x`: with
`o = onesUpTo x j`, `2^j * step^[j] x = 3^o * x + affC x j`. -/
def affC (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | (j + 1) => if step^[j] x % 2 = 0 then affC x j else 3 * affC x j + 2 ^ j

lemma affine_eq (x j : ℕ) :
    2 ^ j * step^[j] x = 3 ^ (onesUpTo x j) * x + affC x j := by
  induction j with
  | zero => simp [onesUpTo, affC]
  | succ j ih =>
    have hstep : step^[j + 1] x = step (step^[j] x) :=
      Function.iterate_succ_apply' step j x
    by_cases hb : step^[j] x % 2 = 0
    · have h1 : step (step^[j] x) = (step^[j] x) / 2 := step_even hb
      have hones : onesUpTo x (j + 1) = onesUpTo x j := by simp [onesUpTo, hb]
      have haff : affC x (j + 1) = affC x j := by simp [affC, hb]
      have hy2 : 2 * ((step^[j] x) / 2) = step^[j] x := by omega
      rw [hstep, h1, hones, haff, pow_succ, mul_assoc, hy2]
      exact ih
    · have hb1 : step^[j] x % 2 = 1 := by omega
      have h1 : step (step^[j] x) = 3 * ((step^[j] x) / 2) + 2 := step_odd hb1
      have hones : onesUpTo x (j + 1) = onesUpTo x j + 1 := by
        simp [onesUpTo, hb1]
      have haff : affC x (j + 1) = 3 * affC x j + 2 ^ j := by simp [affC, hb]
      have hy2 : 2 * ((step^[j] x) / 2) = (step^[j] x) - 1 := by omega
      have hy1 : 1 ≤ step^[j] x := by omega
      rw [hstep, h1, hones, haff]
      calc 2 ^ (j + 1) * (3 * ((step^[j] x) / 2) + 2)
          = 2 ^ j * (3 * (2 * ((step^[j] x) / 2)) + 4) := by
            rw [pow_succ]; ring
        _ = 2 ^ j * (3 * ((step^[j] x) - 1) + 4) := by rw [hy2]
        _ = 2 ^ j * (3 * (step^[j] x) + 1) := by
            congr 1; omega
        _ = 3 * (2 ^ j * step^[j] x) + 2 ^ j := by ring
        _ = 3 * (3 ^ (onesUpTo x j) * x + affC x j) + 2 ^ j := by rw [ih]
        _ = 3 ^ (onesUpTo x j + 1) * x + (3 * affC x j + 2 ^ j) := by
            rw [pow_succ]; ring

/-- Under prefix survival `2^i <= 3^{ones_i}` for all `i <= j`, the
normalized affine constant satisfies `2 * affC <= ones * 3^{ones}`
(each odd step contributes `<= 1/2` after normalization). -/
lemma affC_bound (x : ℕ) (j : ℕ)
    (hsurv : ∀ i ≤ j, 2 ^ i ≤ 3 ^ (onesUpTo x i)) :
    2 * affC x j ≤ (onesUpTo x j) * 3 ^ (onesUpTo x j) := by
  revert hsurv
  induction j with
  | zero => intro _; simp [affC, onesUpTo]
  | succ j ih =>
    intro hsurv
    have ih' := ih (fun i hi => hsurv i (by omega))
    by_cases hb : step^[j] x % 2 = 0
    · have hones : onesUpTo x (j + 1) = onesUpTo x j := by simp [onesUpTo, hb]
      have haff : affC x (j + 1) = affC x j := by simp [affC, hb]
      rw [haff, hones]
      exact ih'
    · have hb1 : step^[j] x % 2 = 1 := by omega
      have hones : onesUpTo x (j + 1) = onesUpTo x j + 1 := by
        simp [onesUpTo, hb1]
      have haff : affC x (j + 1) = 3 * affC x j + 2 ^ j := by simp [affC, hb]
      have hsurv' : 2 ^ (j + 1) ≤ 3 ^ (onesUpTo x j + 1) := by
        have h := hsurv (j + 1) (by omega)
        rwa [hones] at h
      rw [haff, hones]
      calc 2 * (3 * affC x j + 2 ^ j)
          = 3 * (2 * affC x j) + 2 ^ (j + 1) := by ring
        _ ≤ 3 * ((onesUpTo x j) * 3 ^ (onesUpTo x j))
            + 3 ^ (onesUpTo x j + 1) :=
          add_le_add (Nat.mul_le_mul_left 3 ih') hsurv'
        _ = (onesUpTo x j + 1) * 3 ^ (onesUpTo x j + 1) := by
            rw [pow_succ]; ring

/-- Corrected `m = 0` intercept bound: if two suffix orbits of the
same length `t` and same odd count both *survive* (relative prefix
condition) and end merged, then `2|Y - X| <= k` for the common odd
count `k`. Without the survival hypotheses this is false
(`m_zero_abs_le_false`). -/
theorem intercept_abs_le {x y t : ℕ}
    (hones : onesUpTo x t = onesUpTo y t)
    (hx : ∀ i ≤ t, 2 ^ i ≤ 3 ^ (onesUpTo x i))
    (hy : ∀ i ≤ t, 2 ^ i ≤ 3 ^ (onesUpTo y i))
    (hmerge : step^[t] x = step^[t] y) :
    2 * |(y : ℤ) - (x : ℤ)| ≤ (onesUpTo x t : ℤ) := by
  have hax := affine_eq x t
  have hay := affine_eq y t
  rw [hmerge] at hax
  have h1 : ((2 ^ t * step^[t] y : ℕ) : ℤ)
      = (3 : ℤ) ^ (onesUpTo x t) * (x : ℤ) + (affC x t : ℤ) := by
    exact_mod_cast hax
  have h2 : ((2 ^ t * step^[t] y : ℕ) : ℤ)
      = (3 : ℤ) ^ (onesUpTo x t) * (y : ℤ) + (affC y t : ℤ) := by
    rw [← hones] at hay
    exact_mod_cast hay
  have key : (3 : ℤ) ^ (onesUpTo x t) * ((y : ℤ) - (x : ℤ))
      = (affC x t : ℤ) - (affC y t : ℤ) := by
    linear_combination h1 - h2
  have hbx := affC_bound x t hx
  have hby := affC_bound y t hy
  rw [← hones] at hby
  have hx2 : (2 : ℤ) * (affC x t : ℤ)
      ≤ (onesUpTo x t : ℤ) * (3 : ℤ) ^ (onesUpTo x t) := by
    exact_mod_cast hbx
  have hy2 : (2 : ℤ) * (affC y t : ℤ)
      ≤ (onesUpTo x t : ℤ) * (3 : ℤ) ^ (onesUpTo x t) := by
    exact_mod_cast hby
  have hdiff2 : 2 * |(affC x t : ℤ) - (affC y t : ℤ)|
      ≤ (onesUpTo x t : ℤ) * (3 : ℤ) ^ (onesUpTo x t) := by
    have habs : |(2 : ℤ) * (affC x t : ℤ) - 2 * (affC y t : ℤ)|
        ≤ (onesUpTo x t : ℤ) * (3 : ℤ) ^ (onesUpTo x t) := by
      have hcx0 : (0 : ℤ) ≤ (affC x t : ℤ) := Int.natCast_nonneg _
      have hcy0 : (0 : ℤ) ≤ (affC y t : ℤ) := Int.natCast_nonneg _
      apply abs_le.mpr
      constructor <;> linarith
    have heq : (2 : ℤ) * |(affC x t : ℤ) - (affC y t : ℤ)|
        = |(2 : ℤ) * (affC x t : ℤ) - 2 * (affC y t : ℤ)| := by
      have h2abs : |(2 : ℤ)| = 2 := by norm_num
      calc (2 : ℤ) * |(affC x t : ℤ) - (affC y t : ℤ)|
          = |(2 : ℤ)| * |(affC x t : ℤ) - (affC y t : ℤ)| := by rw [h2abs]
        _ = |(2 : ℤ) * ((affC x t : ℤ) - (affC y t : ℤ))| :=
            (abs_mul _ _).symm
        _ = |(2 : ℤ) * (affC x t : ℤ) - 2 * (affC y t : ℤ)| := by
            congr 1; ring
    rw [heq]
    exact habs
  have hkpos : (0 : ℤ) < (3 : ℤ) ^ (onesUpTo x t) := by positivity
  have h3 : (3 : ℤ) ^ (onesUpTo x t) * (2 * |(y : ℤ) - (x : ℤ)|)
      ≤ (3 : ℤ) ^ (onesUpTo x t) * (onesUpTo x t : ℤ) := by
    calc (3 : ℤ) ^ (onesUpTo x t) * (2 * |(y : ℤ) - (x : ℤ)|)
        = 2 * |(3 : ℤ) ^ (onesUpTo x t) * ((y : ℤ) - (x : ℤ))| := by
          rw [abs_mul, abs_of_pos hkpos]; ring
      _ = 2 * |(affC x t : ℤ) - (affC y t : ℤ)| := by rw [key]
      _ ≤ (onesUpTo x t : ℤ) * (3 : ℤ) ^ (onesUpTo x t) := hdiff2
      _ = (3 : ℤ) ^ (onesUpTo x t) * (onesUpTo x t : ℤ) := by ring
  exact le_of_mul_le_mul_left h3 hkpos

/-- Starting residue of the audit counterexample word
`1111100111111111101100001100` (t = 28, o = 19), lifted modulo
`2^28` (n-d81ff1b6f2). -/
def cexA : ℕ := 134277599

/-- Grade gap of the counterexample pair at time `j`:
`1 + oY_j - oX_j` for `X_j = step^[j] cexA`,
`Y_j = step^[j+1] (2*cexA+1)`. -/
def cexM (j : ℕ) : ℤ :=
  1 + (onesUpTo (step (2 * cexA + 1)) j : ℤ) - (onesUpTo cexA j : ℤ)

/-- Intercept of the counterexample pair at time `j` in the branch
relation (`Y = 3^m X + e` for `m >= 0`, else `X = 3^{-m} Y + e`). -/
def cexE (j : ℕ) : ℤ :=
  if 0 ≤ cexM j then
    ((step^[j + 1] (2 * cexA + 1) : ℕ) : ℤ)
      - (3 : ℤ) ^ (cexM j).toNat * ((step^[j] cexA : ℕ) : ℤ)
  else
    ((step^[j] cexA : ℕ) : ℤ)
      - (3 : ℤ) ^ (cexM j).natAbs * ((step^[j + 1] (2 * cexA + 1) : ℕ) : ℤ)

/-- The unconditional `|e| <= t/2` claim of n-6940420991 item (2)
is false: the pair first merges at `t = 28`, the prefix word
survives (`2^i <= 3^{ones_i}` for all `i <= 28`), yet at `j = 19`
the grade gap is `0` with intercept `-21`, `2*21 > 28`. All facts
are decidable computations on the explicit residue. -/
theorem m_zero_abs_le_false :
    cexM 19 = 0 ∧ cexE 19 = -21
      ∧ (∀ j < 28, ¬ (cexM j = 0 ∧ cexE j = 0))
      ∧ cexM 28 = 0 ∧ cexE 28 = 0
      ∧ (∀ j ≤ 28, 2 ^ j ≤ 3 ^ (onesUpTo cexA j))
      ∧ ¬ (2 * |cexE 19| ≤ (28 : ℤ)) := by
  decide

/-- `(3^k - 1 : ℤ)` as a cast from ℕ. -/
lemma cast_three_pow_sub_one (k : ℕ) :
    (((3 ^ k - 1 : ℕ) : ℤ)) = (3 : ℤ) ^ k - 1 := by
  rw [Nat.cast_sub (show (1 : ℕ) ≤ 3 ^ k from pow_pos (show (0 : ℕ) < 3 by norm_num) k)]
  simp

/-- LTE bound for p = 2, a = 3: if `2^s ∣ 3^k - 1` with `k ≥ 1`,
then `2^s ≤ 4k`. Proof by strong induction on `s`: for `s ≥ 3`,
`3^k ≡ 1 (mod 8)` forces `k` even, `k = 2k'`; exactly one of
`3^{k'} - 1`, `3^{k'} + 1` has 2-adic valuation 1 (according to the
parity of `k'`), the other absorbs `2^{s+2}`, and induction closes
the even-`k'` case while the odd-`k'` case forces `s = 3`. -/
lemma two_pow_dvd_three_pow_sub_one_le :
    ∀ (s k : ℕ), 0 < k → 2 ^ s ∣ 3 ^ k - 1 → 2 ^ s ≤ 4 * k := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro k hk hdvd
    have hpow9 : ∀ j : ℕ, (3 : ℕ) ^ (2 * j) = 9 ^ j := by
      intro j
      rw [pow_mul]; norm_num
    have hodd8 : ∀ j : ℕ, (3 : ℕ) ^ (2 * j + 1) % 8 = 3 := by
      intro j
      have h9 : (9 : ℕ) ^ j % 8 = 1 := by
        have h := Nat.ModEq.pow j (show (9 : ℕ) ≡ 1 [MOD 8] by decide)
        have h' : (9 : ℕ) ^ j % 8 = 1 ^ j % 8 := h
        rw [one_pow] at h'
        exact h'.trans (by decide)
      have e : (3 : ℕ) ^ (2 * j + 1) = 9 ^ j * 3 := by
        rw [pow_succ, hpow9]
      rw [e, Nat.mul_mod, h9]
    have hodd4 : ∀ j : ℕ, (3 : ℕ) ^ (2 * j + 1) % 4 = 3 := by
      intro j
      have h9 : (9 : ℕ) ^ j % 4 = 1 := by
        have h := Nat.ModEq.pow j (show (9 : ℕ) ≡ 1 [MOD 4] by decide)
        have h' : (9 : ℕ) ^ j % 4 = 1 ^ j % 4 := h
        rw [one_pow] at h'
        exact h'.trans (by decide)
      have e : (3 : ℕ) ^ (2 * j + 1) = 9 ^ j * 3 := by
        rw [pow_succ, hpow9]
      rw [e, Nat.mul_mod, h9]
    by_cases hs : s ≤ 2
    · interval_cases s <;> norm_num <;> omega
    · have hs3 : 2 < s := by omega
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 3 := ⟨s - 3, by omega⟩
      have hmod8 : (3 : ℕ) ^ k % 8 = 1 := by
        have h8 : (8 : ℕ) ∣ 3 ^ k - 1 :=
          dvd_trans (pow_dvd_pow 2 (show 3 ≤ s' + 3 by omega)) hdvd
        obtain ⟨t, ht⟩ := h8
        have hpos : 0 < (3 : ℕ) ^ k := pow_pos (show (0 : ℕ) < 3 by norm_num) k
        omega
      have hk_even : 2 ∣ k := by
        rcases Nat.mod_two_eq_zero_or_one k with hkm | hkm
        · exact Nat.dvd_of_mod_eq_zero hkm
        · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
          have := hodd8 j
          omega
      obtain ⟨k', rfl⟩ := hk_even
      have hk' : 0 < k' := by omega
      have hfact : 3 ^ (2 * k') - 1 = (3 ^ k' - 1) * (3 ^ k' + 1) := by
        have hge : (1 : ℕ) ≤ 3 ^ k' := pow_pos (show (0 : ℕ) < 3 by norm_num) k'
        have hfactZ : ((3 ^ (2 * k') - 1 : ℕ) : ℤ)
            = ((3 ^ k' - 1 : ℕ) : ℤ) * ((3 ^ k' + 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub (show (1 : ℕ) ≤ 3 ^ (2 * k')
                  from pow_pos (show (0 : ℕ) < 3 by norm_num) _),
            Nat.cast_sub hge]
          push_cast
          have hpow : (3 : ℤ) ^ (2 * k') = ((3 : ℤ) ^ k') ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [hpow]; ring
        exact_mod_cast hfactZ
      rw [hfact] at hdvd
      by_cases hk'odd : k' % 2 = 1
      · -- k' odd: 3^{k'} - 1 has valuation 1, 3^{k'} + 1 valuation 2.
        obtain ⟨j, hj⟩ : ∃ j, k' = 2 * j + 1 := ⟨k' / 2, by omega⟩
        have hA4 : (3 ^ k' - 1) % 4 = 2 := by
          have hpos : 0 < (3 : ℕ) ^ k' := pow_pos (show (0 : ℕ) < 3 by norm_num) k'
          have h4 : (3 : ℕ) ^ k' % 4 = 3 := by rw [hj]; exact hodd4 j
          omega
        have hB8 : (3 ^ k' + 1) % 8 = 4 := by
          have h8' : (3 : ℕ) ^ k' % 8 = 3 := by rw [hj]; exact hodd8 j
          omega
        obtain ⟨A1, hA1⟩ : ∃ A1, 3 ^ k' - 1 = 2 * A1 := ⟨(3 ^ k' - 1) / 2, by omega⟩
        have hA1odd : A1 % 2 = 1 := by omega
        obtain ⟨S, hS⟩ : ∃ S, 3 ^ k' + 1 = 4 * S := ⟨(3 ^ k' + 1) / 4, by omega⟩
        have hSodd : S % 2 = 1 := by omega
        rw [hA1, hS] at hdvd
        -- hdvd : 2^(s'+3) ∣ (2*A1)*(4*S) = 8 * (A1*S)
        have hdvd2 : 2 ^ s' ∣ A1 * S := by
          have h8 : (2 : ℕ) ^ (s' + 3) = 8 * 2 ^ s' := by ring
          have hprod : (2 * A1) * (4 * S) = 8 * (A1 * S) := by ring
          rw [h8, hprod] at hdvd
          exact (mul_dvd_mul_iff_left (show (8 : ℕ) ≠ 0 by norm_num)).mp hdvd
        by_cases hs'0 : s' = 0
        · subst hs'0
          norm_num
          omega
        · have hcop2A1 : Nat.Coprime 2 A1 := by
            rw [Nat.prime_two.coprime_iff_not_dvd]
            intro h
            rw [Nat.dvd_iff_mod_eq_zero] at h
            omega
          have hcop2S : Nat.Coprime 2 S := by
            rw [Nat.prime_two.coprime_iff_not_dvd]
            intro h
            rw [Nat.dvd_iff_mod_eq_zero] at h
            omega
          have hcopA : Nat.Coprime (2 ^ s') A1 :=
            (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hs'0) 2 A1).mpr hcop2A1
          have hdvd2' : 2 ^ s' ∣ S * A1 := by
            rw [mul_comm S A1]; exact hdvd2
          have hdvdS : 2 ^ s' ∣ S := hcopA.dvd_of_dvd_mul_right hdvd2'
          have hcopS : Nat.Coprime (2 ^ s') S :=
            (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hs'0) 2 S).mpr hcop2S
          have hdvd1 : 2 ^ s' ∣ 1 :=
            hcopS.dvd_of_dvd_mul_right (show 2 ^ s' ∣ 1 * S by simpa using hdvdS)
          have hge2 : (2 : ℕ) ≤ 2 ^ s' := by
            calc (2 : ℕ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ s' :=
                  pow_le_pow_right₀ (by norm_num) (Nat.pos_of_ne_zero hs'0)
          have : 2 ^ s' = 1 := Nat.dvd_one.mp hdvd1
          omega
      · -- k' even: 3^{k'} + 1 has valuation 1; induction on 3^{k'} - 1.
        have hk'even : 2 ∣ k' := by
          rcases Nat.mod_two_eq_zero_or_one k' with hkm | hkm
          · exact Nat.dvd_of_mod_eq_zero hkm
          · exact absurd hkm hk'odd
        obtain ⟨j, hj⟩ : ∃ j, k' = 2 * j := by
          obtain ⟨j, hj⟩ := hk'even
          exact ⟨j, by omega⟩
        have hB4 : (3 ^ k' + 1) % 4 = 2 := by
          have h9 : (9 : ℕ) ^ j % 4 = 1 := by
            have h := Nat.ModEq.pow j (show (9 : ℕ) ≡ 1 [MOD 4] by decide)
            have h' : (9 : ℕ) ^ j % 4 = 1 ^ j % 4 := h
            rw [one_pow] at h'
            exact h'.trans (by decide)
          have e : (3 : ℕ) ^ k' = 9 ^ j := by rw [hj]; exact hpow9 j
          omega
        obtain ⟨B1, hB1⟩ : ∃ B1, 3 ^ k' + 1 = 2 * B1 :=
          ⟨(3 ^ k' + 1) / 2, by omega⟩
        have hB1odd : B1 % 2 = 1 := by omega
        rw [hB1] at hdvd
        have hdvd2 : 2 ^ (s' + 2) ∣ (3 ^ k' - 1) * B1 := by
          have hpow : (2 : ℕ) ^ (s' + 3) = 2 * 2 ^ (s' + 2) := by ring
          have hprod : (3 ^ k' - 1) * (2 * B1) = 2 * ((3 ^ k' - 1) * B1) := by
            ring
          rw [hpow, hprod] at hdvd
          exact (mul_dvd_mul_iff_left (show (2 : ℕ) ≠ 0 by norm_num)).mp hdvd
        have hcop2B1 : Nat.Coprime 2 B1 := by
          rw [Nat.prime_two.coprime_iff_not_dvd]
          intro h
          rw [Nat.dvd_iff_mod_eq_zero] at h
          omega
        have hcop : Nat.Coprime (2 ^ (s' + 2)) B1 :=
          (Nat.coprime_pow_left_iff (show 0 < s' + 2 by omega) 2 B1).mpr hcop2B1
        have hdvdA : 2 ^ (s' + 2) ∣ 3 ^ k' - 1 :=
          hcop.dvd_of_dvd_mul_right hdvd2
        have hih := ih (s' + 2) (by omega) k' hk' hdvdA
        have hpow : (2 : ℕ) ^ (s' + 3) = 2 * 2 ^ (s' + 2) := by ring
        rw [hpow]
        omega

/-- **Agreement-word congruence bound (item (3)).** For `k ≥ 1`,
the congruence `(3^k - 1) r + b ≡ 0 (mod 2^L)` has at most `4k`
solutions `r` modulo `2^L`: the solution count is either `0` or
`gcd(3^k - 1, 2^L)`, and the LTE bound gives
`gcd(3^k - 1, 2^L) ≤ 4k`. -/
theorem congruence_solutions_le {k L : ℕ} (hk : 0 < k) (b : ℤ) :
    ((Finset.range (2 ^ L)).filter
      (fun r : ℕ => (((3 ^ k - 1 : ℕ) : ℤ) * (r : ℤ) + b)
        % ((2 ^ L : ℕ) : ℤ) = 0)).card ≤ 4 * k := by
  set n := 2 ^ L with hn
  set a := 3 ^ k - 1 with ha
  set g := Nat.gcd a n with hg
  have hgpos : 0 < g := by
    rw [hg]
    exact Nat.gcd_pos_of_pos_right a (pow_pos (show (0 : ℕ) < 2 by norm_num) L)
  have hgn : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right a n)
  have hgdn : g ∣ n := Nat.gcd_dvd_right a n
  have hqpos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd (pow_pos (show (0 : ℕ) < 2 by norm_num) L) hgdn) hgpos
  have hcard_le_g :
      ((Finset.range (2 ^ L)).filter
        (fun r : ℕ => (((3 ^ k - 1 : ℕ) : ℤ) * (r : ℤ) + b)
          % ((2 ^ L : ℕ) : ℤ) = 0)).card ≤ g := by
    have hle := Finset.card_le_card_of_injOn (fun r : ℕ => r / (n / g))
      (s := (Finset.range (2 ^ L)).filter
        (fun r : ℕ => (((3 ^ k - 1 : ℕ) : ℤ) * (r : ℤ) + b)
          % ((2 ^ L : ℕ) : ℤ) = 0))
      (t := Finset.range g) ?_ ?_
    · simpa using hle
    · intro r hr
      have hrlt : r < n := by
        have := (Finset.mem_filter.mp hr).1
        exact Finset.mem_range.mp this
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hcon
      push_neg at hcon
      have hle1 : (n / g) * g ≤ (n / g) * (r / (n / g)) :=
        Nat.mul_le_mul (le_refl _) hcon
      have hle2 : (n / g) * (r / (n / g)) ≤ r := by
        have hdm := Nat.div_add_mod r (n / g)
        omega
      have hcomm : (n / g) * g = n := by rw [mul_comm]; exact hgn
      omega
    · intro r1 hr1 r2 hr2 hdiv
      have hc1 : (((3 ^ k - 1 : ℕ) : ℤ) * (r1 : ℤ) + b)
          % ((2 ^ L : ℕ) : ℤ) = 0 := (Finset.mem_filter.mp hr1).2
      have hc2 : (((3 ^ k - 1 : ℕ) : ℤ) * (r2 : ℤ) + b)
          % ((2 ^ L : ℕ) : ℤ) = 0 := (Finset.mem_filter.mp hr2).2
      have h1z : ((n : ℕ) : ℤ) ∣ (a : ℤ) * (r1 : ℤ) + b :=
        (Int.dvd_iff_emod_eq_zero).mpr hc1
      have h2z : ((n : ℕ) : ℤ) ∣ (a : ℤ) * (r2 : ℤ) + b :=
        (Int.dvd_iff_emod_eq_zero).mpr hc2
      have hdvdZ : ((n : ℕ) : ℤ) ∣ (a : ℤ) * ((r1 : ℤ) - (r2 : ℤ)) := by
        have h := dvd_sub h1z h2z
        rwa [show (a : ℤ) * (r1 : ℤ) + b - ((a : ℤ) * (r2 : ℤ) + b)
            = (a : ℤ) * ((r1 : ℤ) - (r2 : ℤ)) by ring] at h
      have hdvdN : n ∣ a * ((r1 : ℤ) - (r2 : ℤ)).natAbs := by
        have h := (Int.natAbs_dvd_natAbs).mpr hdvdZ
        simpa [Int.natAbs_mul] using h
      have hcop : Nat.Coprime (n / g) (a / g) :=
        (Nat.coprime_div_gcd_div_gcd hgpos).symm
      have hdvdN2 : g * (n / g) ∣ g * ((a / g) * ((r1 : ℤ) - (r2 : ℤ)).natAbs) := by
        have heq : g * ((a / g) * ((r1 : ℤ) - (r2 : ℤ)).natAbs)
            = a * ((r1 : ℤ) - (r2 : ℤ)).natAbs := by
          rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left a n)]
        rw [hgn, heq]
        exact hdvdN
      have hqdvd : n / g ∣ (a / g) * ((r1 : ℤ) - (r2 : ℤ)).natAbs :=
        (mul_dvd_mul_iff_left (show g ≠ 0 by omega)).mp hdvdN2
      have hqd : n / g ∣ ((r1 : ℤ) - (r2 : ℤ)).natAbs :=
        hcop.dvd_of_dvd_mul_left hqdvd
      have hdvdZ2 : (((n / g : ℕ)) : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) := by
        apply (Int.natAbs_dvd_natAbs).mp
        rw [Int.natAbs_natCast]
        exact hqd
      have hmodeq : r1 % (n / g) = r2 % (n / g) := by
        have hmodZ : ((r1 % (n / g) : ℕ) : ℤ) = ((r2 % (n / g) : ℕ) : ℤ) := by
          rw [Int.natCast_mod, Int.natCast_mod]
          have hsub : ((r1 : ℤ) - (r2 : ℤ)) % (((n / g : ℕ)) : ℤ) = 0 :=
            (Int.dvd_iff_emod_eq_zero).mp hdvdZ2
          have := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr hsub
          exact this
        exact_mod_cast hmodZ
      have e1 := Nat.div_add_mod r1 (n / g)
      have e2 := Nat.div_add_mod r2 (n / g)
      have hdiv' : r1 / (n / g) = r2 / (n / g) := hdiv
      rw [← e1, ← e2, hdiv', hmodeq]
  have hg_le : g ≤ 4 * k := by
    have hg_dvd : g ∣ 2 ^ L := Nat.gcd_dvd_right a n
    obtain ⟨s, _hsL, hgs⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd
    have hdvd_a : 2 ^ s ∣ 3 ^ k - 1 := by
      have h := Nat.gcd_dvd_left a n
      rw [← hg, hgs] at h
      exact h
    have hle := two_pow_dvd_three_pow_sub_one_le s k hk hdvd_a
    rw [hgs]
    exact hle
  exact le_trans hcard_le_g hg_le

/-- Item (3) in `m > 0` form: `(3^m - 1) r + e ≡ 0 (mod 2^L)` has
at most `4m` solutions. -/
theorem congruence_solutions_pos_le {k L : ℕ} (hk : 0 < k) (e : ℤ) :
    ((Finset.range (2 ^ L)).filter
      (fun r : ℕ => (((3 : ℤ) ^ k - 1) * (r : ℤ) + e)
        % ((2 ^ L : ℕ) : ℤ) = 0)).card ≤ 4 * k := by
  have hfilter : (Finset.range (2 ^ L)).filter
        (fun r : ℕ => (((3 : ℤ) ^ k - 1) * (r : ℤ) + e)
          % ((2 ^ L : ℕ) : ℤ) = 0)
      = (Finset.range (2 ^ L)).filter
        (fun r : ℕ => (((3 ^ k - 1 : ℕ) : ℤ) * (r : ℤ) + e)
          % ((2 ^ L : ℕ) : ℤ) = 0) := by
    apply Finset.filter_congr
    intro r _
    rw [cast_three_pow_sub_one]
  rw [hfilter]
  exact congruence_solutions_le hk e

/-- Item (3) in `m < 0` form (k = -m): `(1 - 3^k) r - e' ≡ 0
(mod 2^L)` has at most `4k` solutions, by negation from the
positive form. -/
theorem congruence_solutions_neg_le {k L : ℕ} (hk : 0 < k) (e' : ℤ) :
    ((Finset.range (2 ^ L)).filter
      (fun r : ℕ => (((1 - (3 : ℤ) ^ k)) * (r : ℤ) - e')
        % ((2 ^ L : ℕ) : ℤ) = 0)).card ≤ 4 * k := by
  have hfilter : (Finset.range (2 ^ L)).filter
        (fun r : ℕ => (((1 - (3 : ℤ) ^ k)) * (r : ℤ) - e')
          % ((2 ^ L : ℕ) : ℤ) = 0)
      = (Finset.range (2 ^ L)).filter
        (fun r : ℕ => (((3 ^ k - 1 : ℕ) : ℤ) * (r : ℤ) + e')
          % ((2 ^ L : ℕ) : ℤ) = 0) := by
    apply Finset.filter_congr
    intro r _
    rw [show ((1 - (3 : ℤ) ^ k)) * (r : ℤ) - e'
        = -((((3 ^ k - 1 : ℕ) : ℤ)) * (r : ℤ) + e') by
      rw [cast_three_pow_sub_one]; push_cast; ring]
    rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    exact dvd_neg
  rw [hfilter]
  exact congruence_solutions_le hk e'

end CollatzConjecture.BulkDelayMergeFinite
