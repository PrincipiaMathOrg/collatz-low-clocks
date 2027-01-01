import Mathlib
import Collatz.Community.Ledger.PairWalkEvenRun

/-! Pair-walk word count and named Lyapunov function Z
(delegate lean-639936d738ca, stage 2; source n-cc7d2be746).
Stage 1 (PairWalkEvenRun, landed) proved Bhat matching, v2-drop,
first mismatch, abstract-weight Lyapunov rows and steering.
Here: (a) the number of p-words of length L keeping m even at every
step is at most 2^(v2 C) for C = 2^v * w, w odd, v >= 1, for every
starting m and every L (in particular for C = C_k, k != 2, with
v = v2(C_k)); (b) the named Z k m = 3^(-|k-2|/2) * sqrt|m| satisfies
the one-step Lyapunov bound with rho = (1/sqrt2 + sqrt(3/2))/2 in the
even case and in all odd cases (toward/away successors), including
k = 2. No probability or hitting claim is made here. -/

namespace CollatzConjecture.PairWalkWordCount

open CollatzConjecture.PairWalkEvenRun

/-- Number of p-words of length `L` keeping the pair-walk second
coordinate even at every step, starting from `m`, with even-step
successors `m / 2` (p = 0) and `(3 * m + C) / 2` (p = 1). -/
def wordCount (C : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 1
  | L + 1, m =>
      if Even m then wordCount C L (m / 2) + wordCount C L ((3 * m + C) / 2)
      else 0

theorem wordCount_zero (C m : ℤ) : wordCount C 0 m = 1 := rfl

theorem wordCount_succ (C : ℤ) (L : ℕ) (m : ℤ) :
    wordCount C (L + 1) m =
      if Even m then wordCount C L (m / 2) + wordCount C L ((3 * m + C) / 2)
      else 0 := rfl

/-- Trivial bound: at most `2 ^ L` words of length `L`. -/
theorem wordCount_le_pow (C : ℤ) : ∀ (L : ℕ) (m : ℤ),
    wordCount C L m ≤ 2 ^ L := by
  intro L
  induction L with
  | zero => intro m; simp [wordCount_zero]
  | succ L ih =>
      intro m
      rw [wordCount_succ]
      split_ifs with hm
      · have h1 := ih (m / 2)
        have h2 := ih ((3 * m + C) / 2)
        rw [pow_succ]
        omega
      · exact Nat.zero_le _

/-- Every nonzero integer is `2 ^ j * u` with `u` odd. -/
theorem exists_pow_mul_odd {m : ℤ} (hm : m ≠ 0) :
    ∃ j : ℕ, ∃ u : ℤ, Odd u ∧ m = 2 ^ j * u := by
  induction' h : m.natAbs using Nat.strong_induction_on with n ih
    generalizing m
  by_cases hodd : Odd m
  · exact ⟨0, m, hodd, by simp⟩
  · have heven : Even m := Int.not_odd_iff_even.mp hodd
    have hne : m / 2 ≠ 0 := by
      intro h0
      obtain ⟨t, ht⟩ := heven
      omega
    have hlt : (m / 2).natAbs < n := by
      rw [← h]
      have habs : |(m / 2 : ℤ)| < |m| := by
        obtain ⟨t, ht⟩ := heven
        have hdiv : m / 2 = t := by omega
        have habsm : |m| = 2 * |t| := by
          rw [ht, show t + t = 2 * t by ring, abs_mul]
          norm_num
        have ht0 : t ≠ 0 := by
          intro h0
          apply hm
          omega
        rw [hdiv, habsm]
        have hpos : 0 < |t| := abs_pos.mpr ht0
        omega
      have hcast : ((m / 2).natAbs : ℤ) < (m.natAbs : ℤ) := by
        simpa using habs
      exact_mod_cast hcast
    obtain ⟨j, u, hu, hm2⟩ := ih _ hlt hne rfl
    refine ⟨j + 1, u, hu, ?_⟩
    have hfact : (2 : ℤ) ^ (j + 1) * u = 2 * (2 ^ j * u) := by
      rw [pow_succ]
      ring
    obtain ⟨t, ht⟩ := heven
    have hdiv : m / 2 = t := by omega
    rw [hdiv] at hm2
    omega

/-- Low valuation: if `m = 2 ^ j * u`, `u` odd, `j < v` where
`C = 2 ^ v * w`, then no word of length `L > j` keeps `m` even at
every step: the valuation drops by exactly one at each step,
whichever p is chosen. -/
theorem wordCount_eq_zero_of_low {C : ℤ} {v : ℕ} {w : ℤ}
    (hC : C = 2 ^ v * w) :
    ∀ (L j : ℕ) (m u : ℤ), Odd u → j < v → m = 2 ^ j * u → j < L →
      wordCount C L m = 0 := by
  intro L
  induction L with
  | zero => intro j m u _ _ _ hjL; omega
  | succ L ih =>
      intro j m u hu hjv hm hjL
      rw [wordCount_succ]
      by_cases heven : Even m
      · rw [if_pos heven]
        have hj : 1 ≤ j := by
          by_contra hj0
          push_neg at hj0
          interval_cases j
          simp at hm
          rw [hm] at heven
          exact Int.not_even_iff_odd.mpr hu heven
        have hs0 : m / 2 = 2 ^ (j - 1) * u := by
          have hfact : m = 2 * (2 ^ (j - 1) * u) := by
            rw [hm]
            have hj' : (2 : ℤ) ^ j = 2 * 2 ^ (j - 1) := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega]
              rw [pow_succ]
              ring
            rw [hj']
            ring
          omega
        obtain ⟨u', hu', hs1⟩ :=
          val_drop (A := 3) (by norm_num) hu hj hjv hm hC
        rw [hs0, hs1, ih (j - 1) _ u hu (by omega) rfl (by omega),
          ih (j - 1) _ u' hu' (by omega) rfl (by omega)]
      · rw [if_neg heven]

/-- Word-count bound (delegate (a)): for `C = 2 ^ v * w` with `w` odd
and `v >= 1`, the number of p-words of length `L` keeping `m` even at
every step is at most `2 ^ v`, for every starting `m` and every `L`.
Proof: if `v2(m) < v` the count vanishes for `L > v2(m)` and is at
most `2 ^ L` otherwise; if `2 ^ v` divides `m`, exactly one successor
keeps `2 ^ v` divisibility (the matching choice) and the other has
valuation exactly `v - 1`, so contributes nothing once `L >= v` and
at most `2 ^ L` before that. -/
theorem wordCount_le {C : ℤ} {v : ℕ} {w : ℤ} (hv : 1 ≤ v)
    (hw : Odd w) (hC : C = 2 ^ v * w) :
    ∀ (L : ℕ) (m : ℤ), wordCount C L m ≤ 2 ^ v := by
  intro L
  induction L with
  | zero =>
      intro m
      rw [wordCount_zero]
      exact Nat.one_le_two_pow
  | succ L ih =>
      intro m
      rw [wordCount_succ]
      by_cases heven : Even m
      · rw [if_pos heven]
        -- Either v2(m) < v (low case) or 2^v divides m.
        by_cases hm0 : m = 0
        · -- m = 0 = 2^v * 0, handled by the divisibility case below.
          have ht : ∃ t : ℤ, m = 2 ^ v * t := ⟨0, by rw [hm0]; ring⟩
          obtain ⟨t, ht⟩ := ht
          -- fall through to common argument via the t-case code
          -- (duplicated by the `rcases` below through `have key`)
          have key : wordCount C L (m / 2)
              + wordCount C L ((3 * m + C) / 2) ≤ 2 ^ v := by
            -- see divisibility argument
            have hdiv2 : ∀ X : ℤ, (2 ^ v * X) / 2 = 2 ^ (v - 1) * X := by
              intro X
              have hfact : (2 : ℤ) ^ v * X = 2 * (2 ^ (v - 1) * X) := by
                have hv' : (2 : ℤ) ^ v = 2 * 2 ^ (v - 1) := by
                  conv_lhs => rw [show v = (v - 1) + 1 by omega]
                  rw [pow_succ]
                  ring
                rw [hv']
                ring
              rw [hfact]
              omega
            have hs0 : m / 2 = 2 ^ (v - 1) * t := by
              rw [ht]
              exact hdiv2 t
            have hs1 : (3 * m + C) / 2 = 2 ^ (v - 1) * (3 * t + w) := by
              have hnum : 3 * m + C = 2 ^ v * (3 * t + w) := by
                rw [ht, hC]
                ring
              rw [hnum]
              exact hdiv2 _
            by_cases htpar : Even t
            · -- p = 0 matches: m / 2 = 2^v * (t / 2); p = 1 mismatches.
              obtain ⟨s, hs⟩ := htpar
              have hgood : m / 2 = 2 ^ v * s := by
                rw [hs0, hs]
                have hfact : (2 : ℤ) ^ (v - 1) * (s + s) = 2 ^ v * s := by
                  have hv' : (2 : ℤ) ^ v = 2 * 2 ^ (v - 1) := by
                    conv_lhs => rw [show v = (v - 1) + 1 by omega]
                    rw [pow_succ]
                    ring
                  rw [hv']
                  ring
                exact hfact
              have hbad_odd : Odd (3 * t + w) := by
                obtain ⟨r, hr⟩ := hw
                exact ⟨3 * s + r, by omega⟩
              have hgood_bound : wordCount C L (m / 2) ≤ 2 ^ v := ih _
              have hgood_triv : wordCount C L (m / 2) ≤ 2 ^ L :=
                wordCount_le_pow C L _
              have hbad_bound : wordCount C L ((3 * m + C) / 2)
                  ≤ if L < v then 2 ^ L else 0 := by
                by_cases hLv : L < v
                · rw [if_pos hLv]
                  exact wordCount_le_pow C L _
                · rw [if_neg hLv]
                  have hzero : wordCount C L ((3 * m + C) / 2) = 0 := by
                    rw [hs1]
                    exact wordCount_eq_zero_of_low hC L (v - 1) _ _
                      hbad_odd (by omega) rfl (by omega)
                  omega
              by_cases hLv : L < v
              · rw [if_pos hLv] at hbad_bound
                have hpow : 2 ^ L + 2 ^ L ≤ 2 ^ v := by
                  have h1 : (2 : ℕ) ^ (L + 1) ≤ 2 ^ v :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
                  rw [pow_succ] at h1
                  omega
                omega
              · rw [if_neg hLv] at hbad_bound
                omega
            · -- p = 1 matches; p = 0 mismatches (t odd).
              have htodd : Odd t := Int.not_even_iff_odd.mp htpar
              obtain ⟨s, hs⟩ := htodd
              obtain ⟨r, hr⟩ := hw
              have hgood : (3 * m + C) / 2 = 2 ^ v * (3 * s + r + 2) := by
                rw [hs1]
                have hfact : (2 : ℤ) ^ (v - 1) * (3 * t + w)
                    = 2 ^ v * (3 * s + r + 2) := by
                  have hv' : (2 : ℤ) ^ v = 2 * 2 ^ (v - 1) := by
                    conv_lhs => rw [show v = (v - 1) + 1 by omega]
                    rw [pow_succ]
                    ring
                  rw [hv']
                  have htw : 3 * t + w = 2 * (3 * s + r + 2) := by omega
                  rw [htw]
                  ring
                exact hfact
              have hgood_bound : wordCount C L ((3 * m + C) / 2) ≤ 2 ^ v :=
                ih _
              have hgood_triv : wordCount C L ((3 * m + C) / 2) ≤ 2 ^ L :=
                wordCount_le_pow C L _
              have hbad_bound : wordCount C L (m / 2)
                  ≤ if L < v then 2 ^ L else 0 := by
                by_cases hLv : L < v
                · rw [if_pos hLv]
                  exact wordCount_le_pow C L _
                · rw [if_neg hLv]
                  have hzero : wordCount C L (m / 2) = 0 := by
                    rw [hs0]
                    exact wordCount_eq_zero_of_low hC L (v - 1) _ _
                      ⟨s, hs⟩ (by omega) rfl (by omega)
                  omega
              by_cases hLv : L < v
              · rw [if_pos hLv] at hbad_bound
                have hpow : 2 ^ L + 2 ^ L ≤ 2 ^ v := by
                  have h1 : (2 : ℕ) ^ (L + 1) ≤ 2 ^ v :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
                  rw [pow_succ] at h1
                  omega
                omega
              · rw [if_neg hLv] at hbad_bound
                omega
          exact key
        · obtain ⟨j, u, hu, hm⟩ := exists_pow_mul_odd hm0
          by_cases hjv : j < v
          · by_cases hjL : j < L + 1
            · have hzero : wordCount C (L + 1) m = 0 :=
                wordCount_eq_zero_of_low hC (L + 1) j m u hu hjv hm hjL
              rw [wordCount_succ, if_pos heven] at hzero
              have hpos : (0 : ℕ) < 2 ^ v := by positivity
              omega
            · have htriv : wordCount C (L + 1) m ≤ 2 ^ (L + 1) :=
                wordCount_le_pow C (L + 1) m
              have hpow : (2 : ℕ) ^ (L + 1) ≤ 2 ^ v :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
              rw [wordCount_succ, if_pos heven] at htriv
              omega
          · -- v ≤ j, so 2^v divides m; same divisibility argument.
            have ht : ∃ t : ℤ, m = 2 ^ v * t := by
              refine ⟨2 ^ (j - v) * u, ?_⟩
              rw [hm, ← mul_assoc, ← pow_add]
              congr 2
              omega
            obtain ⟨t, ht⟩ := ht
            have hdiv2 : ∀ X : ℤ, (2 ^ v * X) / 2 = 2 ^ (v - 1) * X := by
              intro X
              have hfact : (2 : ℤ) ^ v * X = 2 * (2 ^ (v - 1) * X) := by
                have hv' : (2 : ℤ) ^ v = 2 * 2 ^ (v - 1) := by
                  conv_lhs => rw [show v = (v - 1) + 1 by omega]
                  rw [pow_succ]
                  ring
                rw [hv']
                ring
              rw [hfact]
              omega
            have hs0 : m / 2 = 2 ^ (v - 1) * t := by
              rw [ht]
              exact hdiv2 t
            have hs1 : (3 * m + C) / 2 = 2 ^ (v - 1) * (3 * t + w) := by
              have hnum : 3 * m + C = 2 ^ v * (3 * t + w) := by
                rw [ht, hC]
                ring
              rw [hnum]
              exact hdiv2 _
            by_cases htpar : Even t
            · obtain ⟨s, hs⟩ := htpar
              have hbad_odd : Odd (3 * t + w) := by
                obtain ⟨r, hr⟩ := hw
                exact ⟨3 * s + r, by omega⟩
              have hgood_bound : wordCount C L (m / 2) ≤ 2 ^ v := ih _
              have hgood_triv : wordCount C L (m / 2) ≤ 2 ^ L :=
                wordCount_le_pow C L _
              have hbad_bound : wordCount C L ((3 * m + C) / 2)
                  ≤ if L < v then 2 ^ L else 0 := by
                by_cases hLv : L < v
                · rw [if_pos hLv]
                  exact wordCount_le_pow C L _
                · rw [if_neg hLv]
                  have hzero : wordCount C L ((3 * m + C) / 2) = 0 := by
                    rw [hs1]
                    exact wordCount_eq_zero_of_low hC L (v - 1) _ _
                      hbad_odd (by omega) rfl (by omega)
                  omega
              by_cases hLv : L < v
              · rw [if_pos hLv] at hbad_bound
                have hpow : 2 ^ L + 2 ^ L ≤ 2 ^ v := by
                  have h1 : (2 : ℕ) ^ (L + 1) ≤ 2 ^ v :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
                  rw [pow_succ] at h1
                  omega
                omega
              · rw [if_neg hLv] at hbad_bound
                omega
            · have htodd : Odd t := Int.not_even_iff_odd.mp htpar
              have hgood_bound : wordCount C L ((3 * m + C) / 2) ≤ 2 ^ v :=
                ih _
              have hgood_triv : wordCount C L ((3 * m + C) / 2) ≤ 2 ^ L :=
                wordCount_le_pow C L _
              have hbad_bound : wordCount C L (m / 2)
                  ≤ if L < v then 2 ^ L else 0 := by
                by_cases hLv : L < v
                · rw [if_pos hLv]
                  exact wordCount_le_pow C L _
                · rw [if_neg hLv]
                  have hzero : wordCount C L (m / 2) = 0 := by
                    rw [hs0]
                    exact wordCount_eq_zero_of_low hC L (v - 1) _ _
                      htodd (by omega) rfl (by omega)
                  omega
              by_cases hLv : L < v
              · rw [if_pos hLv] at hbad_bound
                have hpow : 2 ^ L + 2 ^ L ≤ 2 ^ v := by
                  have h1 : (2 : ℕ) ^ (L + 1) ≤ 2 ^ v :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
                  rw [pow_succ] at h1
                  omega
                omega
              · rw [if_neg hLv] at hbad_bound
                omega
      · rw [if_neg heven]
        exact Nat.zero_le _

/-- Word-count bound at `C = C_k`, `k != 2`: there is a `v >= 1`
(namely `v = v2 (C_k)`) such that every starting `m` and length `L`
admit at most `2 ^ v` even-keeping p-words. -/
theorem wordCount_Ck_le {k : ℤ} (hk : k ≠ 2) :
    ∃ v : ℕ, 1 ≤ v ∧ ∀ (L : ℕ) (m : ℤ), wordCount (Ck k) L m ≤ 2 ^ v := by
  obtain ⟨j, u, hu, hm⟩ := exists_pow_mul_odd (Ck_ne_zero_of_ne_two hk)
  refine ⟨j, ?_, fun L m => wordCount_le ?_ hu hm L m⟩
  · by_contra hj
    push_neg at hj
    interval_cases j
    simp at hm
    have heven := Ck_even k
    rw [hm] at heven
    exact Int.not_even_iff_odd.mpr hu heven
  · by_contra hj
    push_neg at hj
    interval_cases j
    simp at hm
    have heven := Ck_even k
    rw [hm] at heven
    exact Int.not_even_iff_odd.mpr hu heven

/-- Lyapunov weight `3^(-|k-2|/2)`, as `(sqrt 3)^(-|k-2|)`. -/
noncomputable def Zweight (k : ℤ) : ℝ :=
  ((Real.sqrt 3) ^ |k - 2|.toNat)⁻¹

/-- Named Lyapunov function `Z k m = 3^(-|k-2|/2) * sqrt|m|`
(delegate (b)); see `Z_sq` for the squared identification
`Z k m ^ 2 = |m| / 3^|k-2|`. -/
noncomputable def Z (k m : ℤ) : ℝ :=
  Zweight k * Real.sqrt |(m : ℝ)|

theorem Zweight_pos (k : ℤ) : 0 < Zweight k := by
  unfold Zweight
  exact inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr (by norm_num)) _)

theorem Zweight_nonneg (k : ℤ) : 0 ≤ Zweight k :=
  le_of_lt (Zweight_pos k)

theorem Zweight_le_one (k : ℤ) : Zweight k ≤ 1 := by
  unfold Zweight
  apply inv_le_one_of_one_le₀
  apply one_le_pow₀
  have h : Real.sqrt 1 ≤ Real.sqrt 3 :=
    Real.sqrt_le_sqrt (by norm_num)
  simpa using h

theorem Z_nonneg (k m : ℤ) : 0 ≤ Z k m :=
  mul_nonneg (Zweight_nonneg k) (Real.sqrt_nonneg _)

/-- `(Zweight k)^2 * 3^|k-2| = 1`: the weight squared is
`3^(-|k-2|)`. -/
theorem Zweight_sq_mul (k : ℤ) :
    (Zweight k) ^ 2 * (3 : ℝ) ^ |k - 2|.toNat = 1 := by
  have hpow : ((Real.sqrt 3) ^ |k - 2|.toNat) ^ 2
      = (3 : ℝ) ^ |k - 2|.toNat := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold Zweight
  rw [inv_pow, hpow]
  exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))

/-- Squared identification of `Z`: `Z k m ^ 2 = |m| / 3^|k-2|`,
so `Z` is `sqrt|m| * 3^(-|k-2|/2)` (with `Z_nonneg`). -/
theorem Z_sq (k m : ℤ) :
    (Z k m) ^ 2 = |(m : ℝ)| / (3 : ℝ) ^ |k - 2|.toNat := by
  have hw2 : (Zweight k) ^ 2 = ((3 : ℝ) ^ |k - 2|.toNat)⁻¹ :=
    eq_inv_of_mul_eq_one_left (Zweight_sq_mul k)
  unfold Z
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), hw2]
  rw [div_eq_mul_inv, mul_comm]

/-- Weight ratio toward `k = 2`: exponent drops by one. -/
theorem Zweight_of_exp_pred {k k' : ℤ}
    (h : |k' - 2|.toNat = |k - 2|.toNat - 1) (hn : 1 ≤ |k - 2|.toNat) :
    Zweight k' = Real.sqrt 3 * Zweight k := by
  unfold Zweight
  rw [h]
  have hpow : (Real.sqrt 3) ^ |k - 2|.toNat
      = Real.sqrt 3 * (Real.sqrt 3) ^ (|k - 2|.toNat - 1) := by
    conv_lhs => rw [show |k - 2|.toNat = (|k - 2|.toNat - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [hpow, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3))),
    one_mul]

/-- Weight ratio away from `k = 2`: exponent rises by one. -/
theorem Zweight_of_exp_succ {k k' : ℤ}
    (h : |k' - 2|.toNat = |k - 2|.toNat + 1) :
    Zweight k' = Zweight k / Real.sqrt 3 := by
  unfold Zweight
  rw [h, pow_succ, mul_inv, div_eq_mul_inv]

/-- Cast bound helper: `|a / 2| ≤ B / 2` from `|a| ≤ B`, `2 ∣ a`. -/
theorem abs_cast_div_two_le {a : ℤ} {B : ℝ} (hdvd : (2 : ℤ) ∣ a)
    (h : |(a : ℝ)| ≤ B) : |((a / 2 : ℤ) : ℝ)| ≤ B / 2 := by
  have hcast : ((a / 2 : ℤ) : ℝ) = (a : ℝ) / 2 := by
    rw [Int.cast_div hdvd (by norm_num)]
    norm_num
  rw [hcast, abs_div]
  norm_num
  linarith [h]

/-- Lyapunov one-step for named `Z`, even `m` (delegate (b), even
row): average over the two even successors at fixed `k`. -/
theorem lyapunov_Z_even {k m : ℤ} (hm : Even m) :
    (Z k (m / 2) + Z k ((3 * m + Ck k) / 2)) / 2
      ≤ ((1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2) * Z k m
        + 1 / (2 * Real.sqrt 2) := by
  have h := lyapunov_even_Ck (Zweight_nonneg k) hm
    (le_of_eq (Zweight_sq_mul k))
  unfold Z
  exact h

/-- Lyapunov one-step for named `Z`, odd `m`, `k < 2`: toward
successor `(k+1, (m - 3^(1-k)) / 2)`, away successor
`(k-1, (3m + 1) / 2)`. -/
theorem lyapunov_Z_odd_low {k m : ℤ} (hk : k < 2) (hm : Odd m) :
    (Z (k + 1) ((m - 3 ^ (1 - k).toNat) / 2)
        + Z (k - 1) ((3 * m + 1) / 2)) / 2
      ≤ ((1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2) * Z k m
        + 1 / Real.sqrt 2 := by
  have habs : |k - 2| = 2 - k := by
    rw [abs_of_neg (by omega : k - 2 < 0)]; ring
  have hn : 1 ≤ |k - 2|.toNat := by rw [habs]; omega
  have hexp_toward : |(k + 1) - 2|.toNat = |k - 2|.toNat - 1 := by
    have h1 : |(k + 1) - 2| = 1 - k := by
      rw [show k + 1 - 2 = k - 1 by ring, abs_of_nonpos (by omega)]; ring
    rw [h1, habs]; omega
  have hexp_away : |(k - 1) - 2|.toNat = |k - 2|.toNat + 1 := by
    have h1 : |(k - 1) - 2| = 3 - k := by
      rw [show k - 1 - 2 = k - 3 by ring, abs_of_neg (by omega)]; ring
    rw [h1, habs]; omega
  have hw_toward : Zweight (k + 1) = Real.sqrt 3 * Zweight k :=
    Zweight_of_exp_pred hexp_toward hn
  have hw_away : Zweight (k - 1) = Zweight k / Real.sqrt 3 :=
    Zweight_of_exp_succ hexp_away
  have hC0exp : (1 - k).toNat = |k - 2|.toNat - 1 := by rw [habs]; omega
  have hC : (Real.sqrt 3 * Zweight k) ^ 2
      * ((3 ^ (1 - k).toNat : ℤ) : ℝ) ≤ 1 := by
    have heq : (Real.sqrt 3 * Zweight k) ^ 2
        * ((3 ^ (1 - k).toNat : ℤ) : ℝ)
        = (Zweight k) ^ 2 * (3 : ℝ) ^ |k - 2|.toNat := by
      rw [hC0exp]
      push_cast
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      have h3n : (3 : ℝ) ^ |k - 2|.toNat
          = 3 * (3 : ℝ) ^ (|k - 2|.toNat - 1) := by
        conv_lhs => rw [show |k - 2|.toNat
          = (|k - 2|.toNat - 1) + 1 by omega]
        rw [pow_succ]
        ring
      rw [h3n]
      ring
    rw [heq, Zweight_sq_mul]
  have hdvd0 : (2 : ℤ) ∣ m - 3 ^ (1 - k).toNat := by
    obtain ⟨t, ht⟩ := hm
    obtain ⟨s, hs⟩ : Odd ((3 : ℤ) ^ (1 - k).toNat) :=
      Odd.pow (by norm_num)
    exact ⟨t - s, by omega⟩
  have hdvd1 : (2 : ℤ) ∣ 3 * m + 1 := by
    obtain ⟨t, ht⟩ := hm
    exact ⟨3 * t + 2, by omega⟩
  have hm0 : |(((m - 3 ^ (1 - k).toNat) / 2 : ℤ) : ℝ)|
      ≤ (1 * |(m : ℝ)| + ((3 ^ (1 - k).toNat : ℤ) : ℝ)) / 2 := by
    have hnum : |((m - 3 ^ (1 - k).toNat : ℤ) : ℝ)|
        ≤ |(m : ℝ)| + ((3 ^ (1 - k).toNat : ℤ) : ℝ) := by
      push_cast
      refine le_trans (abs_sub _ _) ?_
      have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (1 - k).toNat := by positivity
      rw [abs_of_nonneg hpos]
    have h := abs_cast_div_two_le hdvd0 hnum
    linarith [h]
  have hm1 : |(((3 * m + 1) / 2 : ℤ) : ℝ)|
      ≤ (3 * |(m : ℝ)| + 1) / 2 := by
    have hnum : |((3 * m + 1 : ℤ) : ℝ)| ≤ 3 * |(m : ℝ)| + 1 := by
      push_cast
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul]
      norm_num
    exact abs_cast_div_two_le hdvd1 hnum
  have h := lyapunov_odd (Zweight_nonneg k) (Zweight_le_one k)
    (by positivity) hC hm0 hm1
  unfold Z
  rw [hw_toward, hw_away]
  linarith [h]

/-- Lyapunov one-step for named `Z`, odd `m`, `2 < k`: toward
successor `(k-1, (m + 3^(k-3)) / 2)`, away successor
`(k+1, (3m - 1) / 2)`. -/
theorem lyapunov_Z_odd_high {k m : ℤ} (hk : 2 < k) (hm : Odd m) :
    (Z (k - 1) ((m + 3 ^ (k - 3).toNat) / 2)
        + Z (k + 1) ((3 * m - 1) / 2)) / 2
      ≤ ((1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2) * Z k m
        + 1 / Real.sqrt 2 := by
  have habs : |k - 2| = k - 2 := abs_of_nonneg (by omega)
  have hn : 1 ≤ |k - 2|.toNat := by rw [habs]; omega
  have hexp_toward : |(k - 1) - 2|.toNat = |k - 2|.toNat - 1 := by
    have h1 : |(k - 1) - 2| = k - 3 := by
      rw [show k - 1 - 2 = k - 3 by ring, abs_of_nonneg (by omega)]
    rw [h1, habs]; omega
  have hexp_away : |(k + 1) - 2|.toNat = |k - 2|.toNat + 1 := by
    have h1 : |(k + 1) - 2| = k - 1 := by
      rw [show k + 1 - 2 = k - 1 by ring, abs_of_nonneg (by omega)]
    rw [h1, habs]; omega
  have hw_toward : Zweight (k - 1) = Real.sqrt 3 * Zweight k :=
    Zweight_of_exp_pred hexp_toward hn
  have hw_away : Zweight (k + 1) = Zweight k / Real.sqrt 3 :=
    Zweight_of_exp_succ hexp_away
  have hC0exp : (k - 3).toNat = |k - 2|.toNat - 1 := by rw [habs]; omega
  have hC : (Real.sqrt 3 * Zweight k) ^ 2
      * ((3 ^ (k - 3).toNat : ℤ) : ℝ) ≤ 1 := by
    have heq : (Real.sqrt 3 * Zweight k) ^ 2
        * ((3 ^ (k - 3).toNat : ℤ) : ℝ)
        = (Zweight k) ^ 2 * (3 : ℝ) ^ |k - 2|.toNat := by
      rw [hC0exp]
      push_cast
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      have h3n : (3 : ℝ) ^ |k - 2|.toNat
          = 3 * (3 : ℝ) ^ (|k - 2|.toNat - 1) := by
        conv_lhs => rw [show |k - 2|.toNat
          = (|k - 2|.toNat - 1) + 1 by omega]
        rw [pow_succ]
        ring
      rw [h3n]
      ring
    rw [heq, Zweight_sq_mul]
  have hdvd0 : (2 : ℤ) ∣ m + 3 ^ (k - 3).toNat := by
    obtain ⟨t, ht⟩ := hm
    obtain ⟨s, hs⟩ : Odd ((3 : ℤ) ^ (k - 3).toNat) :=
      Odd.pow (by norm_num)
    exact ⟨t + s + 1, by omega⟩
  have hdvd1 : (2 : ℤ) ∣ 3 * m - 1 := by
    obtain ⟨t, ht⟩ := hm
    exact ⟨3 * t + 1, by omega⟩
  have hm0 : |(((m + 3 ^ (k - 3).toNat) / 2 : ℤ) : ℝ)|
      ≤ (1 * |(m : ℝ)| + ((3 ^ (k - 3).toNat : ℤ) : ℝ)) / 2 := by
    have hnum : |((m + 3 ^ (k - 3).toNat : ℤ) : ℝ)|
        ≤ |(m : ℝ)| + ((3 ^ (k - 3).toNat : ℤ) : ℝ) := by
      push_cast
      refine le_trans (abs_add_le _ _) ?_
      have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (k - 3).toNat := by positivity
      rw [abs_of_nonneg hpos]
    have h := abs_cast_div_two_le hdvd0 hnum
    linarith [h]
  have hm1 : |(((3 * m - 1) / 2 : ℤ) : ℝ)|
      ≤ (3 * |(m : ℝ)| + 1) / 2 := by
    have hnum : |((3 * m - 1 : ℤ) : ℝ)| ≤ 3 * |(m : ℝ)| + 1 := by
      push_cast
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul]
      norm_num
    exact abs_cast_div_two_le hdvd1 hnum
  have h := lyapunov_odd (Zweight_nonneg k) (Zweight_le_one k)
    (by positivity) hC hm0 hm1
  unfold Z
  rw [hw_toward, hw_away]
  linarith [h]

/-- Lyapunov one-step for named `Z`, odd `m`, `k = 2`: both
successors `(1, (3m + 1) / 2)` and `(3, (3m - 1) / 2)` are away
steps; the bound holds with room to spare. Together with
`lyapunov_Z_even`, `lyapunov_Z_odd_low` and `lyapunov_Z_odd_high`
this covers every `(k, m)`, including `(2, 0)` in the even case. -/
theorem lyapunov_Z_odd_two {m : ℤ} (hm : Odd m) :
    (Z 1 ((3 * m + 1) / 2) + Z 3 ((3 * m - 1) / 2)) / 2
      ≤ ((1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2) * Z 2 m
        + 1 / Real.sqrt 2 := by
  have hdvd0 : (2 : ℤ) ∣ 3 * m + 1 := by
    obtain ⟨t, ht⟩ := hm
    exact ⟨3 * t + 2, by omega⟩
  have hdvd1 : (2 : ℤ) ∣ 3 * m - 1 := by
    obtain ⟨t, ht⟩ := hm
    exact ⟨3 * t + 1, by omega⟩
  have hm0 : |(((3 * m + 1) / 2 : ℤ) : ℝ)|
      ≤ (3 * |(m : ℝ)| + 1) / 2 := by
    have hnum : |((3 * m + 1 : ℤ) : ℝ)| ≤ 3 * |(m : ℝ)| + 1 := by
      push_cast
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul]
      norm_num
    exact abs_cast_div_two_le hdvd0 hnum
  have hm1 : |(((3 * m - 1) / 2 : ℤ) : ℝ)|
      ≤ (3 * |(m : ℝ)| + 1) / 2 := by
    have hnum : |((3 * m - 1 : ℤ) : ℝ)| ≤ 3 * |(m : ℝ)| + 1 := by
      push_cast
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul]
      norm_num
    exact abs_cast_div_two_le hdvd1 hnum
  have h := sqrt_drift (m := (m : ℝ))
    (m0 := (((3 * m + 1) / 2 : ℤ) : ℝ))
    (m1 := (((3 * m - 1) / 2 : ℤ) : ℝ))
    (A0 := 3) (A1 := 3) (C0 := 1) (C1 := 1)
    (w0 := (Real.sqrt 3)⁻¹) (w1 := (Real.sqrt 3)⁻¹)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by positivity) hm0 hm1
  have hsqrt3 : (0 : ℝ) < Real.sqrt 3 :=
    Real.sqrt_pos.mpr (by norm_num)
  have hcoef : (Real.sqrt 3)⁻¹ * Real.sqrt (3 / 2 : ℝ)
      = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3), div_eq_mul_inv,
      ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsqrt3), one_mul, one_div]
  have hinj : (Real.sqrt 3)⁻¹ * Real.sqrt (1 / 2 : ℝ)
      ≤ 1 / Real.sqrt 2 := by
    have h1 : (Real.sqrt 3)⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      have hs : Real.sqrt 1 ≤ Real.sqrt 3 :=
        Real.sqrt_le_sqrt (by norm_num)
      simpa using hs
    have h2 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [h2]
    calc (Real.sqrt 3)⁻¹ * (1 / Real.sqrt 2)
        ≤ 1 * (1 / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / Real.sqrt 2 := one_mul _
  have hw1 : Zweight 1 = (Real.sqrt 3)⁻¹ := by simp [Zweight]
  have hw3 : Zweight 3 = (Real.sqrt 3)⁻¹ := by simp [Zweight]
  have hw2 : Zweight 2 = 1 := by simp [Zweight]
  have hrho : (1 / Real.sqrt 2) * Real.sqrt |(m : ℝ)|
      ≤ ((1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2)
          * Real.sqrt |(m : ℝ)| := by
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have ha : 1 / Real.sqrt 2 = Real.sqrt (1 / 2 : ℝ) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hb : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (3 / 2) :=
      Real.sqrt_le_sqrt (by norm_num)
    linarith [ha, hb]
  unfold Z
  rw [hw1, hw3, hw2]
  rw [hcoef] at h
  have hinj2 : ((Real.sqrt 3)⁻¹ * Real.sqrt (1 / 2 : ℝ)
      + (Real.sqrt 3)⁻¹ * Real.sqrt (1 / 2 : ℝ)) / 2
      ≤ 1 / Real.sqrt 2 := by linarith [hinj]
  have hcoef2 : ((1 / Real.sqrt 2 + 1 / Real.sqrt 2) / 2)
        * Real.sqrt |(m : ℝ)|
      = (1 / Real.sqrt 2) * Real.sqrt |(m : ℝ)| := by ring
  rw [hcoef2] at h
  linarith [h, hinj2, hrho]

#print axioms wordCount_le_pow
#print axioms exists_pow_mul_odd
#print axioms wordCount_eq_zero_of_low
#print axioms wordCount_le
#print axioms wordCount_Ck_le
#print axioms Z_sq
#print axioms lyapunov_Z_even
#print axioms lyapunov_Z_odd_low
#print axioms lyapunov_Z_odd_high
#print axioms lyapunov_Z_odd_two

end CollatzConjecture.PairWalkWordCount
