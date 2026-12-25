import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsConcreteArm

/-!
# B17 slope tests: representative ratio `R / L`

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the definitions in n-7ec91daf1c.  This discharges the
representative-factor hypotheses left explicit in
`B17SlopeTestsConcreteArm` for the two concrete arms.

With `B = 3111415570 + 9663676416 * r`, `R_j = 393218 * a_j / B`
and slope `L_j = 393218 * 3 ^ (e + o_j) / 2 ^ (j + 19)`, put
`q_j = R_j / L_j`.  Then `q` is unchanged on an even step and
multiplies by `1 + 1 / (3 * a_j)` on an odd step.  On both arms
`1 ≤ q_0 ≤ 1 + 2 / 10 ^ 9` for `r ≥ 230` (exact identities
`a_0 * 2 ^ 19 = 3 ^ e * B + 692714` resp. `+ 5710138`).
Before the first slope hit `L_j ≥ 4` and `q_j ≥ 1`, so
`R_j ≥ 4` and `a_j ≥ 20000000`; hence each odd step before the
hit multiplies `q` by at most `1 + 1 / 60000000`.  At the
earliest hit `j ≤ 48` therefore `q_j ≤ repFactor`, the root
representative ratio is `< 3.902 < 4`, and in the child case
the depth-one child ratio `393218 * u / B`, `3 * u + 1 = 2 * a_j`,
is likewise `< 3.902 < 4`.

Remaining open: identification with the actual pruned
backward-tree traversal (visit/prune rules, depth and word
validity, the `N`-side candidate ratio, the `J ≤ 11 + S`
range) and the full certificate iff.
-/

namespace B17SlopeTests

open CollatzConjecture

/-- The representative denominator `B(r)` of n-7ec91daf1c. -/
def baseB (r : ℕ) : ℕ :=
  3111415570 + 9663676416 * r

/-- Representative ratio `R_j = 393218 * a_j / B`. -/
def repRatio (b a j : ℕ) : ℚ :=
  393218 * fwd a j / b

/-- The factor `q_j = R_j / L_j`. -/
def repQ (b e a j : ℕ) : ℚ :=
  repRatio b a j / slope (expOf e a j) j

theorem fwd_pos {a : ℕ} (ha : 0 < a) (j : ℕ) : 0 < fwd a j := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    rw [fwd_succ]
    exact shortcutStep_pos ih

theorem repRatio_pos {b a : ℕ} (hb : 0 < b) (ha : 0 < a)
    (j : ℕ) : 0 < repRatio b a j := by
  unfold repRatio
  apply div_pos _ (by exact_mod_cast hb)
  apply mul_pos (by norm_num)
  exact_mod_cast fwd_pos ha j

theorem repQ_pos {b e a : ℕ} (hb : 0 < b) (ha : 0 < a)
    (j : ℕ) : 0 < repQ b e a j :=
  div_pos (repRatio_pos hb ha j) (slope_pos _ _)

theorem repRatio_eq_repQ_mul_slope (b e a j : ℕ) :
    repRatio b a j = repQ b e a j * slope (expOf e a j) j := by
  unfold repQ
  rw [div_mul_cancel₀]
  exact ne_of_gt (slope_pos _ _)

theorem repRatio_succ_even {b a j : ℕ}
    (h : fwd a j % 2 = 0) :
    repRatio b a (j + 1) = repRatio b a j / 2 := by
  have h2 : 2 * fwd a (j + 1) = fwd a j := by
    rw [fwd_succ]
    exact two_mul_shortcutStep_of_mod_two_eq_zero h
  have hf : (fwd a (j + 1) : ℚ) = fwd a j / 2 := by
    have h2' : (2 : ℚ) * fwd a (j + 1) = fwd a j := by
      exact_mod_cast h2
    linarith [h2']
  unfold repRatio
  rw [hf]
  ring

theorem repRatio_succ_odd {b a j : ℕ} (ha : 0 < a)
    (h : fwd a j % 2 = 1) :
    repRatio b a (j + 1) =
      repRatio b a j * ((3 * fwd a j + 1) / (2 * fwd a j)) := by
  have h2 : 2 * fwd a (j + 1) = 3 * fwd a j + 1 := by
    rw [fwd_succ]
    exact two_mul_shortcutStep_of_mod_two_eq_one h
  have hf : (fwd a (j + 1) : ℚ) = (3 * fwd a j + 1) / 2 := by
    have h2' : (2 : ℚ) * fwd a (j + 1) = 3 * fwd a j + 1 := by
      exact_mod_cast h2
    linarith [h2']
  have hfne : (fwd a j : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (fwd_pos ha j)
  unfold repRatio
  rw [hf]
  field_simp

/-- Even step: `q` is unchanged. -/
theorem repQ_succ_even {b e a j : ℕ} (hb : 0 < b)
    (h : fwd a j % 2 = 0) :
    repQ b e a (j + 1) = repQ b e a j := by
  have hs : slope (expOf e a j) j ≠ 0 :=
    ne_of_gt (slope_pos _ _)
  unfold repQ
  rw [repRatio_succ_even h, slope_succ_of_even h]
  field_simp

/-- Odd step: `q` multiplies by `1 + 1 / (3 * a_j)`. -/
theorem repQ_succ_odd {b e a j : ℕ} (hb : 0 < b) (ha : 0 < a)
    (h : fwd a j % 2 = 1) :
    repQ b e a (j + 1) =
      repQ b e a j * (1 + 1 / (3 * fwd a j)) := by
  have hs : slope (expOf e a j) j ≠ 0 :=
    ne_of_gt (slope_pos _ _)
  have hfne : (fwd a j : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (fwd_pos ha j)
  unfold repQ
  rw [repRatio_succ_odd ha h, slope_succ_of_odd h]
  field_simp

theorem repQ_le_succ {b e a : ℕ} (hb : 0 < b) (ha : 0 < a)
    (j : ℕ) : repQ b e a j ≤ repQ b e a (j + 1) := by
  by_cases h : fwd a j % 2 = 0
  · rw [repQ_succ_even hb h]
  · have h1 : fwd a j % 2 = 1 := by omega
    rw [repQ_succ_odd hb ha h1]
    have hq := repQ_pos hb ha j (e := e)
    have hf : (0 : ℚ) < fwd a j := by
      exact_mod_cast fwd_pos ha j
    have hfac : (1 : ℚ) ≤ 1 + 1 / (3 * fwd a j) := by
      have : (0 : ℚ) ≤ 1 / (3 * fwd a j) := by positivity
      linarith
    calc repQ b e a j = repQ b e a j * 1 := by ring
    _ ≤ repQ b e a j * (1 + 1 / (3 * fwd a j)) :=
        mul_le_mul_of_nonneg_left hfac (le_of_lt hq)

/-- Exact initial identity, arm 1. -/
theorem arm1_initial_identity (r : ℕ) :
    arm1Start r * 2 ^ 19 = 3 ^ 5 * baseB r + 692714 := by
  unfold arm1Start baseB
  ring

/-- Exact initial identity, arm 2. -/
theorem arm2_initial_identity (r : ℕ) :
    arm2Start r * 2 ^ 19 = 3 ^ 7 * baseB r + 5710138 := by
  unfold arm2Start arm1Start baseB
  have h : 9 * (1442098 + 4478976 * r) ≥ 1 := by omega
  omega

theorem repQ_zero_eq {b e a : ℕ} (hb : 0 < b) :
    repQ b e a 0 = (a * 2 ^ 19 : ℚ) / (b * 3 ^ e) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hb
  unfold repQ repRatio slope expOf fwd
  simp only [Function.iterate_zero, id_eq]
  have h0 : shortcutOddCount 0 a = 0 := rfl
  rw [h0, Nat.add_zero]
  field_simp

theorem baseB_pos (r : ℕ) : 0 < baseB r := by
  unfold baseB
  omega

theorem baseB_large {r : ℕ} (hr : 230 ≤ r) :
    393218 * 20000000 ≤ 4 * baseB r := by
  unfold baseB
  omega

/-- Initial factor bound from the exact identity. -/
theorem repQ_zero_bounds_of_identity {b e a delta : ℕ}
    (hb : 0 < b)
    (hid : a * 2 ^ 19 = 3 ^ e * b + delta)
    (hdelta : delta * 1000000000 ≤ 2 * (b * 3 ^ e)) :
    1 ≤ repQ b e a 0 ∧ repQ b e a 0 ≤ 1 + 2 / 1000000000 := by
  rw [repQ_zero_eq hb]
  have hpos : (0 : ℚ) < b * 3 ^ e := by positivity
  have hid' : (a * 2 ^ 19 : ℚ) = b * 3 ^ e + delta := by
    have h : ((a * 2 ^ 19 : ℕ) : ℚ) =
        ((3 ^ e * b + delta : ℕ) : ℚ) := by exact_mod_cast hid
    push_cast at h
    linarith [h]
  constructor
  · rw [one_le_div hpos]
    rw [hid']
    have : (0 : ℚ) ≤ delta := by positivity
    linarith
  · rw [div_le_iff₀ hpos]
    rw [hid']
    have hd : (delta : ℚ) * 1000000000 ≤ 2 * (b * 3 ^ e) := by
      exact_mod_cast hdelta
    have hb3 : (0 : ℚ) < b * 3 ^ e := hpos
    nlinarith [hd, hb3]

theorem repQ_zero_arm1 {r : ℕ} (hr : 230 ≤ r) :
    1 ≤ repQ (baseB r) 5 (arm1Start r) 0 ∧
      repQ (baseB r) 5 (arm1Start r) 0 ≤
        1 + 2 / 1000000000 := by
  apply repQ_zero_bounds_of_identity (baseB_pos r)
    (arm1_initial_identity r)
  unfold baseB
  omega

theorem repQ_zero_arm2 {r : ℕ} (hr : 230 ≤ r) :
    1 ≤ repQ (baseB r) 7 (arm2Start r) 0 ∧
      repQ (baseB r) 7 (arm2Start r) 0 ≤
        1 + 2 / 1000000000 := by
  apply repQ_zero_bounds_of_identity (baseB_pos r)
    (arm2_initial_identity r)
  unfold baseB
  omega

/-- Before the first hit, `q` grows by at most the
n-08b6c0ba28 factor per clock. -/
theorem repQ_le_of_no_hit {b e a : ℕ} (hb : 0 < b)
    (ha : 0 < a) (hB : 393218 * 20000000 ≤ 4 * b)
    (h0 : 1 ≤ repQ b e a 0 ∧
      repQ b e a 0 ≤ 1 + 2 / 1000000000)
    (j : ℕ) (hno : ∀ i < j, ¬ HitAt (expOf e a) (fwd a) i) :
    1 ≤ repQ b e a j ∧
      repQ b e a j ≤
        (1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ j := by
  induction j with
  | zero =>
    refine ⟨h0.1, ?_⟩
    simpa using h0.2
  | succ j ih =>
    have ih' := ih (fun i hi => hno i (by omega))
    have hmono := repQ_le_succ hb ha j (e := e)
    refine ⟨le_trans ih'.1 hmono, ?_⟩
    have hfacpos : (0 : ℚ) < 1 + 1 / 60000000 := by norm_num
    have hboundpos :
        (0 : ℚ) < (1 + 2 / 1000000000) *
          (1 + 1 / 60000000) ^ j := by positivity
    by_cases hpar : fwd a j % 2 = 0
    · rw [repQ_succ_even hb hpar]
      calc repQ b e a j
          ≤ (1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ j :=
            ih'.2
      _ ≤ (1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ (j + 1) := by
            rw [pow_succ]
            have h1 : (1 : ℚ) ≤ 1 + 1 / 60000000 := by norm_num
            nlinarith [hboundpos, h1]
    · have h1 : fwd a j % 2 = 1 := by omega
      -- No hit at `j` gives `4 ≤ L_j`, hence `a_j ≥ 20000000`.
      have hnohit := hno j (by omega)
      have hslope : 4 ≤ slope (expOf e a j) j := by
        by_contra hlt
        push Not at hlt
        exact hnohit (Or.inl hlt)
      have hR : (4 : ℚ) ≤ repRatio b a j := by
        rw [repRatio_eq_repQ_mul_slope]
        calc (4 : ℚ) = 1 * 4 := by ring
        _ ≤ repQ b e a j * slope (expOf e a j) j :=
            mul_le_mul ih'.1 hslope (by norm_num)
              (le_trans (by norm_num) ih'.1)
      have hfwd : 20000000 ≤ fwd a j := by
        have hb' : (0 : ℚ) < b := by exact_mod_cast hb
        unfold repRatio at hR
        rw [le_div_iff₀ hb'] at hR
        have hnat : 4 * b ≤ 393218 * fwd a j := by
          exact_mod_cast hR
        omega
      rw [repQ_succ_odd hb ha h1]
      have hfac : (1 : ℚ) + 1 / (3 * fwd a j) ≤
          1 + 1 / 60000000 := by
        have hf : (60000000 : ℚ) ≤ 3 * fwd a j := by
          have h : (20000000 : ℚ) ≤ fwd a j := by
            exact_mod_cast hfwd
          linarith
        have hdiv : (1 : ℚ) / (3 * fwd a j) ≤ 1 / 60000000 :=
          one_div_le_one_div_of_le (by norm_num) hf
        linarith
      calc repQ b e a j * (1 + 1 / (3 * fwd a j))
          ≤ ((1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ j) *
              (1 + 1 / 60000000) :=
            mul_le_mul ih'.2 hfac
              (by
                have hfpos : (0 : ℚ) < fwd a j := by
                  exact_mod_cast fwd_pos ha j
                positivity)
              (le_of_lt hboundpos)
      _ = (1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ (j + 1) := by
            rw [pow_succ]
            ring

/-- Earliest slope hit on a concrete arm: the root or
depth-one child representative ratio is `< 3.902 < 4`.
The representative-factor hypotheses are discharged. -/
theorem exists_rep_lt_of_certThrough {e a r J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48) (hr : 230 ≤ r)
    (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000)
    (h : CertThrough (expOf e a) (fwd a) J) :
    ∃ j ≤ J,
      (slope (expOf e a j) j < 4 ∧
        repRatio (baseB r) a j < 3902 / 1000) ∨
      (fwd a j % 3 = 2 ∧ slope (expOf e a j) j < 6 ∧
        ∃ u : ℕ, Odd u ∧ 3 * u + 1 = 2 * fwd a j ∧
          (393218 * u : ℚ) / baseB r < 3902 / 1000) := by
  obtain ⟨j, hjJ, hj, hbefore⟩ :=
    exists_earliest_cert (expOf e a) (fwd a) J h
  have hj48 : j ≤ 48 := le_trans hjJ hJ
  obtain ⟨hK5, hK55⟩ := expOf_bounds he hj48
  have hq := (repQ_le_of_no_hit (baseB_pos r) ha
    (baseB_large hr) h0 j hbefore).2
  have hqfac : repQ (baseB r) e a j ≤ repFactor := by
    unfold repFactor
    refine le_trans hq ?_
    have hpow : (1 + 1 / 60000000 : ℚ) ^ j ≤
        (1 + 1 / 60000000) ^ 48 :=
      pow_le_pow_right₀ (by norm_num) hj48
    have hpos : (0 : ℚ) ≤ 1 + 2 / 1000000000 := by norm_num
    exact mul_le_mul_of_nonneg_left hpow hpos
  refine ⟨j, hjJ, ?_⟩
  rcases hj with hroot | ⟨hres, hchild⟩
  · left
    refine ⟨hroot, ?_⟩
    apply root_hit_representative_lt (expOf e a j) j hj48 hK55
      hroot
    rw [repRatio_eq_repQ_mul_slope]
    unfold repFactor at hqfac
    have hs := slope_pos (expOf e a j) j
    calc repQ (baseB r) e a j * slope (expOf e a j) j
        ≤ ((1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48) *
            slope (expOf e a j) j :=
          mul_le_mul_of_nonneg_right hqfac (le_of_lt hs)
    _ = slope (expOf e a j) j *
          ((1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48) := by
          ring
  · right
    obtain ⟨u, huodd, hu, -⟩ := child_of_mod_three_eq_two hres
    refine ⟨hres, hchild, u, huodd, hu, ?_⟩
    apply child_hit_representative_lt (expOf e a j) j hj48 hK5
      hK55 hchild
    have hb' : (0 : ℚ) < baseB r := by
      exact_mod_cast baseB_pos r
    have hchildratio :
        (393218 * u : ℚ) / baseB r ≤
          (2 / 3) * repRatio (baseB r) a j := by
      unfold repRatio
      rw [div_le_iff₀ hb']
      have hu' : (3 : ℚ) * u ≤ 2 * fwd a j := by
        have h : ((3 * u + 1 : ℕ) : ℚ) =
            ((2 * fwd a j : ℕ) : ℚ) := by exact_mod_cast hu
        push_cast at h
        linarith [h]
      have hbpos : (0 : ℚ) < baseB r := hb'
      have hbne : (baseB r : ℚ) ≠ 0 := ne_of_gt hb'
      field_simp
      nlinarith [hu', hbpos]
    refine le_trans hchildratio ?_
    rw [repRatio_eq_repQ_mul_slope]
    unfold repFactor at hqfac
    have hs := slope_pos (expOf e a j) j
    calc (2 / 3) * (repQ (baseB r) e a j *
          slope (expOf e a j) j)
        ≤ (2 / 3) * (((1 + 2 / 1000000000) *
            (1 + 1 / 60000000) ^ 48) *
            slope (expOf e a j) j) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hqfac (le_of_lt hs)
    _ = (2 * slope (expOf e a j) j / 3) *
          ((1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48) := by
          ring

theorem exists_rep_lt_arm1 {r J : ℕ} (hr : 230 ≤ r)
    (hJ : J ≤ 48)
    (h : CertThrough (expOf 5 (arm1Start r))
      (fwd (arm1Start r)) J) :
    ∃ j ≤ J,
      (slope (expOf 5 (arm1Start r) j) j < 4 ∧
        repRatio (baseB r) (arm1Start r) j < 3902 / 1000) ∨
      (fwd (arm1Start r) j % 3 = 2 ∧
        slope (expOf 5 (arm1Start r) j) j < 6 ∧
        ∃ u : ℕ, Odd u ∧
          3 * u + 1 = 2 * fwd (arm1Start r) j ∧
          (393218 * u : ℚ) / baseB r < 3902 / 1000) :=
  exists_rep_lt_of_certThrough (Or.inl rfl) hJ hr
    (by unfold arm1Start; omega) (repQ_zero_arm1 hr) h

theorem exists_rep_lt_arm2 {r J : ℕ} (hr : 230 ≤ r)
    (hJ : J ≤ 48)
    (h : CertThrough (expOf 7 (arm2Start r))
      (fwd (arm2Start r)) J) :
    ∃ j ≤ J,
      (slope (expOf 7 (arm2Start r) j) j < 4 ∧
        repRatio (baseB r) (arm2Start r) j < 3902 / 1000) ∨
      (fwd (arm2Start r) j % 3 = 2 ∧
        slope (expOf 7 (arm2Start r) j) j < 6 ∧
        ∃ u : ℕ, Odd u ∧
          3 * u + 1 = 2 * fwd (arm2Start r) j ∧
          (393218 * u : ℚ) / baseB r < 3902 / 1000) :=
  exists_rep_lt_of_certThrough (Or.inr rfl) hJ hr
    (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr) h

end B17SlopeTests

#print axioms B17SlopeTests.repQ_succ_even
#print axioms B17SlopeTests.repQ_succ_odd
#print axioms B17SlopeTests.repQ_zero_arm1
#print axioms B17SlopeTests.repQ_zero_arm2
#print axioms B17SlopeTests.repQ_le_of_no_hit
#print axioms B17SlopeTests.exists_rep_lt_of_certThrough
#print axioms B17SlopeTests.exists_rep_lt_arm1
#print axioms B17SlopeTests.exists_rep_lt_arm2
