import Collatz.Community.Ledger.IntegralitySuppressionCore
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open IntegralitySuppressionCore

namespace IntegralitySuppressionBound

/-- The bound from jackrichardson n-8f4f830739. -/
noncomputable def suppressionBound (t o : ℕ) : ℝ :=
  (3 / 2) * (((t : ℝ) + 3 * o + 2) / 3) ^ o / (o.factorial : ℝ)

/-- Counting recursion in `t`: subsets of `range (t+1)` of length `o+1`
either omit `t`, or end in `t`, in which case the prefix is counted by
`wordCount t o ((a - 2^t)/3)` when the parity condition holds. -/
theorem wordCount_succ_succ (t o : ℕ) (a : ℤ) :
    wordCount (t + 1) (o + 1) a = wordCount t (o + 1) a +
      if (a : ZMod 3) = (2 : ZMod 3) ^ t then
        wordCount t o ((a - 2 ^ t) / 3)
      else 0 := by
  unfold wordCount
  rw [List.range_succ, List.sublists_concat, List.filter_append, List.length_append]
  congr 1
  by_cases hpar : (a : ZMod 3) = (2 : ZMod 3) ^ t
  · rw [if_pos hpar]
    -- filter of mapped list = map of filtered list, same length
    have hmap : ((List.range t).sublists.map (fun x => x ++ [t])).filter
        (fun l => l.length = o + 1 ∧ (wordK l : ZMod (3 ^ (o + 1))) = (a : ZMod (3 ^ (o + 1))))
        = ((List.range t).sublists.filter
          (fun l => l.length = o ∧ (wordK l : ZMod (3 ^ o)) =
            (((a - 2 ^ t) / 3 : ℤ) : ZMod (3 ^ o)))).map (fun x => x ++ [t]) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro l _
      simp only [Function.comp_apply, List.length_append, List.length_singleton, decide_eq_decide]
      constructor
      · rintro ⟨hlen, hcong⟩
        refine ⟨by omega, ?_⟩
        have ha : a = 2 ^ t + 3 * ((a - 2 ^ t) / 3) := by
          have hdvd : (3 : ℤ) ∣ a - 2 ^ t := by
            have hz : ((a - 2 ^ t : ℤ) : ZMod 3) = 0 := by
              push_cast
              rw [hpar, sub_self]
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 2 ^ t) 3).mp hz
            exact_mod_cast this
          omega
        have hmodeq : ((wordK (l ++ [t]) : ℤ) ≡ a [ZMOD 3 ^ (o + 1)]) := by
          have h := (ZMod.intCast_eq_intCast_iff (wordK (l ++ [t]) : ℤ) a (3 ^ (o + 1))).mp
            (by exact_mod_cast hcong)
          push_cast at h
          exact h
        have := (wordK_append_congr_iff (l := l) (m := t) (o := o) ha).mp hmodeq
        have h := (ZMod.intCast_eq_intCast_iff (wordK l : ℤ) ((a - 2 ^ t) / 3) (3 ^ o)).mpr
          (by push_cast; exact this)
        exact_mod_cast h
      · rintro ⟨hlen, hcong⟩
        refine ⟨by omega, ?_⟩
        have ha : a = 2 ^ t + 3 * ((a - 2 ^ t) / 3) := by
          have hdvd : (3 : ℤ) ∣ a - 2 ^ t := by
            have hz : ((a - 2 ^ t : ℤ) : ZMod 3) = 0 := by
              push_cast
              rw [hpar, sub_self]
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 2 ^ t) 3).mp hz
            exact_mod_cast this
          omega
        have hmodeq : ((wordK l : ℤ) ≡ (a - 2 ^ t) / 3 [ZMOD 3 ^ o]) := by
          have h := (ZMod.intCast_eq_intCast_iff (wordK l : ℤ) ((a - 2 ^ t) / 3) (3 ^ o)).mp
            (by exact_mod_cast hcong)
          push_cast at h
          exact h
        have := (wordK_append_congr_iff (l := l) (m := t) (o := o) ha).mpr hmodeq
        have h := (ZMod.intCast_eq_intCast_iff (wordK (l ++ [t]) : ℤ) a (3 ^ (o + 1))).mpr
          (by push_cast; exact this)
        exact_mod_cast h
    rw [hmap, List.length_map]
  · rw [if_neg hpar]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro l hl hP
    simp only [List.mem_map] at hl
    obtain ⟨l', _, rfl⟩ := hl
    simp only [decide_eq_true_eq] at hP
    obtain ⟨-, hcong⟩ := hP
    apply hpar
    have hdvd : 3 ∣ 3 ^ (o + 1) := dvd_pow_self 3 (by omega)
    have hmap := congrArg (ZMod.castHom hdvd (ZMod 3)) hcong
    simp only [map_natCast, map_intCast] at hmap
    rw [wordK_append_singleton] at hmap
    push_cast at hmap
    -- (3 * wordK l' + 2^t : ZMod 3) = a
    have h3 : ((3 : ZMod 3) * (wordK l' : ZMod 3) + (2 : ZMod 3) ^ t) = (a : ZMod 3) := by
      convert hmap using 2 <;> push_cast <;> ring
    have h30 : (3 : ZMod 3) = 0 := by decide
    rw [h30] at h3
    simp only [zero_mul, zero_add] at h3
    exact h3.symm


theorem wordCount_le_choose (t o : ℕ) (a : ℤ) :
    wordCount t o a ≤ t.choose o := by
  unfold wordCount
  have hsub : ((List.range t).sublists.filter
      (fun l => l.length = o ∧ (wordK l : ZMod (3 ^ o)) = (a : ZMod (3 ^ o))))
      ⊆ List.sublistsLen o (List.range t) := by
    intro l hl
    simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq] at hl
    rw [List.mem_sublistsLen]
    exact ⟨hl.1, hl.2.1⟩
  have hnodup : (((List.range t).sublists.filter
      (fun l => l.length = o ∧ (wordK l : ZMod (3 ^ o)) = (a : ZMod (3 ^ o))))).Nodup :=
    List.Nodup.filter _ (List.nodup_sublists.mpr (List.nodup_range))
  calc _ ≤ (List.sublistsLen o (List.range t)).length :=
        (hnodup.subperm hsub).length_le
    _ = t.choose o := by simp [List.length_sublistsLen]

theorem suppressionBound_nonneg (t o : ℕ) : 0 ≤ suppressionBound t o := by
  unfold suppressionBound
  positivity

theorem wordCount_le_bound_of_t_le_five {t o : ℕ} (ht : t ≤ 5) (a : ℤ) :
    (wordCount t o a : ℝ) ≤ suppressionBound t o := by
  by_cases ho : o ≤ t
  · have hchoose := wordCount_le_choose t o a
    have hcast : (wordCount t o a : ℝ) ≤ (t.choose o : ℝ) := by exact_mod_cast hchoose
    refine hcast.trans ?_
    interval_cases t <;> interval_cases o <;> norm_num [suppressionBound, Nat.choose]
  · have hzero : wordCount t o a = 0 := by
      have : t.choose o = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have := wordCount_le_choose t o a
      omega
    rw [hzero]
    simp [suppressionBound_nonneg]

theorem wordCount_zero (t : ℕ) (a : ℤ) : wordCount t 0 a = 1 := by
  have hle : wordCount t 0 a ≤ 1 := by
    have := wordCount_le_choose t 0 a
    simpa using this
  have hge : 1 ≤ wordCount t 0 a := by
    unfold wordCount
    have hmem : ([] : List ℕ) ∈ (List.range t).sublists.filter
        (fun l => l.length = 0 ∧ (wordK l : ZMod (3 ^ 0)) = (a : ZMod (3 ^ 0))) := by
      simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq]
      exact ⟨by simp, rfl, by show (wordK ([] : List ℕ) : ZMod 1) = (a : ZMod 1); exact Subsingleton.elim _ _⟩
    exact List.length_pos_of_mem hmem
  omega

/-- Shifting a length-6 integral of `x^n` to the right increases it. -/
theorem integral_pow_shift_le {n : ℕ} {u T : ℝ} (hu : 0 ≤ u) (huT : u ≤ T) :
    (∫ x in u..(u + 6), x ^ n) ≤ ∫ x in T..(T + 6), x ^ n := by
  have hshift : (∫ x in T..(T + 6), x ^ n)
      = ∫ x in u..(u + 6), (x + (T - u)) ^ n := by
    have h := intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ n) (T - u)
      (a := u) (b := u + 6)
    rw [h]
    congr 1 <;> ring
  rw [hshift]
  apply intervalIntegral.integral_mono_on (by linarith)
    ((continuous_pow n).intervalIntegrable _ _)
    (((continuous_pow n).comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
  intro x hx
  show x ^ n ≤ (x + (T - u)) ^ n
  apply pow_le_pow_left₀ (by linarith [hx.1]) (by linarith)

/-- Pair bound inside a block of six: two allowed offsets at distance
2 or 4 contribute at most `(1/3)` of the block integral. -/
theorem pair_block_le {t o d₁ d₂ : ℕ} (ho : 2 ≤ o) (hd₂ : d₂ < 6)
    (hdist : d₂ = d₁ + 2 ∨ d₂ = d₁ + 4) :
    ((t : ℝ) + d₁ + 3 * o - 1) ^ (o - 1) + ((t : ℝ) + d₂ + 3 * o - 1) ^ (o - 1)
      ≤ (1 / 3) * ∫ x in ((t : ℝ) + 3 * o + 2)..((t : ℝ) + 3 * o + 8), x ^ (o - 1) := by
  rcases hdist with rfl | rfl
  · -- distance 2: pair lemma at centre c = t + d₁ + 3o
    have hc : (3 : ℝ) ≤ (t : ℝ) + d₁ + 3 * o := by
      have h6 : (6 : ℝ) ≤ 3 * o := by exact_mod_cast (by omega : 6 ≤ 3 * o)
      have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast Nat.zero_le t
      have hd0 : (0 : ℝ) ≤ d₁ := by exact_mod_cast Nat.zero_le d₁
      linarith
    have hpair := pow_pair_le_integral (o - 1) hc
    have hshift := integral_pow_shift_le (n := o - 1)
      (u := (t : ℝ) + d₁ + 3 * o - 3) (T := (t : ℝ) + 3 * o + 2)
      (by
        have h6 : (6 : ℝ) ≤ 3 * o := by exact_mod_cast (by omega : 6 ≤ 3 * o)
        have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast Nat.zero_le t
        have hd0 : (0 : ℝ) ≤ d₁ := by exact_mod_cast Nat.zero_le d₁
        linarith)
      (by
        have hd5 : (d₁ : ℝ) ≤ 5 := by exact_mod_cast (by omega : d₁ ≤ 5)
        linarith)
    have e1 : ((t : ℝ) + d₁ + 3 * o - 3) + 6 = (t : ℝ) + d₁ + 3 * o + 3 := by ring
    have e2 : ((t : ℝ) + 3 * o + 2) + 6 = (t : ℝ) + 3 * o + 8 := by ring
    rw [e1, e2] at hshift
    have hterm : ((t : ℝ) + d₁ + 3 * o - 1) ^ (o - 1)
        + ((t : ℝ) + (d₁ + 2 : ℕ) + 3 * o - 1) ^ (o - 1)
        = ((t : ℝ) + d₁ + 3 * o - 1) ^ (o - 1)
        + ((t : ℝ) + d₁ + 3 * o + 1) ^ (o - 1) := by
      push_cast
      ring_nf
    rw [hterm]
    linarith [hpair, hshift]
  · -- distance 4: bound by the shifted distance-2 pair at centre t+d₁+3o+3
    have hc : (3 : ℝ) ≤ (t : ℝ) + d₁ + 3 * o + 3 := by
      have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast Nat.zero_le t
      have hd0 : (0 : ℝ) ≤ d₁ := by exact_mod_cast Nat.zero_le d₁
      have ho0 : (0 : ℝ) ≤ o := by exact_mod_cast Nat.zero_le o
      linarith
    have hpair := pow_pair_le_integral (o - 1) hc
    have hshift := integral_pow_shift_le (n := o - 1)
      (u := (t : ℝ) + d₁ + 3 * o) (T := (t : ℝ) + 3 * o + 2)
      (by positivity)
      (by
        have hd2 : (d₁ : ℝ) ≤ 2 := by exact_mod_cast (by omega : d₁ ≤ 2)
        linarith)
    have e1 : ((t : ℝ) + d₁ + 3 * o) + 6 = (t : ℝ) + d₁ + 3 * o + 6 := by ring
    have e2 : ((t : ℝ) + 3 * o + 2) + 6 = (t : ℝ) + 3 * o + 8 := by ring
    rw [e1, e2] at hshift
    have hmono1 : ((t : ℝ) + d₁ + 3 * o - 1) ^ (o - 1)
        ≤ ((t : ℝ) + d₁ + 3 * o + 2) ^ (o - 1) :=
      pow_le_pow_left₀ (by
        have h6 : (6 : ℝ) ≤ 3 * o := by exact_mod_cast (by omega : 6 ≤ 3 * o)
        have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast Nat.zero_le t
        have hd0 : (0 : ℝ) ≤ d₁ := by exact_mod_cast Nat.zero_le d₁
        linarith) (by linarith) _
    have hmono2 : ((t : ℝ) + (d₁ + 4 : ℕ) + 3 * o - 1) ^ (o - 1)
        ≤ ((t : ℝ) + d₁ + 3 * o + 4) ^ (o - 1) := by
      apply pow_le_pow_left₀ (by
        push_cast
        have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast Nat.zero_le t
        have hd0 : (0 : ℝ) ≤ d₁ := by exact_mod_cast Nat.zero_le d₁
        have ho0 : (0 : ℝ) ≤ o := by exact_mod_cast Nat.zero_le o
        linarith)
      push_cast
      linarith
    have hpair' : ((t : ℝ) + d₁ + 3 * o + 2) ^ (o - 1)
        + ((t : ℝ) + d₁ + 3 * o + 4) ^ (o - 1)
        ≤ (1 / 3) * ∫ x in ((t : ℝ) + d₁ + 3 * o)..((t : ℝ) + d₁ + 3 * o + 6),
          x ^ (o - 1) := by
      convert hpair using 2 <;> ring_nf
    linarith [hmono1, hmono2, hpair', hshift]


/-- Last position `m` can contribute at the next recursion level:
parity matches mod 3 and it is not the dead class mod 9. -/
def allowed (a : ℤ) (m : ℕ) : Prop :=
  (a : ZMod 3) = (2 : ZMod 3) ^ m ∧ (a : ZMod 9) ≠ (2 : ZMod 9) ^ m

instance (a : ℤ) (m : ℕ) : Decidable (allowed a m) := by
  unfold allowed
  infer_instance

/-- Allowed residues mod 6, by `a % 9`. -/
def allowedResidues (r : ℤ) : List ℕ :=
  match r with
  | 1 => [2, 4]
  | 2 => [3, 5]
  | 4 => [0, 4]
  | 5 => [1, 3]
  | 7 => [0, 2]
  | 8 => [1, 5]
  | _ => []

theorem pow_two_zmod9_period (m : ℕ) :
    (2 : ZMod 9) ^ m = (2 : ZMod 9) ^ (m % 6) := by
  conv_lhs => rw [← Nat.div_add_mod m 6]
  rw [pow_add, pow_mul]
  have h : (2 : ZMod 9) ^ 6 = 1 := by decide
  rw [h, one_pow, one_mul]

theorem pow_two_zmod3_period (m : ℕ) :
    (2 : ZMod 3) ^ m = (2 : ZMod 3) ^ (m % 6) := by
  conv_lhs => rw [← Nat.div_add_mod m 6]
  rw [pow_add, pow_mul]
  have h : (2 : ZMod 3) ^ 6 = 1 := by decide
  rw [h, one_pow, one_mul]

theorem allowed_iff (a : ℤ) (m : ℕ) :
    allowed a m ↔ m % 6 ∈ allowedResidues (a % 9) := by
  have ha9 : (a : ZMod 9) = ((a % 9 : ℤ) : ZMod 9) := by
    apply (ZMod.intCast_eq_intCast_iff a (a % 9) 9).mpr
    push_cast
    exact (Int.mod_modEq a 9).symm
  have ha3 : (a : ZMod 3) = ((a % 9 : ℤ) : ZMod 3) := by
    apply (ZMod.intCast_eq_intCast_iff a (a % 9) 3).mpr
    push_cast
    have h := Int.mod_modEq a 9
    exact h.symm.of_dvd (by norm_num : (3 : ℤ) ∣ 9)
  unfold allowed
  rw [ha9, ha3, pow_two_zmod9_period, pow_two_zmod3_period]
  have hr0 : 0 ≤ a % 9 := Int.emod_nonneg a (by norm_num)
  have hr9 : a % 9 < 9 := Int.emod_lt a (by norm_num)
  have hm6 : m % 6 < 6 := Nat.mod_lt m (by norm_num)
  interval_cases h1 : a % 9 <;> interval_cases h2 : m % 6 <;>
    decide

/-- Block sum over six consecutive last positions. -/
theorem block_sum_le {t o : ℕ} (ho : 2 ≤ o) (a : ℤ) :
    (∑ i ∈ Finset.range 6,
      if allowed a (t + i) then ((t : ℝ) + i + 3 * o - 1) ^ (o - 1) else 0)
      ≤ (1 / 3) * ∫ x in ((t : ℝ) + 3 * o + 2)..((t : ℝ) + 3 * o + 8), x ^ (o - 1) := by
  have ht6 : t % 6 < 6 := Nat.mod_lt t (by norm_num)
  have hr0 : 0 ≤ a % 9 := Int.emod_nonneg a (by norm_num)
  have hr9 : a % 9 < 9 := Int.emod_lt a (by norm_num)
  have hnonneg : 0 ≤ (1 / 3) * ∫ x in ((t : ℝ) + 3 * o + 2)..((t : ℝ) + 3 * o + 8),
      x ^ (o - 1) := by
    apply mul_nonneg (by norm_num)
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    apply pow_nonneg
    have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast Nat.zero_le t
    have ho0 : (0 : ℝ) ≤ o := by exact_mod_cast Nat.zero_le o
    linarith [hx.1]
  have hmod : ∀ i : ℕ, (t + i) % 6 = (t % 6 + i) % 6 := by
    intro i
    omega
  have hsum : (∑ i ∈ Finset.range 6,
        if allowed a (t + i) then ((t : ℝ) + i + 3 * o - 1) ^ (o - 1) else 0)
      = ∑ i ∈ Finset.range 6,
        if (t + i) % 6 ∈ allowedResidues (a % 9)
          then ((t : ℝ) + i + 3 * o - 1) ^ (o - 1) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : allowed a (t + i) <;> simp only [allowed_iff] at h ⊢ <;> simp [h]
  rw [hsum]
  generalize hR : (∫ x in ((t : ℝ) + 3 * o + 2)..((t : ℝ) + 3 * o + 8), x ^ (o - 1)) = R
  rw [hR] at hnonneg
  interval_cases h1 : t % 6 <;> interval_cases h2 : a % 9 <;>
    simp [Finset.sum_range_succ, hmod, h1, h2, allowedResidues]
  all_goals first
      | (guard_hyp h1 : t % 6 = 0; guard_hyp h2 : a % 9 = 0; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 0; guard_hyp h2 : a % 9 = 1; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 2) (d₂ := 4) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 0; guard_hyp h2 : a % 9 = 2; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 3) (d₂ := 5) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 0; guard_hyp h2 : a % 9 = 3; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 0; guard_hyp h2 : a % 9 = 4; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 4) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 0; guard_hyp h2 : a % 9 = 5; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 3) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 0; guard_hyp h2 : a % 9 = 6; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 0; guard_hyp h2 : a % 9 = 7; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 2) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 0; guard_hyp h2 : a % 9 = 8; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 5) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 1; guard_hyp h2 : a % 9 = 0; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 1; guard_hyp h2 : a % 9 = 1; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 3) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 1; guard_hyp h2 : a % 9 = 2; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 2) (d₂ := 4) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 1; guard_hyp h2 : a % 9 = 3; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 1; guard_hyp h2 : a % 9 = 4; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 3) (d₂ := 5) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 1; guard_hyp h2 : a % 9 = 5; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 2) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 1; guard_hyp h2 : a % 9 = 6; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 1; guard_hyp h2 : a % 9 = 7; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 5) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 1; guard_hyp h2 : a % 9 = 8; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 4) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 2; guard_hyp h2 : a % 9 = 0; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 2; guard_hyp h2 : a % 9 = 1; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 2) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 2; guard_hyp h2 : a % 9 = 2; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 3) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 2; guard_hyp h2 : a % 9 = 3; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 2; guard_hyp h2 : a % 9 = 4; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 2) (d₂ := 4) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 2; guard_hyp h2 : a % 9 = 5; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 5) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 2; guard_hyp h2 : a % 9 = 6; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 2; guard_hyp h2 : a % 9 = 7; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 4) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 2; guard_hyp h2 : a % 9 = 8; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 3) (d₂ := 5) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 3; guard_hyp h2 : a % 9 = 0; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 3; guard_hyp h2 : a % 9 = 1; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 5) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 3; guard_hyp h2 : a % 9 = 2; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 2) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 3; guard_hyp h2 : a % 9 = 3; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 3; guard_hyp h2 : a % 9 = 4; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 3) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 3; guard_hyp h2 : a % 9 = 5; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 4) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 3; guard_hyp h2 : a % 9 = 6; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 3; guard_hyp h2 : a % 9 = 7; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 3) (d₂ := 5) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 3; guard_hyp h2 : a % 9 = 8; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 2) (d₂ := 4) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 4; guard_hyp h2 : a % 9 = 0; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 4; guard_hyp h2 : a % 9 = 1; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 4) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 4; guard_hyp h2 : a % 9 = 2; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 5) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 4; guard_hyp h2 : a % 9 = 3; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 4; guard_hyp h2 : a % 9 = 4; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 2) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 4; guard_hyp h2 : a % 9 = 5; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 3) (d₂ := 5) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 4; guard_hyp h2 : a % 9 = 6; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 4; guard_hyp h2 : a % 9 = 7; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 2) (d₂ := 4) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 4; guard_hyp h2 : a % 9 = 8; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 3) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 5; guard_hyp h2 : a % 9 = 0; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 5; guard_hyp h2 : a % 9 = 1; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 3) (d₂ := 5) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 5; guard_hyp h2 : a % 9 = 2; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 4) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 5; guard_hyp h2 : a % 9 = 3; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 5; guard_hyp h2 : a % 9 = 4; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 5) ho (by norm_num) (Or.inr rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 5; guard_hyp h2 : a % 9 = 5; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 2) (d₂ := 4) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 5; guard_hyp h2 : a % 9 = 6; simpa using hnonneg)
      | (guard_hyp h1 : t % 6 = 5; guard_hyp h2 : a % 9 = 7; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 1) (d₂ := 3) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))
      | (guard_hyp h1 : t % 6 = 5; guard_hyp h2 : a % 9 = 8; (have hpair := pair_block_le (t := t) (o := o) (d₁ := 0) (d₂ := 2) ho (by norm_num) (Or.inl rfl); rw [hR] at hpair; simpa using hpair))


theorem suppressionBound_one (t : ℕ) :
    suppressionBound t 1 = ((t : ℝ) + 5) / 2 := by
  unfold suppressionBound
  norm_num
  ring

theorem wordCount_one_le_bound (t : ℕ) (a : ℤ) :
    (wordCount t 1 a : ℝ) ≤ suppressionBound t 1 := by
  induction t using Nat.twoStepInduction with
  | zero => exact wordCount_le_bound_of_t_le_five (by norm_num) a
  | one => exact wordCount_le_bound_of_t_le_five (by norm_num) a
  | more t ih1 ih2 =>
      have hrec : ∀ m : ℕ, wordCount (m + 1) 1 a = wordCount m 1 a +
          if (a : ZMod 3) = (2 : ZMod 3) ^ m then 1 else 0 := by
        intro m
        have h := wordCount_succ_succ m 0 a
        simpa [wordCount_zero] using h
      have hterm : (if (a : ZMod 3) = (2 : ZMod 3) ^ t then 1 else 0) +
          (if (a : ZMod 3) = (2 : ZMod 3) ^ (t + 1) then 1 else 0) ≤ 1 := by
        by_cases h1 : (a : ZMod 3) = (2 : ZMod 3) ^ t <;>
          by_cases h2 : (a : ZMod 3) = (2 : ZMod 3) ^ (t + 1)
        · exfalso
          have heq : (2 : ZMod 3) ^ t = (2 : ZMod 3) ^ (t + 1) := by rw [← h1, h2]
          rw [pow_succ] at heq
          have hsq : ((2 : ZMod 3) ^ t) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm t 2, pow_mul]
            have h22 : (2 : ZMod 3) ^ 2 = 1 := by decide
            rw [h22, one_pow]
          have hmul := congrArg (· * (2 : ZMod 3) ^ t) heq
          rw [← pow_two, hsq] at hmul
          have hrhs : (2 : ZMod 3) ^ t * 2 * (2 : ZMod 3) ^ t = 2 := by
            calc (2 : ZMod 3) ^ t * 2 * (2 : ZMod 3) ^ t
                = ((2 : ZMod 3) ^ t) ^ 2 * 2 := by ring
              _ = 2 := by rw [hsq]; norm_num
          rw [hrhs] at hmul
          exact absurd hmul (by decide)
        · rw [if_pos h1, if_neg h2]
        · rw [if_neg h1, if_pos h2]
        · rw [if_neg h1, if_neg h2]
          norm_num
      have hcount : wordCount (t + 2) 1 a ≤ wordCount t 1 a + 1 := by
        have e1 := hrec t
        have e2 : wordCount (t + 2) 1 a = wordCount (t + 1) 1 a +
            if (a : ZMod 3) = (2 : ZMod 3) ^ (t + 1) then 1 else 0 := hrec (t + 1)
        omega
      have hbound : suppressionBound (t + 2) 1 = suppressionBound t 1 + 1 := by
        rw [suppressionBound_one, suppressionBound_one]
        push_cast
        ring
      have hcast : (wordCount (t + 2) 1 a : ℝ) ≤ (wordCount t 1 a : ℝ) + 1 := by
        exact_mod_cast hcount
      linarith [ih1, hcast, hbound.le]

/-- Bound at level `o - 1`, rewritten with the block coefficient. -/
theorem suppressionBound_pred_eq {m o : ℕ} (ho : 2 ≤ o) :
    suppressionBound m (o - 1)
      = ((3 / 2) / (3 ^ (o - 1) * ((o - 1).factorial : ℝ)))
        * ((m : ℝ) + 3 * o - 1) ^ (o - 1) := by
  unfold suppressionBound
  rw [div_pow]
  have hcast : ((o - 1 : ℕ) : ℝ) = (o : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hcast]
  field_simp
  ring_nf

/-- One recursion term is bounded by the block coefficient times the
allowed indicator. -/
theorem term_le {o m : ℕ} (ho : 2 ≤ o) (a : ℤ)
    (ih : ∀ t (b : ℤ), (wordCount t (o - 1) b : ℝ) ≤ suppressionBound t (o - 1)) :
    ((if (a : ZMod 3) = (2 : ZMod 3) ^ m
        then wordCount m (o - 1) ((a - 2 ^ m) / 3) else 0 : ℕ) : ℝ)
      ≤ ((3 / 2) / (3 ^ (o - 1) * ((o - 1).factorial : ℝ)))
        * (if allowed a m then ((m : ℝ) + 3 * o - 1) ^ (o - 1) else 0) := by
  by_cases hallow : allowed a m
  · rw [if_pos hallow, if_pos hallow.1]
    calc (wordCount m (o - 1) ((a - 2 ^ m) / 3) : ℝ)
        ≤ suppressionBound m (o - 1) := ih m _
      _ = _ := suppressionBound_pred_eq ho
  · rw [if_neg hallow]
    by_cases hpar : (a : ZMod 3) = (2 : ZMod 3) ^ m
    · rw [if_pos hpar]
      have hdead : (a : ZMod 9) = (2 : ZMod 9) ^ m := by
        by_contra hne
        exact hallow ⟨hpar, hne⟩
      have hdvd9 : (9 : ℤ) ∣ a - 2 ^ m := by
        have hz : ((a - 2 ^ m : ℤ) : ZMod 9) = 0 := by
          push_cast
          rw [hdead, sub_self]
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 2 ^ m) 9).mp hz
        exact_mod_cast h
      obtain ⟨k, hk⟩ := hdvd9
      have hquot : (a - 2 ^ m) / 3 = 3 * k := by omega
      have hzero : wordCount m (o - 1) ((a - 2 ^ m) / 3) = 0 := by
        apply wordCount_eq_zero_of_three_dvd (by omega)
        rw [hquot]
        exact ⟨k, by ring⟩
      simp [hzero]
    · rw [if_neg hpar]
      simp

/-- The block integral, times the coefficient, is exactly the increment
of the bound over six steps. -/
theorem coeff_block_integral_eq {t n : ℕ} :
    ((3 / 2) / (3 ^ (n + 1) * ((n + 1).factorial : ℝ)))
        * ((1 / 3) * ∫ x in ((t : ℝ) + 3 * (n + 2) + 2)..((t : ℝ) + 3 * (n + 2) + 8),
          x ^ (n + 1))
      = suppressionBound (t + 6) (n + 2) - suppressionBound t (n + 2) := by
  rw [integral_pow]
  unfold suppressionBound
  rw [show (n + 2).factorial = (n + 2) * (n + 1).factorial from Nat.factorial_succ (n + 1)]
  push_cast
  rw [div_pow, div_pow]
  field_simp
  ring


/-- Full integrality suppression bound (jackrichardson n-8f4f830739):
`N(t,o;a) ≤ (3/2) * ((t + 3o + 2)/3)^o / o!` for `o ≥ 1`. -/
theorem wordCount_le_suppressionBound {o : ℕ} (ho : 1 ≤ o) (t : ℕ) (a : ℤ) :
    (wordCount t o a : ℝ) ≤ suppressionBound t o := by
  induction o generalizing t a with
  | zero => omega
  | succ o ih =>
      cases o with
      | zero => exact wordCount_one_le_bound t a
      | succ n =>
          -- o = n + 2 ≥ 2; ih is the bound at level n + 1
          induction t using Nat.strong_induction_on with
          | _ t iht =>
              by_cases ht : t ≤ 5
              · exact wordCount_le_bound_of_t_le_five ht a
              · set s := t - 6 with hs
                have ht6 : t = s + 6 := by omega
                have hrec : ∀ m : ℕ, wordCount (m + 1) (n + 2) a
                    = wordCount m (n + 2) a +
                      if (a : ZMod 3) = (2 : ZMod 3) ^ m
                        then wordCount m (n + 1) ((a - 2 ^ m) / 3) else 0 := by
                  intro m
                  exact wordCount_succ_succ m (n + 1) a
                have htele : (wordCount t (n + 2) a : ℝ)
                    = (wordCount s (n + 2) a : ℝ) + ∑ i ∈ Finset.range 6,
                      ((if (a : ZMod 3) = (2 : ZMod 3) ^ (s + i)
                          then wordCount (s + i) (n + 1) ((a - 2 ^ (s + i)) / 3)
                          else 0 : ℕ) : ℝ) := by
                  have e0 : wordCount (s + 1) (n + 2) a = wordCount s (n + 2) a +
                      if (a : ZMod 3) = (2 : ZMod 3) ^ s
                        then wordCount s (n + 1) ((a - 2 ^ s) / 3) else 0 := hrec s
                  have e1 : wordCount (s + 2) (n + 2) a = wordCount (s + 1) (n + 2) a +
                      if (a : ZMod 3) = (2 : ZMod 3) ^ (s + 1)
                        then wordCount (s + 1) (n + 1) ((a - 2 ^ (s + 1)) / 3) else 0 :=
                    hrec (s + 1)
                  have e2 : wordCount (s + 3) (n + 2) a = wordCount (s + 2) (n + 2) a +
                      if (a : ZMod 3) = (2 : ZMod 3) ^ (s + 2)
                        then wordCount (s + 2) (n + 1) ((a - 2 ^ (s + 2)) / 3) else 0 :=
                    hrec (s + 2)
                  have e3 : wordCount (s + 4) (n + 2) a = wordCount (s + 3) (n + 2) a +
                      if (a : ZMod 3) = (2 : ZMod 3) ^ (s + 3)
                        then wordCount (s + 3) (n + 1) ((a - 2 ^ (s + 3)) / 3) else 0 :=
                    hrec (s + 3)
                  have e4 : wordCount (s + 5) (n + 2) a = wordCount (s + 4) (n + 2) a +
                      if (a : ZMod 3) = (2 : ZMod 3) ^ (s + 4)
                        then wordCount (s + 4) (n + 1) ((a - 2 ^ (s + 4)) / 3) else 0 :=
                    hrec (s + 4)
                  have e5 : wordCount (s + 6) (n + 2) a = wordCount (s + 5) (n + 2) a +
                      if (a : ZMod 3) = (2 : ZMod 3) ^ (s + 5)
                        then wordCount (s + 5) (n + 1) ((a - 2 ^ (s + 5)) / 3) else 0 :=
                    hrec (s + 5)
                  have hnat : wordCount (s + 6) (n + 2) a = wordCount s (n + 2) a +
                      ∑ i ∈ Finset.range 6,
                        (if (a : ZMod 3) = (2 : ZMod 3) ^ (s + i)
                          then wordCount (s + i) (n + 1) ((a - 2 ^ (s + i)) / 3)
                          else 0) := by
                    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
                    norm_num
                    omega
                  rw [ht6]
                  exact_mod_cast hnat
                have hcoeff_nonneg :
                    0 ≤ (3 / 2 : ℝ) / (3 ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
                  positivity
                have hsum_le : (∑ i ∈ Finset.range 6,
                      ((if (a : ZMod 3) = (2 : ZMod 3) ^ (s + i)
                          then wordCount (s + i) (n + 1) ((a - 2 ^ (s + i)) / 3)
                          else 0 : ℕ) : ℝ))
                    ≤ suppressionBound (s + 6) (n + 2) - suppressionBound s (n + 2) := by
                  calc _ ≤ ∑ i ∈ Finset.range 6,
                        ((3 / 2 : ℝ) / (3 ^ (n + 1) * ((n + 1).factorial : ℝ)))
                          * (if allowed a (s + i)
                              then ((s : ℝ) + i + 3 * (n + 2) - 1) ^ (n + 1) else 0) := by
                        apply Finset.sum_le_sum
                        intro i _
                        have h := term_le (o := n + 2) (m := s + i) (by omega) a
                          (fun t b => ih (by omega) t b)
                        simpa [Nat.add_sub_cancel] using h
                    _ = ((3 / 2 : ℝ) / (3 ^ (n + 1) * ((n + 1).factorial : ℝ)))
                          * ∑ i ∈ Finset.range 6,
                            (if allowed a (s + i)
                              then ((s : ℝ) + i + 3 * (n + 2) - 1) ^ (n + 1) else 0) := by
                        rw [Finset.mul_sum]
                    _ ≤ ((3 / 2 : ℝ) / (3 ^ (n + 1) * ((n + 1).factorial : ℝ)))
                          * ((1 / 3) * ∫ x in ((s : ℝ) + 3 * (n + 2) + 2)..
                              ((s : ℝ) + 3 * (n + 2) + 8), x ^ (n + 1)) := by
                        apply mul_le_mul_of_nonneg_left _ hcoeff_nonneg
                        have hblock := block_sum_le (t := s) (o := n + 2) (by omega) a
                        simpa [Nat.add_sub_cancel] using hblock
                    _ = suppressionBound (s + 6) (n + 2)
                          - suppressionBound s (n + 2) :=
                        coeff_block_integral_eq (t := s) (n := n)
                have hs_bound : (wordCount s (n + 2) a : ℝ)
                    ≤ suppressionBound s (n + 2) := iht s (by omega)
                rw [htele, ht6]
                linarith [hs_bound, hsum_le]

#print axioms wordCount_le_suppressionBound

end IntegralitySuppressionBound
