import Collatz.Ledger.ShortcutForkFirstContact
import Collatz.Ledger.ShortcutCriticalEntry

/-! # All alternative branches at a prescribed odd return -/

namespace CollatzConjecture

open Function

private theorem shortcutArms_append (i j x : ℕ) :
    shortcutStep^[i + j] x = shortcutStep^[j] (shortcutStep^[i] x) := by
  rw [Nat.add_comm, iterate_add_apply]

private theorem shortcutArms_join_reach {n x z t : ℕ}
    (hn : shortcutReachesTarget x n) (hx : shortcutStep^[t] x = z) :
    shortcutReachesTarget z n := by
  obtain ⟨i, hi⟩ := hn
  exact ⟨i + t, by rw [shortcutArms_append, hi, hx]⟩

private theorem shortcutArms_odd_return {p z e : ℕ} (hp : Odd p) (he : 0 < e)
    (h : 3 * p + 1 = 2 ^ e * z) : shortcutStep^[e] p = z := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  simpa using shortcutOddParent_suffix_height hp h (j := j) le_rfl

/-- Every visitor to a target either starts on its halving ray or visits
    an odd parent that enters that ray. The parent is specified by its full
    division count, with no bound on this count. -/
theorem shortcutReachesTarget_odd_parent_or_halving {z n : ℕ}
    (hn : shortcutReachesTarget z n) :
    (∃ j, n = 2 ^ j * z) ∨
      ∃ q j, Odd q ∧ 3 * q + 1 = 2 ^ (j + 1) * z ∧ shortcutReachesTarget q n := by
  obtain ⟨t, ht⟩ := hn
  induction t generalizing n with
  | zero =>
      exact .inl ⟨0, by simpa using ht⟩
  | succ t ih =>
      have hnext : shortcutStep^[t] (shortcutStep n) = z := by
        simpa only [iterate_succ_apply] using ht
      rcases ih hnext with ⟨j, hj⟩ | ⟨q, j, hq, heq, k, hk⟩
      · by_cases he : Even n
        · have hmod := Nat.even_iff.mp he
          have hn' : n = 2 * shortcutStep n := by
            rw [shortcutStep, ite_eq_left he]
            omega
          refine .inl ⟨j + 1, ?_⟩
          rw [hn', hj, pow_succ]
          ring
        · have hmod : n % 2 ≠ 0 := fun h => he (Nat.even_iff.mpr h)
          have hn' : 3 * n + 1 = 2 * shortcutStep n := by
            rw [shortcutStep, ite_eq_right he]
            omega
          refine .inr ⟨n, j, Nat.not_even_iff_odd.mp he, ?_, ⟨0, by simp⟩⟩
          rw [hn', hj, pow_succ]
          ring
      · exact .inr ⟨q, j, hq, heq, k + 1, by simpa only [iterate_succ_apply] using hk⟩

private theorem shortcutArms_hit_times_eq {n z i j : ℕ} (hz : HasUnboundedOrbit z)
    (hi : shortcutStep^[i] n = z) (hj : shortcutStep^[j] n = z) : i = j := by
  have h := (shortcutWitnessLags_eq (a := z) (n := n) (i := i) (j := 0)
    (i' := j) (j' := 0) hz (by simpa using hi) (by simpa using hj)).1
  omega

private theorem shortcutArms_misses_odd_parent_of_halving {z p j e : ℕ}
    (hp : Odd p) (he : 0 < e) (hpz : 3 * p + 1 = 2 ^ e * z)
    (hz : HasUnboundedOrbit z) : ¬ shortcutReachesTarget p (2 ^ j * z) := by
  rintro ⟨i, hi⟩
  have hf := shortcutArms_odd_return hp he hpz
  have hloop : shortcutStep^[i + e] (2 ^ j * z) = z := by
    rw [shortcutArms_append, hi, hf]
  have hj := shortcutArms_hit_times_eq hz hloop (shortcutFork_halvings j z)
  have hpow : (2 : ℕ) ^ j * z = 2 ^ i * (2 ^ e * z) := by rw [← mul_assoc, ← pow_add, hj]
  rw [hpow, shortcutFork_halvings] at hi
  have hi' : p = 2 ^ e * z := hi.symm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  apply (Nat.not_even_iff_odd.mpr hp)
  rw [hi', pow_succ]
  exact ⟨2 ^ r * z, by ring⟩

/-- Different odd parents of the same unbounded target have disjoint visitors. -/
theorem shortcutArms_no_two_odd_parents {p q z n f e : ℕ}
    (hp : Odd p) (hq : Odd q) (hne : p ≠ q) (hz : HasUnboundedOrbit z)
    (he : 0 < e) (hf : 0 < f)
    (hpz : 3 * p + 1 = 2 ^ e * z) (hqz : 3 * q + 1 = 2 ^ f * z)
    (ha : shortcutReachesTarget p n) (hb : shortcutReachesTarget q n) : False := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  rcases le_total e f with h | h
  · have H := shortcutFork_firstContact_of_independent_prefixes hp hq hne hz ha hb hpz hqz h
    exact H.2.2 0 (by omega) 0 (by omega) rfl
  · have H := shortcutFork_firstContact_of_independent_prefixes hq hp hne.symm hz hb ha hqz hpz h
    exact H.2.2 0 (by omega) 0 (by omega) rfl

/-- A visitor to a halving state on an unbounded ray cannot also visit an
    odd parent that joins at or below the top of that halving segment. -/
theorem shortcutArms_halving_arm_misses_odd_parent {q z n f k : ℕ}
    (hq : Odd q) (hf : 0 < f) (hfk : f ≤ k) (hqz : 3 * q + 1 = 2 ^ f * z)
    (hz : HasUnboundedOrbit z) (hhigh : shortcutReachesTarget (2 ^ k * z) n) :
    ¬ shortcutReachesTarget q n := by
  obtain ⟨j, hj⟩ := hhigh
  rintro ⟨i, hi⟩
  have hqHit : shortcutStep^[i + f] n = z := by
    rw [shortcutArms_append, hi, shortcutArms_odd_return hq hf hqz]
  have hzHit : shortcutStep^[j + k] n = z := by
    rw [shortcutArms_append, hj, shortcutFork_halvings]
  have ht := shortcutArms_hit_times_eq hz hqHit hzHit
  have hsteps : shortcutStep^[k - f] (2 ^ k * z) = 2 ^ f * z := by
    rw [show (2 : ℕ) ^ k * z = 2 ^ (k - f) * (2 ^ f * z) by
      rw [← mul_assoc, ← pow_add, show k - f + f = k by omega]]
    exact shortcutFork_halvings _ _
  rw [show i = j + (k - f) by omega, shortcutArms_append, hj, hsteps] at hi
  apply (Nat.not_even_iff_odd.mpr hq)
  rw [← hi]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  rw [pow_succ]
  exact ⟨2 ^ r * z, by ring⟩

/-- At any odd edge of an escaping ray, all bypass visitors are partitioned
    into the high even arm, the smaller odd-parent arms, and pure halving
    starts below the even arm. The high arm starts one extra halving above
    the old parent's full division count. -/
theorem shortcut_bypass_iff_all_gap_arms {p z n e : ℕ}
    (hp : Odd p) (he : 0 < e) (hpz : 3 * p + 1 = 2 ^ e * z)
    (hz : HasUnboundedOrbit z) :
    (shortcutReachesTarget z n ∧ ¬ shortcutReachesTarget p n) ↔
      shortcutReachesTarget (2 ^ (e + 1) * z) n ∨
        (∃ q f, Odd q ∧ 0 < f ∧ f < e ∧ 3 * q + 1 = 2 ^ f * z ∧
          shortcutReachesTarget q n) ∨
        (∃ j ≤ e, n = 2 ^ j * z) := by
  have hzpos : 0 < z := by
    by_contra h
    have hzero : z = 0 := by omega
    rw [hzero, mul_zero] at hpz
    omega
  constructor
  · rintro ⟨hvis, hmiss⟩
    rcases shortcutReachesTarget_odd_parent_or_halving hvis with ⟨j, rfl⟩ | ⟨q, j, hq, hfq, hr⟩
    · by_cases hj : j ≤ e
      · exact .inr (.inr ⟨j, hj, rfl⟩)
      · left
        refine ⟨j - (e + 1), ?_⟩
        rw [show (2 : ℕ) ^ j * z = 2 ^ (j - (e + 1)) * (2 ^ (e + 1) * z) by
          rw [← mul_assoc, ← pow_add, show j - (e + 1) + (e + 1) = j by omega]]
        exact shortcutFork_halvings _ _
    · by_cases hlt : j + 1 < e
      · exact .inr (.inl ⟨q, j + 1, hq, by omega, hlt, hfq, hr⟩)
      · have hne : j + 1 ≠ e := by
          intro h
          rw [h, ← hpz] at hfq
          have : q = p := by omega
          exact hmiss (this ▸ hr)
        have hne' : j + 1 ≠ e + 1 := by
          intro h
          rw [h, pow_succ, show (2 : ℕ)^e * 2 * z = 2 * (2 ^ e * z) by ring, ← hpz] at hfq
          omega
        have hblock := shortcutOddParent_suffix_height hq hfq (j := j - (e + 1)) (by omega)
        rw [show j - (j - (e + 1)) = e + 1 by omega] at hblock
        exact .inl (shortcutArms_join_reach hr hblock)
  · rintro (high | lower | entry)
    · exact ⟨shortcutArms_join_reach high (shortcutFork_halvings (e + 1) z),
        shortcutArms_halving_arm_misses_odd_parent hp he (by omega) hpz hz high⟩
    · obtain ⟨q, f, hq, hf, hlt, hqz, hreach⟩ := lower
      have hne : p ≠ q := by
        intro h
        rw [← h, hpz] at hqz
        have hpows : (2 : ℕ)^f < 2 ^ e := Nat.pow_lt_pow_right (by decide) hlt
        exact (ne_of_gt (Nat.mul_lt_mul_of_pos_right hpows hzpos)) hqz
      exact ⟨shortcutArms_join_reach hreach (shortcutArms_odd_return hq hf hqz),
        fun h => shortcutArms_no_two_odd_parents hp hq hne hz he hf hpz hqz h hreach⟩
    · obtain ⟨j, _, rfl⟩ := entry
      exact ⟨⟨j, shortcutFork_halvings j z⟩, shortcutArms_misses_odd_parent_of_halving hp he hpz hz⟩

/-- A source below the target can contribute only through a genuine arm,
    with no entry-state exceptions. -/
theorem shortcut_bypass_iff_all_gap_arms_of_lt {p z n e : ℕ}
    (hp : Odd p) (he : 0 < e) (hpz : 3 * p + 1 = 2 ^ e * z)
    (hz : HasUnboundedOrbit z) (hn : n < z) :
    (shortcutReachesTarget z n ∧ ¬ shortcutReachesTarget p n) ↔
      shortcutReachesTarget (2 ^ (e + 1) * z) n ∨
        (∃ q f, Odd q ∧ 0 < f ∧ f < e ∧ 3 * q + 1 = 2 ^ f * z ∧
          shortcutReachesTarget q n) := by
  constructor
  · intro h
    rcases (shortcut_bypass_iff_all_gap_arms hp he hpz hz).1 h with ha | hb | ⟨j, _, hEq⟩
    · exact .inl ha
    · exact .inr hb
    · have hpow : z ≤ 2 ^ j * z := by
        simpa using Nat.mul_le_mul_right z (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) :
          1 ≤ (2 : ℕ) ^ j)
      omega
  · rintro (ha | hb)
    · exact (shortcut_bypass_iff_all_gap_arms hp he hpz hz).2 (.inl ha)
    · exact (shortcut_bypass_iff_all_gap_arms hp he hpz hz).2 (.inr (.inl hb))

#print axioms shortcutReachesTarget_odd_parent_or_halving
#print axioms shortcutArms_no_two_odd_parents
#print axioms shortcutArms_halving_arm_misses_odd_parent
#print axioms shortcut_bypass_iff_all_gap_arms
#print axioms shortcut_bypass_iff_all_gap_arms_of_lt

end CollatzConjecture
