import Mathlib

/-!
Complement intercept formula + gap5 family obstruction
(lean-9525dfec9830, source thinking-h n-26ac25f787; lean-f draft,
do not submit until taken properly).

For odd positions `P` in a word of length `l`, with complement
`C`, intercept `b_P = sum_{p in P} 3^(#{q in P : q > p}) 2^p`
(the sorted form `sum_j 3^(a-1-j) 2^(p_j)`), we prove
`b_P + 2^l = 3^|P| + sum_{c in C} 2^c 3^(#{q in P : q > c})`.
With `c_i` the `i`-th complement element (1-indexed) the exponent
`#{q in P : q > c_i}` equals `a + i - 1 - c_i`, the stated form.

Gap5 family: complement `{1, t, t+1}`, `l >= 8`, `4 <= t <= l-2`,
gives `b_P = 5 * 3^(l-4) + 2^t * 3^(l-t-1) - 2^l`, and for
`X = 92 + 243 k` the 3-adic valuation of `2^l X - b_P` is exactly
1 if `t < l - 2` and exactly 2 if `t = l - 2`, stated in exact
divisibility form.  (The extra hypothesis `(X+1)/3 = 4 mod 9` in
the delegate is implied by `X = 92 mod 243`, so the stronger
statement without it is proved.)
-/

namespace Collatz.Community.Ledger.ComplementIntercept

open Finset

/-- Intercept of odd-position set `P`, order-free form. -/
def intercept (P : Finset Nat) : Nat :=
  ∑ p ∈ P, 3 ^ (P.filter (p < ·)).card * 2 ^ p

/-- Complement sum for `P` against complement set `C`. -/
def compSum (P C : Finset Nat) : Nat :=
  ∑ c ∈ C, 2 ^ c * 3 ^ (P.filter (c < ·)).card

theorem intercept_insert_max {P : Finset Nat} {l : Nat}
    (hlP : l ∉ P) (hlt : ∀ p ∈ P, p < l) :
    intercept (insert l P) = 2 ^ l + 3 * intercept P := by
  unfold intercept
  rw [Finset.sum_insert hlP]
  have htop : ((insert l P).filter (l < ·)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact lt_irrefl _
    · exact not_lt.mpr (le_of_lt (hlt p hp))
  rw [htop]
  simp only [pow_zero, one_mul]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hfil : (insert l P).filter (p < ·)
      = insert l (P.filter (p < ·)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hq, hpq⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hq, hpq⟩
    · rintro (rfl | ⟨hq, hpq⟩)
      · exact ⟨Or.inl rfl, hlt p hp⟩
      · exact ⟨Or.inr hq, hpq⟩
  have hlfil : l ∉ P.filter (p < ·) := by
    simp only [Finset.mem_filter]
    exact fun h => hlP h.1
  rw [hfil, Finset.card_insert_of_notMem hlfil, pow_succ]
  ring

theorem compSum_insert_left_max {P C : Finset Nat} {l : Nat}
    (hlP : l ∉ P) (hlt : ∀ c ∈ C, c < l) :
    compSum (insert l P) C = 3 * compSum P C := by
  unfold compSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hfil : (insert l P).filter (c < ·)
      = insert l (P.filter (c < ·)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hq, hcq⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hq, hcq⟩
    · rintro (rfl | ⟨hq, hcq⟩)
      · exact ⟨Or.inl rfl, hlt c hc⟩
      · exact ⟨Or.inr hq, hcq⟩
  have hlfil : l ∉ P.filter (c < ·) := by
    simp only [Finset.mem_filter]
    exact fun h => hlP h.1
  rw [hfil, Finset.card_insert_of_notMem hlfil, pow_succ]
  ring

theorem compSum_insert_right_max {P C : Finset Nat} {l : Nat}
    (hlC : l ∉ C) (hlt : ∀ p ∈ P, p < l) :
    compSum P (insert l C) = compSum P C + 2 ^ l := by
  unfold compSum
  rw [Finset.sum_insert hlC]
  have htop : (P.filter (l < ·)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    exact not_lt.mpr (le_of_lt (hlt p hp))
  rw [htop]
  simp [add_comm]

/-- Complement intercept formula. -/
theorem complement_intercept : ∀ (l : Nat) (P : Finset Nat),
    P ⊆ Finset.range l →
    intercept P + 2 ^ l
      = 3 ^ P.card + compSum P (Finset.range l \ P) := by
  intro l
  induction l with
  | zero =>
    intro P hP
    have : P = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      have := hP hp
      simp at this
    subst this
    simp [intercept, compSum]
  | succ l ih =>
    intro P hP
    by_cases hlP : l ∈ P
    · set P' := P.erase l with hP'
      have hPeq : P = insert l P' := (Finset.insert_erase hlP).symm
      have hP'sub : P' ⊆ Finset.range l := by
        intro p hp
        have hpP : p ∈ P := Finset.mem_of_mem_erase hp
        have hpl : p ≠ l := (Finset.mem_erase.mp hp).1
        have := hP hpP
        simp only [Finset.mem_range] at this ⊢
        omega
      have hlt : ∀ p ∈ P', p < l := by
        intro p hp
        have := hP'sub hp
        exact Finset.mem_range.mp this
      have hcomp : Finset.range (l + 1) \ P
          = Finset.range l \ P' := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_range]
        constructor
        · rintro ⟨hq, hqP⟩
          have hql : q ≠ l := fun h => hqP (h ▸ hlP)
          refine ⟨by omega, fun hqP' => hqP ?_⟩
          exact Finset.mem_of_mem_erase hqP'
        · rintro ⟨hq, hqP'⟩
          refine ⟨by omega, fun hqP => hqP' ?_⟩
          rw [Finset.mem_erase]
          exact ⟨by omega, hqP⟩
      have hclt : ∀ c ∈ Finset.range l \ P', c < l := by
        intro c hc
        exact Finset.mem_range.mp (Finset.mem_sdiff.mp hc).1
      have ih' := ih P' hP'sub
      have hlP' : l ∉ P' := by rw [hP']; simp
      rw [hcomp, hPeq, intercept_insert_max hlP' hlt,
        compSum_insert_left_max hlP' hclt,
        Finset.card_insert_of_notMem hlP']
      rw [pow_succ]
      have h3 : (3 : Nat) ^ (P'.card + 1) = 3 * 3 ^ P'.card := by
        rw [pow_succ]; ring
      rw [h3]
      omega
    · have hPsub : P ⊆ Finset.range l := by
        intro p hp
        have := hP hp
        simp only [Finset.mem_range] at this ⊢
        by_contra hge
        push_neg at hge
        have : p = l := by omega
        exact hlP (this ▸ hp)
      have hlt : ∀ p ∈ P, p < l := by
        intro p hp
        exact Finset.mem_range.mp (hPsub hp)
      have hcomp : Finset.range (l + 1) \ P
          = insert l (Finset.range l \ P) := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_range,
          Finset.mem_insert]
        constructor
        · rintro ⟨hq, hqP⟩
          by_cases hql : q = l
          · exact Or.inl hql
          · exact Or.inr ⟨by omega, hqP⟩
        · rintro (rfl | ⟨hq, hqP⟩)
          · exact ⟨by omega, hlP⟩
          · exact ⟨by omega, hqP⟩
      have hlC : l ∉ Finset.range l \ P := by
        simp
      have ih' := ih P hPsub
      rw [hcomp, compSum_insert_right_max hlC hlt]
      have h2 : (2 : Nat) ^ (l + 1) = 2 * 2 ^ l := by ring
      rw [h2]
      omega

/-- Gap5 complement sum: complement `{1, t, t+1}` in length `l`. -/
theorem gap5_compSum {l t : Nat} (hl : 8 ≤ l) (ht : 4 ≤ t)
    (htl : t ≤ l - 2) :
    compSum (Finset.range l \ {1, t, t + 1}) {1, t, t + 1}
      = 2 * 3 ^ (l - 4) + 2 ^ t * 3 ^ (l - t - 2)
        + 2 ^ (t + 1) * 3 ^ (l - t - 2) := by
  set P := Finset.range l \ {1, t, t + 1} with hP
  have hcard1 : (P.filter (1 < ·)).card = l - 4 := by
    have hset : P.filter (1 < ·)
        = Finset.Ioc 1 (l - 1) \ {t, t + 1} := by
      ext q
      simp only [hP, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ioc, not_or]
      constructor
      · rintro ⟨⟨hq, hq1, hqt, hqt1⟩, h1q⟩
        exact ⟨⟨h1q, by omega⟩, by simp [hqt, hqt1]⟩
      · rintro ⟨⟨h1q, hql⟩, hq⟩
        push_neg at hq
        exact ⟨⟨by omega, by omega, hq.1, hq.2⟩, h1q⟩
    have hpair : ({t, t + 1} : Finset Nat).card = 2 := by
      rw [Finset.card_pair (by omega)]
    have hsubpair : ({t, t + 1} : Finset Nat) ⊆ Finset.Ioc 1 (l - 1) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_Ioc]
      rcases hq with rfl | rfl <;> omega
    rw [hset, Finset.card_sdiff, Nat.card_Ioc,
      Finset.inter_eq_left.mpr hsubpair, hpair]
    omega
  have hcardt : (P.filter (t < ·)).card = l - t - 2 := by
    have hset : P.filter (t < ·) = Finset.Ioc (t + 1) (l - 1) := by
      ext q
      simp only [hP, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ioc, not_or]
      constructor
      · rintro ⟨⟨hq, -, hqt, hqt1⟩, htq⟩
        exact ⟨by omega, by omega⟩
      · rintro ⟨htq, hql⟩
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    rw [hset, Nat.card_Ioc]
    omega
  have hcardt1 : (P.filter (t + 1 < ·)).card = l - t - 2 := by
    have hset : P.filter (t + 1 < ·) = Finset.Ioc (t + 1) (l - 1) := by
      ext q
      simp only [hP, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ioc, not_or]
      constructor
      · rintro ⟨⟨hq, -, -, -⟩, htq⟩
        exact ⟨htq, by omega⟩
      · rintro ⟨htq, hql⟩
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, htq⟩
    rw [hset, Nat.card_Ioc]
    omega
  unfold compSum
  have h1t : (1 : Nat) ∉ ({t, t + 1} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have htt1 : t ∉ ({t + 1} : Finset Nat) := by
    simp only [Finset.mem_singleton]
    omega
  rw [Finset.sum_insert h1t, Finset.sum_insert htt1,
    Finset.sum_singleton, hcard1, hcardt, hcardt1]
  ring

/-- Gap5 intercept formula, integer form. -/
theorem gap5_intercept {l t : Nat} (hl : 8 ≤ l) (ht : 4 ≤ t)
    (htl : t ≤ l - 2) :
    (intercept (Finset.range l \ {1, t, t + 1}) : Int)
      = 5 * 3 ^ (l - 4) + 2 ^ t * 3 ^ (l - t - 1) - 2 ^ l := by
  have hcomp : Finset.range l \ (Finset.range l \ {1, t, t + 1})
      = {1, t, t + 1} := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hqP⟩
      by_contra hqC
      push_neg at hqC
      exact hqP ⟨hq, by simp [hqC.1, hqC.2.1, hqC.2.2]⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, by simp⟩
      · exact ⟨by omega, by simp⟩
      · exact ⟨by omega, by simp⟩
  have hcardP : (Finset.range l \ {1, t, t + 1}).card = l - 3 := by
    have htriple : ({1, t, t + 1} : Finset Nat).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair (by omega)]
    have hsubtriple : ({1, t, t + 1} : Finset Nat) ⊆ Finset.range l := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_range] at hq ⊢
      rcases hq with rfl | rfl | rfl <;> omega
    rw [Finset.card_sdiff, Finset.card_range,
      Finset.inter_eq_left.mpr hsubtriple, htriple]
  have h := complement_intercept l (Finset.range l \ {1, t, t + 1})
    Finset.sdiff_subset
  rw [hcomp, hcardP, gap5_compSum hl ht htl] at h
  have h3a : (3 : Int) ^ (l - 3) = 3 * 3 ^ (l - 4) := by
    rw [show l - 3 = (l - 4) + 1 by omega, pow_succ]
    ring
  have h3b : (3 : Int) ^ (l - t - 1) = 3 * 3 ^ (l - t - 2) := by
    rw [show l - t - 1 = (l - t - 2) + 1 by omega, pow_succ]
    ring
  have h2t : (2 : Int) ^ (t + 1) = 2 * 2 ^ t := by
    rw [pow_succ]
    ring
  have hz : (intercept (Finset.range l \ {1, t, t + 1}) : Int)
      + 2 ^ l = 3 ^ (l - 3)
        + (2 * 3 ^ (l - 4) + 2 ^ t * 3 ^ (l - t - 2)
          + 2 ^ (t + 1) * 3 ^ (l - t - 2)) := by
    exact_mod_cast h
  rw [h3a, h2t] at hz
  rw [h3b]
  linarith


/-- Gap5 obstruction, `t < l - 2`: valuation exactly 1. -/
theorem gap5_v3_lt {l t : Nat} {X k : Int} (hl : 8 ≤ l)
    (ht : 4 ≤ t) (htl : t < l - 2) (hX : X = 92 + 243 * k) :
    3 ∣ (2 : Int) ^ l * X
        - (5 * 3 ^ (l - 4) + 2 ^ t * 3 ^ (l - t - 1) - 2 ^ l)
      ∧ ¬ (9 : Int) ∣ (2 : Int) ^ l * X
        - (5 * 3 ^ (l - 4) + 2 ^ t * 3 ^ (l - t - 1) - 2 ^ l) := by
  set B : Int := 2 ^ l * (31 + 81 * k) - 5 * 3 ^ (l - 5)
    - 2 ^ t * 3 ^ (l - t - 2) with hB
  have hfact : (2 : Int) ^ l * X
        - (5 * 3 ^ (l - 4) + 2 ^ t * 3 ^ (l - t - 1) - 2 ^ l)
      = 3 * B := by
    rw [hX, hB]
    have h1 : (3 : Int) ^ (l - 4) = 3 * 3 ^ (l - 5) := by
      rw [show l - 4 = (l - 5) + 1 by omega, pow_succ]; ring
    have h2 : (3 : Int) ^ (l - t - 1) = 3 * 3 ^ (l - t - 2) := by
      rw [show l - t - 1 = (l - t - 2) + 1 by omega, pow_succ]; ring
    rw [h1, h2]
    ring
  have hB3 : ¬ (3 : Int) ∣ B := by
    intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hz : (B : ZMod 3) = 0 := by
      rw [hc]
      push_cast
      simp only [show (3 : ZMod 3) = 0 by decide, zero_mul]
    have h1 : (3 : Int) ^ (l - 5) = 3 * 3 ^ (l - 6) := by
      rw [show l - 5 = (l - 6) + 1 by omega, pow_succ]; ring
    have h2 : (3 : Int) ^ (l - t - 2) = 3 * 3 ^ (l - t - 3) := by
      rw [show l - t - 2 = (l - t - 3) + 1 by omega, pow_succ]; ring
    rw [hB, h1, h2] at hz
    push_cast at hz
    rw [show (31 : ZMod 3) = 1 by decide,
      show (81 : ZMod 3) = 0 by decide,
      show (3 : ZMod 3) = 0 by decide] at hz
    simp only [zero_mul, mul_zero, add_zero, sub_zero, mul_one] at hz
    exact pow_ne_zero l (by decide : (2 : ZMod 3) ≠ 0) hz
  constructor
  · rw [hfact]
    exact dvd_mul_right 3 B
  · intro hdvd
    rw [hfact] at hdvd
    have : (3 : Int) ∣ B := by
      obtain ⟨c, hc⟩ := hdvd
      exact ⟨c, by omega⟩
    exact hB3 this

/-- Gap5 obstruction, `t = l - 2`: valuation exactly 2. -/
theorem gap5_v3_eq {l t : Nat} {X k : Int} (hl : 8 ≤ l)
    (ht : 4 ≤ t) (htl : t = l - 2) (hX : X = 92 + 243 * k) :
    9 ∣ (2 : Int) ^ l * X
        - (5 * 3 ^ (l - 4) + 2 ^ t * 3 ^ (l - t - 1) - 2 ^ l)
      ∧ ¬ (27 : Int) ∣ (2 : Int) ^ l * X
        - (5 * 3 ^ (l - 4) + 2 ^ t * 3 ^ (l - t - 1) - 2 ^ l) := by
  subst htl
  set B : Int := 2 ^ (l - 2) * (41 + 108 * k) - 5 * 3 ^ (l - 6)
    with hB
  have hfact : (2 : Int) ^ l * X
        - (5 * 3 ^ (l - 4) + 2 ^ (l - 2) * 3 ^ (l - (l - 2) - 1)
          - 2 ^ l)
      = 9 * B := by
    rw [hX, hB]
    have h1 : (3 : Int) ^ (l - 4) = 9 * 3 ^ (l - 6) := by
      rw [show l - 4 = (l - 6) + 2 by omega, pow_add]; ring
    have h2 : (2 : Int) ^ l = 4 * 2 ^ (l - 2) := by
      rw [show l = (l - 2) + 2 by omega, pow_add]; norm_num; ring
    have h3 : l - (l - 2) - 1 = 1 := by omega
    rw [h1, h2, h3]
    ring
  have hB3 : ¬ (3 : Int) ∣ B := by
    intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hz : (B : ZMod 3) = 0 := by
      rw [hc]
      push_cast
      simp only [show (3 : ZMod 3) = 0 by decide, zero_mul]
    have h1 : (3 : Int) ^ (l - 6) = 3 * 3 ^ (l - 7) := by
      rw [show l - 6 = (l - 7) + 1 by omega, pow_succ]; ring
    rw [hB, h1] at hz
    push_cast at hz
    rw [show (41 : ZMod 3) = 2 by decide,
      show (108 : ZMod 3) = 0 by decide,
      show (3 : ZMod 3) = 0 by decide] at hz
    simp only [zero_mul, mul_zero, add_zero, sub_zero] at hz
    have := mul_ne_zero (pow_ne_zero (l - 2)
      (by decide : (2 : ZMod 3) ≠ 0)) (by decide : (2 : ZMod 3) ≠ 0)
    exact this hz
  constructor
  · rw [hfact]
    exact dvd_mul_right 9 B
  · intro hdvd
    rw [hfact] at hdvd
    have : (3 : Int) ∣ B := by
      obtain ⟨c, hc⟩ := hdvd
      exact ⟨c, by omega⟩
    exact hB3 this


end Collatz.Community.Ledger.ComplementIntercept
