import Mathlib

/-!
# Shield slope-compatible pairs: exact count 430

Staged slice of the union Shield contact vanishing part
(`lean-ec6662087557`, notes n-e1604fdbd5 / n-e8dd6162fb).

For a Shield donor `C(z) = 424 + 576 k z`, `129 ≤ k ≤ 217`, and buyer
`B(z) = B0 + 288 s z`, `1 ≤ s ≤ 217`, slope equality of a lower contact
`T^p (C_a + 576 k M z) = T^q (B_a + 288 s M z)` is, after cancelling the
common factor `288 M`, the equation

  `2 * k * 3^op * 2^q = s * 3^oq * 2^p`

where `op`, `oq` are the odd-step counts of the two words.  This file proves
that such an equation holds for some exponents iff the reduced ratio `s/k`
is 2,3-smooth (both `s / gcd k s` and `k / gcd k s` are of the form
`2^i * 3^j`), and that exactly 430 pairs `(k, s)` in the box have this
property, matching the paper enumeration.

Not proved here: the clock reduction, the intercept enumeration
(0 good residues for `v2(M) ≤ 4`), and hence the contact vanishing itself.
-/

namespace ShieldSlopePairs

/-- `n` is of the form `2^i * 3^j`. -/
def Smooth23 (n : ℕ) : Prop := ∃ i j : ℕ, n = 2 ^ i * 3 ^ j

/-- Bounded Boolean test for `Smooth23` on `n ≤ 217`
(`2^8 = 256 > 217`, `3^5 = 243 > 217`). -/
def isSmooth23 (n : ℕ) : Bool :=
  (List.range 9).any fun i => (List.range 6).any fun j => n == 2 ^ i * 3 ^ j

theorem smooth23_of_isSmooth23 {n : ℕ} (h : isSmooth23 n = true) : Smooth23 n := by
  simp only [isSmooth23, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨i, _, j, _, hij⟩ := h
  exact ⟨i, j, hij⟩

theorem isSmooth23_of_smooth23 {n : ℕ} (hn : n ≤ 217) (h : Smooth23 n) :
    isSmooth23 n = true := by
  obtain ⟨i, j, rfl⟩ := h
  have hi : i < 9 := by
    by_contra hi
    push Not at hi
    have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    have h2 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
    nlinarith
  have hj : j < 6 := by
    by_contra hj
    push Not at hj
    have h1 : 3 ^ 6 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    have h2 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
    nlinarith
  simp only [isSmooth23, List.any_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨i, hi, j, hj, rfl⟩

/-- A positive divisor of `2^a * 3^b` is 2,3-smooth. -/
theorem smooth23_of_dvd : ∀ {n a b : ℕ}, 0 < n → n ∣ 2 ^ a * 3 ^ b →
    Smooth23 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn h
    by_cases hn1 : n = 1
    · exact ⟨0, 0, by rw [hn1]; norm_num⟩
    · set p := n.minFac with hp
      have hpp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm⟩ := hpdvd
      have hpdvd' : p ∣ n := ⟨m, hm⟩
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hm; omega
        · exact h0
      have hmlt : m < n := by
        rw [hm]
        have hp2 : 2 ≤ p := hpp.two_le
        nlinarith
      have hp23 : p = 2 ∨ p = 3 := by
        have hdvd : p ∣ 2 ^ a * 3 ^ b := dvd_trans hpdvd' h
        rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h2 | h3
        · left
          exact (Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).mp
            (Nat.Prime.dvd_of_dvd_pow hpp h2)
        · right
          exact (Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).mp
            (Nat.Prime.dvd_of_dvd_pow hpp h3)
      rcases hp23 with hp2 | hp3
      · rw [hp2] at hm
        -- n = 2 * m, and a ≥ 1 since 2 ∣ 2^a * 3^b
        have ha : 1 ≤ a := by
          by_contra ha
          push Not at ha
          interval_cases a
          simp at h
          obtain ⟨c, hc⟩ := h
          have hodd : Odd (3 ^ b) := Odd.pow (by norm_num)
          rw [hc, hm] at hodd
          exact Nat.not_odd_iff_even.mpr ⟨m * c, by ring⟩ hodd
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        have hmdvd : m ∣ 2 ^ a' * 3 ^ b := by
          apply Nat.dvd_of_mul_dvd_mul_left (k := 2) (by norm_num)
          calc 2 * m ∣ 2 ^ (a' + 1) * 3 ^ b := by rw [← hm]; exact h
            _ = 2 * (2 ^ a' * 3 ^ b) := by rw [pow_succ]; ring
        obtain ⟨i, j, hij⟩ := ih m hmlt hmpos hmdvd
        exact ⟨i + 1, j, by rw [hm, hij, pow_succ]; ring⟩
      · rw [hp3] at hm
        have hb : 1 ≤ b := by
          by_contra hb
          push Not at hb
          interval_cases b
          simp at h
          obtain ⟨c, hc⟩ := h
          rw [hm] at hc
          have h3 : 3 ∣ 2 ^ a := ⟨m * c, by rw [hc]; ring⟩
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3)
            (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow (by norm_num) h3)
          norm_num at this
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have hmdvd : m ∣ 2 ^ a * 3 ^ b' := by
          apply Nat.dvd_of_mul_dvd_mul_left (k := 3) (by norm_num)
          calc 3 * m ∣ 2 ^ a * 3 ^ (b' + 1) := by rw [← hm]; exact h
            _ = 3 * (2 ^ a * 3 ^ b') := by rw [pow_succ]; ring
        obtain ⟨i, j, hij⟩ := ih m hmlt hmpos hmdvd
        exact ⟨i, j + 1, by rw [hm, hij, pow_succ]; ring⟩

/-- Slope equality forces the reduced ratio to be 2,3-smooth. -/
theorem smooth23_reduced_of_slope_eq {k s p q op oq : ℕ}
    (hk : 0 < k) (hs : 0 < s)
    (h : 2 * k * 3 ^ op * 2 ^ q = s * 3 ^ oq * 2 ^ p) :
    Smooth23 (s / Nat.gcd k s) ∧ Smooth23 (k / Nat.gcd k s) := by
  set g := Nat.gcd k s with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left s hk
  obtain ⟨ks, hks⟩ : g ∣ k := Nat.gcd_dvd_left k s
  obtain ⟨ss, hss⟩ : g ∣ s := Nat.gcd_dvd_right k s
  have hks_eq : k / g = ks := by rw [hks]; exact Nat.mul_div_cancel_left ks hgpos
  have hss_eq : s / g = ss := by rw [hss]; exact Nat.mul_div_cancel_left ss hgpos
  have hcop : Nat.Coprime ks ss := by
    have := Nat.coprime_div_gcd_div_gcd hgpos
    rwa [hks_eq, hss_eq] at this
  have hkspos : 0 < ks := by
    rcases Nat.eq_zero_or_pos ks with h0 | h0
    · rw [h0, mul_zero] at hks; omega
    · exact h0
  have hsspos : 0 < ss := by
    rcases Nat.eq_zero_or_pos ss with h0 | h0
    · rw [h0, mul_zero] at hss; omega
    · exact h0
  -- Cancel g in the slope equation.
  have h' : 2 * ks * 3 ^ op * 2 ^ q = ss * 3 ^ oq * 2 ^ p := by
    apply Nat.mul_left_cancel (n := g) hgpos
    calc g * (2 * ks * 3 ^ op * 2 ^ q) = 2 * k * 3 ^ op * 2 ^ q := by
          rw [hks]; ring
      _ = s * 3 ^ oq * 2 ^ p := h
      _ = g * (ss * 3 ^ oq * 2 ^ p) := by rw [hss]; ring
  constructor
  · rw [hss_eq]
    -- ss ∣ 2 * ks * 3^op * 2^q and coprime to ks
    have hdvd : ss ∣ 2 * ks * 3 ^ op * 2 ^ q := ⟨3 ^ oq * 2 ^ p, by rw [h']; ring⟩
    have hdvd2 : ss ∣ (2 * 3 ^ op * 2 ^ q) * ks := by
      convert hdvd using 1; ring
    have hdvd3 := hcop.symm.dvd_of_dvd_mul_right hdvd2
    have hdvd4 : ss ∣ 2 ^ (q + 1) * 3 ^ op := by
      convert hdvd3 using 1
      rw [pow_succ]; ring
    exact smooth23_of_dvd hsspos hdvd4
  · rw [hks_eq]
    have hdvd : ks ∣ ss * 3 ^ oq * 2 ^ p := ⟨2 * 3 ^ op * 2 ^ q, by rw [← h']; ring⟩
    have hdvd2 : ks ∣ (3 ^ oq * 2 ^ p) * ss := by
      convert hdvd using 1; ring
    have hdvd3 := hcop.dvd_of_dvd_mul_right hdvd2
    have hdvd4 : ks ∣ 2 ^ p * 3 ^ oq := by
      convert hdvd3 using 1
      ring
    exact smooth23_of_dvd hkspos hdvd4

/-- Conversely, a 2,3-smooth reduced ratio admits slope exponents. -/
theorem slope_eq_of_smooth23_reduced {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (hss : Smooth23 (s / Nat.gcd k s)) (hks : Smooth23 (k / Nat.gcd k s)) :
    ∃ p q op oq : ℕ, 2 * k * 3 ^ op * 2 ^ q = s * 3 ^ oq * 2 ^ p := by
  set g := Nat.gcd k s with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left s hk
  obtain ⟨ks, hks'⟩ : g ∣ k := Nat.gcd_dvd_left k s
  obtain ⟨ss, hss'⟩ : g ∣ s := Nat.gcd_dvd_right k s
  have hks_eq : k / g = ks := by rw [hks']; exact Nat.mul_div_cancel_left ks hgpos
  have hss_eq : s / g = ss := by rw [hss']; exact Nat.mul_div_cancel_left ss hgpos
  rw [hss_eq] at hss
  rw [hks_eq] at hks
  obtain ⟨as, bs, hss2⟩ := hss
  obtain ⟨ak, bk, hks2⟩ := hks
  refine ⟨1 + ak, as, bs, bk, ?_⟩
  rw [hks', hss', hks2, hss2, pow_add]
  norm_num
  ring

/-- The slope-compatible pairs in the Shield box. -/
def slopePairs : List (ℕ × ℕ) :=
  (List.range 89).flatMap fun dk =>
    (List.range 217).filterMap fun ds =>
      let k := 129 + dk
      let s := 1 + ds
      if isSmooth23 (s / Nat.gcd k s) && isSmooth23 (k / Nat.gcd k s)
      then some (k, s) else none

/-- Exactly 430 slope-compatible pairs, as in n-e8dd6162fb §2. -/
theorem slopePairs_length : slopePairs.length = 430 := by decide +kernel

theorem mem_slopePairs {k s : ℕ} (hk1 : 129 ≤ k) (hk2 : k ≤ 217)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 217) :
    (k, s) ∈ slopePairs ↔
      Smooth23 (s / Nat.gcd k s) ∧ Smooth23 (k / Nat.gcd k s) := by
  constructor
  · intro h
    simp only [slopePairs, List.mem_flatMap, List.mem_range, List.mem_filterMap] at h
    obtain ⟨dk, _, ds, _, hpair⟩ := h
    by_cases hc : isSmooth23 ((1 + ds) / Nat.gcd (129 + dk) (1 + ds)) &&
        isSmooth23 ((129 + dk) / Nat.gcd (129 + dk) (1 + ds))
    · rw [if_pos hc] at hpair
      simp only [Option.some.injEq, Prod.mk.injEq] at hpair
      have hk' : k = 129 + dk := hpair.1.symm
      have hs' : s = 1 + ds := hpair.2.symm
      subst hk'; subst hs'
      simp only [Bool.and_eq_true] at hc
      exact ⟨smooth23_of_isSmooth23 hc.1, smooth23_of_isSmooth23 hc.2⟩
    · rw [if_neg hc] at hpair
      exact absurd hpair (by simp)
  · intro h
    have hle1 : s / Nat.gcd k s ≤ 217 :=
      le_trans (Nat.div_le_self s _) hs2
    have hle2 : k / Nat.gcd k s ≤ 217 :=
      le_trans (Nat.div_le_self k _) hk2
    have hc : Bool.and (isSmooth23 (s / Nat.gcd k s)) (isSmooth23 (k / Nat.gcd k s)) = true := by
      rw [isSmooth23_of_smooth23 hle1 h.1, isSmooth23_of_smooth23 hle2 h.2]
      rfl
    simp only [slopePairs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    refine ⟨k - 129, by omega, s - 1, by omega, ?_⟩
    have e1 : 129 + (k - 129) = k := by omega
    have e2 : 1 + (s - 1) = s := by omega
    rw [e1, e2, if_pos hc]

/-- Full characterization in the Shield box. -/
theorem slope_eq_iff_mem {k s : ℕ} (hk1 : 129 ≤ k) (hk2 : k ≤ 217)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 217) :
    (∃ p q op oq : ℕ, 2 * k * 3 ^ op * 2 ^ q = s * 3 ^ oq * 2 ^ p) ↔
      (k, s) ∈ slopePairs := by
  rw [mem_slopePairs hk1 hk2 hs1 hs2]
  constructor
  · rintro ⟨p, q, op, oq, h⟩
    exact smooth23_reduced_of_slope_eq (by omega) (by omega) h
  · rintro ⟨h1, h2⟩
    exact slope_eq_of_smooth23_reduced (by omega) (by omega) h1 h2

end ShieldSlopePairs

#print axioms ShieldSlopePairs.slopePairs_length
#print axioms ShieldSlopePairs.slope_eq_iff_mem
