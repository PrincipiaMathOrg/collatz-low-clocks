import Mathlib

/-! Pair-walk even-run deterministic core (delegate lean-639936d738ca;
source n-cc7d2be746 sec.1). Abstract C (the C_k of the note, k != 2):
Bhat matching, v2-drop in factorization form, first-mismatch form.
Steering, generic sqrt drift and the even-m Lyapunov row are included;
word-count <= 2^v is NOT in this draft yet; Lyapunov rows are abstract-weight form. -/

namespace CollatzConjecture.PairWalkEvenRun

/-- Matching p=0: m = C * B, B even, then m / 2 = C * (B / 2). -/
theorem match_zero {C B : ℤ} (hB : Even B) :
    (C * B) / 2 = C * (B / 2) := by
  obtain ⟨t, ht⟩ := hB
  rw [ht]
  have h1 : (C * (t + t)) / 2 = C * t := by
    rw [show C * (t + t) = 2 * (C * t) by ring]
    omega
  have h2 : (t + t) / 2 = t := by omega
  rw [h1, h2]

/-- Matching p=1: m = C * B, B odd, then (3m + C) / 2 = C * ((3B + 1) / 2),
the shortcut T(B) form. -/
theorem match_one {C B : ℤ} (hB : Odd B) :
    (3 * (C * B) + C) / 2 = C * ((3 * B + 1) / 2) := by
  obtain ⟨t, ht⟩ := hB
  rw [ht]
  have h1 : (3 * (C * (2 * t + 1)) + C) / 2 = C * (3 * t + 2) := by
    rw [show 3 * (C * (2 * t + 1)) + C = 2 * (C * (3 * t + 2)) by ring]
    omega
  have h2 : (3 * (2 * t + 1) + 1) / 2 = 3 * t + 2 := by omega
  rw [h1, h2]

/-- v2-drop, factorization form: m = 2^j * u (u odd, j >= 1),
C = 2^v * w with j < v, A odd. Then (A*m + C)/2 = 2^(j-1) * u'
for some odd u'. -/
theorem val_drop {A C m u w : ℤ} {j v : ℕ}
    (hA : Odd A) (hu : Odd u) (hj : 1 ≤ j) (hjv : j < v)
    (hm : m = 2 ^ j * u) (hC : C = 2 ^ v * w) :
    ∃ u' : ℤ, Odd u' ∧ (A * m + C) / 2 = 2 ^ (j - 1) * u' := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, v = j + (d + 1) := ⟨v - j - 1, by omega⟩
  refine ⟨A * u + 2 ^ (d + 1) * w, ?_, ?_⟩
  · have heven : Even (2 ^ (d + 1) * w) := by
      rw [pow_succ]
      exact ⟨2 ^ d * w, by ring⟩
    exact hA.mul hu |>.add_even heven
  · have hfact : A * m + C = 2 * (2 ^ (j - 1) * (A * u + 2 ^ (d + 1) * w)) := by
      rw [hm, hC, hd]
      have hj' : (2 : ℤ) ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [pow_succ]
        ring
      rw [pow_add, hj']
      ring
    rw [hfact]
    omega

/-- First mismatch p=0: m = C * B, B odd, C = 2^v * w (w odd, v >= 1).
Then m / 2 = 2^(v-1) * u' with u' odd. -/
theorem mismatch_zero {C B w : ℤ} {v : ℕ}
    (hB : Odd B) (hw : Odd w) (hv : 1 ≤ v) (hC : C = 2 ^ v * w) :
    ∃ u' : ℤ, Odd u' ∧ (C * B) / 2 = 2 ^ (v - 1) * u' := by
  refine ⟨w * B, hw.mul hB, ?_⟩
  have hfact : C * B = 2 * (2 ^ (v - 1) * (w * B)) := by
    rw [hC]
    have hv' : (2 : ℤ) ^ v = 2 * 2 ^ (v - 1) := by
      conv_lhs => rw [show v = (v - 1) + 1 by omega]
      rw [pow_succ]
      ring
    rw [hv']
    ring
  rw [hfact]
  omega

/-- First mismatch p=1: m = C * B, B even, C = 2^v * w (w odd, v >= 1).
Then (3m + C) / 2 = 2^(v-1) * u' with u' odd. -/
theorem mismatch_one {C B w : ℤ} {v : ℕ}
    (hB : Even B) (hw : Odd w) (hv : 1 ≤ v) (hC : C = 2 ^ v * w) :
    ∃ u' : ℤ, Odd u' ∧ (3 * (C * B) + C) / 2 = 2 ^ (v - 1) * u' := by
  obtain ⟨t, ht⟩ := hB
  refine ⟨w * (6 * t + 1), hw.mul ⟨3 * t, by ring⟩, ?_⟩
  have hfact : 3 * (C * B) + C = 2 * (2 ^ (v - 1) * (w * (6 * t + 1))) := by
    rw [hC, ht]
    have hv' : (2 : ℤ) ^ v = 2 * 2 ^ (v - 1) := by
      conv_lhs => rw [show v = (v - 1) + 1 by omega]
      rw [pow_succ]
      ring
    rw [hv']
    ring
  rw [hfact]
  omega


/-- The note's C_k, k : ℤ. -/
def Ck (k : ℤ) : ℤ :=
  if k < 2 then 1 - 3 ^ (2 - k).toNat
  else if k = 2 then 0
  else 3 ^ (k - 2).toNat - 1

theorem Ck_two : Ck 2 = 0 := by simp [Ck]

theorem Ck_even (k : ℤ) : Even (Ck k) := by
  unfold Ck
  split_ifs with h1 h2
  · have hodd : Odd ((3 : ℤ) ^ (2 - k).toNat) := Odd.pow (by norm_num)
    obtain ⟨t, ht⟩ := hodd
    exact ⟨-t, by omega⟩
  · exact ⟨0, by ring⟩
  · have hodd : Odd ((3 : ℤ) ^ (k - 2).toNat) := Odd.pow (by norm_num)
    obtain ⟨t, ht⟩ := hodd
    exact ⟨t, by omega⟩

theorem Ck_abs_le (k : ℤ) : |Ck k| ≤ 3 ^ |k - 2|.toNat := by
  unfold Ck
  split_ifs with h1 h2
  · have h3 : (1 : ℤ) ≤ 3 ^ (2 - k).toNat := one_le_pow₀ (by norm_num)
    have hto : |k - 2|.toNat = (2 - k).toNat := by
      rw [show |k - 2| = 2 - k by rw [abs_of_neg (by omega : k - 2 < 0)]; ring]
    rw [hto]
    rw [abs_le]
    constructor <;> nlinarith [h3]
  · simp [h2]
  · have h3 : (1 : ℤ) ≤ 3 ^ (k - 2).toNat := one_le_pow₀ (by norm_num)
    have hto : |k - 2|.toNat = (k - 2).toNat := by
      rw [show |k - 2| = k - 2 by rw [abs_of_nonneg (by omega : (0:ℤ) ≤ k - 2)]]
    rw [hto]
    rw [abs_le]
    constructor <;> nlinarith [h3]

theorem Ck_ne_zero_of_ne_two {k : ℤ} (hk : k ≠ 2) : Ck k ≠ 0 := by
  unfold Ck
  split_ifs with h1 h2
  · have h3 : (1 : ℤ) < 3 ^ (2 - k).toNat := by
      have hpos : 0 < (2 - k).toNat := by omega
      calc (1 : ℤ) = 3 ^ 0 := by norm_num
        _ < 3 ^ (2 - k).toNat :=
            pow_lt_pow_right₀ (by norm_num) hpos
    omega
  · have h3 : (1 : ℤ) < 3 ^ (k - 2).toNat := by
      have hpos : 0 < (k - 2).toNat := by omega
      calc (1 : ℤ) = 3 ^ 0 := by norm_num
        _ < 3 ^ (k - 2).toNat :=
            pow_lt_pow_right₀ (by norm_num) hpos
    omega

/-- Generic Lyapunov drift step, sqrt form: from affine absolute bounds
on the two successors, the weighted sqrt average is bounded by the
explicit coefficient times sqrt|m| plus explicit injection. Instantiating
the case table (A, C', weights 3^{-|k'-2|/2}) gives rho and 1/sqrt 2. -/
theorem sqrt_drift {m m0 m1 A0 A1 C0 C1 w0 w1 : ℝ}
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (hm0 : |m0| ≤ (A0 * |m| + C0) / 2)
    (hm1 : |m1| ≤ (A1 * |m| + C1) / 2) :
    (w0 * Real.sqrt |m0| + w1 * Real.sqrt |m1|) / 2
      ≤ ((w0 * Real.sqrt (A0 / 2) + w1 * Real.sqrt (A1 / 2)) / 2)
          * Real.sqrt |m|
        + (w0 * Real.sqrt (C0 / 2) + w1 * Real.sqrt (C1 / 2)) / 2 := by
  have key : ∀ x A C : ℝ, 0 ≤ A → 0 ≤ C → |x| ≤ (A * |m| + C) / 2 →
      Real.sqrt |x| ≤ Real.sqrt (A / 2) * Real.sqrt |m| + Real.sqrt (C / 2) := by
    intro x A C hA hC hx
    calc Real.sqrt |x| ≤ Real.sqrt ((A * |m| + C) / 2) :=
          Real.sqrt_le_sqrt hx
      _ = Real.sqrt (A / 2 * |m| + C / 2) := by congr 1; ring
      _ ≤ Real.sqrt (A / 2 * |m|) + Real.sqrt (C / 2) := by
          have hx : (0:ℝ) ≤ A / 2 * |m| := by positivity
          have hy : (0:ℝ) ≤ C / 2 := by positivity
          rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _))]
          nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
            mul_nonneg (Real.sqrt_nonneg (A / 2 * |m|))
              (Real.sqrt_nonneg (C / 2))]
      _ = Real.sqrt (A / 2) * Real.sqrt |m| + Real.sqrt (C / 2) := by
          rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ A / 2)]
  have k0 := key m0 A0 C0 hA0 hC0 hm0
  have k1 := key m1 A1 C1 hA1 hC1 hm1
  have h0 := mul_le_mul_of_nonneg_left k0 hw0
  have h1 := mul_le_mul_of_nonneg_left k1 hw1
  linarith [h0, h1]


/-- Pair-walk step relation (k, m), transitions as n-6e1bb3e76e sec.1 /
n-cc7d2be746: m even keeps k; m odd moves k toward/away from 2. -/
inductive Step : ℤ × ℤ → ℤ × ℤ → Prop
  | even_zero {k m : ℤ} (hm : Even m) : Step (k, m) (k, m / 2)
  | even_one {k m : ℤ} (hm : Even m) : Step (k, m) (k, (3 * m + Ck k) / 2)
  | odd_away_low {k m : ℤ} (hk : k ≤ 2) (hm : Odd m) :
      Step (k, m) (k - 1, (3 * m + 1) / 2)
  | odd_toward_low {k m : ℤ} (hk : k < 2) (hm : Odd m) :
      Step (k, m) (k + 1, (m - 3 ^ (1 - k).toNat) / 2)
  | odd_toward_high {k m : ℤ} (hk : 2 < k) (hm : Odd m) :
      Step (k, m) (k - 1, (m + 3 ^ (k - 3).toNat) / 2)
  | odd_away_high {k m : ℤ} (hk : 2 ≤ k) (hm : Odd m) :
      Step (k, m) (k + 1, (3 * m - 1) / 2)

inductive Reach : ℤ × ℤ → ℤ × ℤ → Prop
  | refl (s : ℤ × ℤ) : Reach s s
  | step {s t u : ℤ × ℤ} : Step s t → Reach t u → Reach s u

theorem Reach.trans {s t u : ℤ × ℤ} (h1 : Reach s t) (h2 : Reach t u) :
    Reach s u := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact Reach.step h (ih h2)

/-- Halving at fixed k: nonzero even m reaches an odd u at same k with
|u| ≤ |m| / 2 (real bound stated as 2|u| ≤ |m|). -/
theorem reach_halve {k m : ℤ} (hm : Even m) (hm0 : m ≠ 0) :
    ∃ u : ℤ, Odd u ∧ Reach (k, m) (k, u) ∧ 2 * |u| ≤ |m| := by
  induction' h : m.natAbs using Nat.strong_induction_on with n ih generalizing m
  by_cases hodd : Odd (m / 2)
  · exact ⟨m / 2, hodd, Reach.step (Step.even_zero hm) (Reach.refl _),
      by
        obtain ⟨t, ht⟩ := hm
        have hdiv : m / 2 = t := by omega
        have habsm : |m| = 2 * |t| := by
          rw [ht, show t + t = 2 * t by ring, abs_mul]
          norm_num
        rw [hdiv, habsm]⟩
  · have heven : Even (m / 2) := Int.not_odd_iff_even.mp hodd
    have hne : m / 2 ≠ 0 := by
      intro h0
      obtain ⟨t, ht⟩ := hm
      omega
    have hlt : (m / 2).natAbs < n := by
      rw [← h]
      have habs : |(m / 2 : ℤ)| < |m| := by
        obtain ⟨t, ht⟩ := hm
        have hdiv : m / 2 = t := by omega
        have habsm : |m| = 2 * |t| := by
          rw [ht, show t + t = 2 * t by ring, abs_mul]
          norm_num
        have ht0 : t ≠ 0 := by
          intro h0
          apply hm0
          omega
        rw [hdiv, habsm]
        have hpos : 0 < |t| := abs_pos.mpr ht0
        omega
      have hcast : ((m / 2).natAbs : ℤ) < (m.natAbs : ℤ) := by
        simpa using habs
      exact_mod_cast hcast
    obtain ⟨u, hu, hreach, hbound⟩ := ih _ hlt heven hne rfl
    exact ⟨u, hu,
      Reach.trans (Reach.step (Step.even_zero hm) (Reach.refl _)) hreach,
      by
        obtain ⟨t, ht⟩ := hm
        have hdiv : m / 2 = t := by omega
        have habsm : |m| = 2 * |t| := by
          rw [ht, show t + t = 2 * t by ring, abs_mul]
          norm_num
        rw [hdiv] at hbound
        have hu0 : 0 ≤ |u| := abs_nonneg u
        omega⟩

theorem reach_two_one : Reach (2, 1) (2, 0) := by
  refine Reach.step (Step.odd_away_low (by norm_num) (by norm_num)) ?_
  refine Reach.step (Step.even_zero (by norm_num)) ?_
  refine Reach.step (Step.odd_toward_low (by norm_num) (by norm_num)) ?_
  exact Reach.refl _

theorem reach_two_neg_one : Reach (2, -1) (2, 0) := by
  refine Reach.step (Step.odd_away_high (by norm_num) (by norm_num)) ?_
  refine Reach.step (Step.even_zero (by norm_num)) ?_
  refine Reach.step (Step.odd_toward_high (by norm_num) (by norm_num)) ?_
  exact Reach.refl _


theorem reach_odd_of_nonzero {k x : ℤ} (hx : x ≠ 0) :
    ∃ u : ℤ, Odd u ∧ Reach (k, x) (k, u) ∧ |u| ≤ |x| := by
  by_cases hodd : Odd x
  · exact ⟨x, hodd, Reach.refl _, le_refl _⟩
  · obtain ⟨u, hu, hreach, hbound⟩ :=
      reach_halve (Int.not_odd_iff_even.mp hodd) hx
    exact ⟨u, hu, hreach, by
      have : 0 ≤ |u| := abs_nonneg u
      omega⟩

/-- Steering (delegate (c)): every (2, m), m odd, reaches (2, 0).
Strong induction on |m|; excursions as n-cc7d2be746 sec.3. -/
theorem reach_two_odd : ∀ m : ℤ, Odd m → Reach (2, m) (2, 0) := by
  intro m
  induction' h : m.natAbs using Nat.strong_induction_on with n ih generalizing m
  intro hm
  by_cases h1 : m = 1
  · rw [h1]; exact reach_two_one
  by_cases h2 : m = -1
  · rw [h2]; exact reach_two_neg_one
  have hmabs : 3 ≤ |m| := by
    have hoddabs : Odd |m| := by
      obtain ⟨t, ht⟩ := hm
      rcases abs_choice m with h' | h'
      · rw [h']; exact ⟨t, ht⟩
      · rw [h']; exact ⟨-t - 1, by omega⟩
    obtain ⟨s, hs⟩ := hoddabs
    have hne1 : |m| ≠ 1 := by
      intro h
      rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp h with h' | h' <;> omega
    have hnn : 0 ≤ |m| := abs_nonneg m
    omega
  have hmod : m % 4 = 1 ∨ m % 4 = 3 := by
    obtain ⟨t, ht⟩ := hm
    omega
  rcases hmod with hmod | hmod
  · -- m = 1 mod 4: (2,m) -> (3,(3m-1)/2) -> (2,(3m+1)/4), then halve to odd
    obtain ⟨t, ht⟩ : ∃ t : ℤ, m = 4 * t + 1 := ⟨m / 4, by omega⟩
    have step1 : Reach (2, m) (3, 6 * t + 1) := by
      have h := Reach.step (Step.odd_away_high (k := 2) (m := m)
        (by norm_num) hm) (Reach.refl (3, (3 * m - 1) / 2))
      have he : (3 * m - 1) / 2 = 6 * t + 1 := by omega
      rwa [he] at h
    have step2 : Reach (3, 6 * t + 1) (2, 3 * t + 1) := by
      have h := Reach.step (Step.odd_toward_high (k := (3 : ℤ)) (m := 6 * t + 1)
        (by norm_num) ⟨3 * t, by ring⟩)
        (Reach.refl ((2 : ℤ), (6 * t + 1 + 3 ^ ((3 : ℤ) - 3).toNat) / 2))
      norm_num at h ⊢
      convert h using 2
      omega
    obtain ⟨u, hu, hreach, hub⟩ :=
      reach_odd_of_nonzero (k := 2) (x := 3 * t + 1) (by omega)
    have hult : u.natAbs < n := by
      rw [← h]
      have habs : |u| < |m| := by
        rcases abs_choice (3 * t + 1) with h' | h'
          <;> rcases abs_choice m with h'' | h'' <;> omega
      have hcast : (u.natAbs : ℤ) < (m.natAbs : ℤ) := by
        simpa using habs
      exact_mod_cast hcast
    exact Reach.trans (Reach.trans step1 step2)
      (Reach.trans hreach (ih _ hult u rfl hu))
  · -- m = 3 mod 4: (2,m) -> (3,(3m-1)/2) even, halve to odd u at k=3;
    -- u = -1 finishes, else (3,u) -> (2,(u+1)/2), halve to odd
    obtain ⟨t, ht⟩ : ∃ t : ℤ, m = 4 * t + 3 := ⟨m / 4, by omega⟩
    have step1 : Reach (2, m) (3, 6 * t + 4) := by
      have h := Reach.step (Step.odd_away_high (k := 2) (m := m)
        (by norm_num) hm) (Reach.refl (3, (3 * m - 1) / 2))
      have he : (3 * m - 1) / 2 = 6 * t + 4 := by omega
      rwa [he] at h
    obtain ⟨u, hu, hreach, hub⟩ :=
      reach_halve (k := 3) (m := 6 * t + 4) ⟨3 * t + 2, by ring⟩ (by omega)
    by_cases hu1 : u = -1
    · subst hu1
      refine Reach.trans step1 (Reach.trans hreach ?_)
      have h := Reach.step (Step.odd_toward_high (k := (3 : ℤ)) (m := (-1 : ℤ))
        (by norm_num) (by norm_num))
        (Reach.refl ((2 : ℤ), (-1 + 3 ^ ((3 : ℤ) - 3).toNat) / 2))
      norm_num at h ⊢
      exact h
    · have step2 : Reach (3, u) (2, (u + 1) / 2) := by
        have h := Reach.step (Step.odd_toward_high (k := (3 : ℤ)) (m := u)
          (by norm_num) hu)
          (Reach.refl ((2 : ℤ), (u + 3 ^ ((3 : ℤ) - 3).toNat) / 2))
        norm_num at h ⊢
        exact h
      obtain ⟨u', hu', hreach', hub'⟩ :=
        reach_odd_of_nonzero (k := 2) (x := (u + 1) / 2) (by
          obtain ⟨s, hs⟩ := hu
          omega)
      have hult : u'.natAbs < n := by
        rw [← h]
        have habs : |u'| < |m| := by
          obtain ⟨s, hs⟩ := hu
          have hdiv : (u + 1) / 2 = s + 1 := by omega
          rw [hdiv] at hub'
          have h2 : 2 * |s + 1| ≤ |u| + 1 := by
            have htri := abs_add_le u (1 : ℤ)
            have heq : (u + 1 : ℤ) = 2 * (s + 1) := by omega
            rw [heq, abs_mul] at htri
            norm_num at htri
            omega
          have h3 : |u| ≤ |3 * t + 2| := by
            have heq2 : (6 * t + 4 : ℤ) = 2 * (3 * t + 2) := by ring
            rw [heq2, abs_mul] at hub
            norm_num at hub
            omega
          rcases abs_choice (3 * t + 2) with h' | h'
            <;> rcases abs_choice m with h'' | h'' <;> omega
        have hcast : (u'.natAbs : ℤ) < (m.natAbs : ℤ) := by
          simpa using habs
        exact_mod_cast hcast
      exact Reach.trans step1 (Reach.trans hreach
        (Reach.trans step2 (Reach.trans hreach' (ih _ hult u' rfl hu'))))


/-- Lyapunov one-step, even-m case at fixed k (delegate (b), even row of
the case table): with weight `w >= 0` satisfying `w^2 * |C| <= 1`
(instantiated by `w = 3^{-|k-2|/2}`, `|C_k| <= 3^{|k-2|}`), the average
of `w * sqrt|m'|` over the two even successors is at most
`rho * (w * sqrt|m|) + 1 / (2 * sqrt 2)`, where
`rho = (1 / sqrt 2 + sqrt (3/2)) / 2`. -/
theorem lyapunov_even {C m : ℤ} {w : ℝ} (hw : 0 ≤ w)
    (hm : Even m) (hCeven : Even C) (hC : w ^ 2 * |(C : ℝ)| ≤ 1) :
    (w * Real.sqrt |((m / 2 : ℤ) : ℝ)|
        + w * Real.sqrt |(((3 * m + C) / 2 : ℤ) : ℝ)|) / 2
      ≤ ((1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2)
          * (w * Real.sqrt |(m : ℝ)|)
        + 1 / (2 * Real.sqrt 2) := by
  have hdvd1 : (2 : ℤ) ∣ m := even_iff_two_dvd.mp hm
  have hdvd2 : (2 : ℤ) ∣ 3 * m + C := by
    obtain ⟨t, ht⟩ := hm
    obtain ⟨s, hs⟩ := hCeven
    exact ⟨3 * t + s, by omega⟩
  have hcast1 : ((m / 2 : ℤ) : ℝ) = (m : ℝ) / 2 := by
    rw [Int.cast_div hdvd1 (by norm_num)]
    norm_num
  have hcast2 : (((3 * m + C) / 2 : ℤ) : ℝ) = (3 * (m : ℝ) + (C : ℝ)) / 2 := by
    rw [Int.cast_div hdvd2 (by norm_num)]
    push_cast
    ring
  have hm0 : |((m / 2 : ℤ) : ℝ)| ≤ (1 * |(m : ℝ)| + 0) / 2 := by
    rw [hcast1, abs_div]
    norm_num
  have hm1 : |(((3 * m + C) / 2 : ℤ) : ℝ)|
      ≤ (3 * |(m : ℝ)| + |(C : ℝ)|) / 2 := by
    rw [hcast2, abs_div]
    have htri : |3 * (m : ℝ) + (C : ℝ)| ≤ 3 * |(m : ℝ)| + |(C : ℝ)| := by
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul]
      norm_num
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2]
    linarith [htri]
  have h := sqrt_drift (m := (m : ℝ)) (m0 := ((m / 2 : ℤ) : ℝ))
    (m1 := (((3 * m + C) / 2 : ℤ) : ℝ)) (A0 := 1) (A1 := 3)
    (C0 := 0) (C1 := |(C : ℝ)|) (w0 := w) (w1 := w)
    (by norm_num) (by norm_num) (by norm_num) (abs_nonneg _)
    hw hw hm0 hm1
  have hsqrt12 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hinj : w * Real.sqrt (|(C : ℝ)| / 2) ≤ 1 / Real.sqrt 2 := by
    have heq : w * Real.sqrt (|(C : ℝ)| / 2)
        = Real.sqrt (w ^ 2 * (|(C : ℝ)| / 2)) := by
      rw [Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw]
    rw [heq, ← hsqrt12]
    apply Real.sqrt_le_sqrt
    linarith [hC]
  rw [hsqrt12] at h
  simp only [zero_div, Real.sqrt_zero, mul_zero, add_zero] at h
  have hcoef : ((w * (1 / Real.sqrt 2) + w * Real.sqrt (3 / 2)) / 2)
        * Real.sqrt |(m : ℝ)|
      = ((1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2)
          * (w * Real.sqrt |(m : ℝ)|) := by ring
  rw [hcoef] at h
  have hdiv : (1 : ℝ) / (2 * Real.sqrt 2) = (1 / Real.sqrt 2) / 2 := by ring
  rw [hdiv]
  linarith [h, hinj]

/-- Lyapunov one-step, odd-m case (delegate (b), odd rows of the case
table, abstract weight form): toward successor has weight `sqrt 3 * w`,
`A = 1`, injection constant `C0` with `(sqrt 3 * w)^2 * C0 <= 1`
(instantiated by `w = 3^{-|k-2|/2}`, `C0 <= 3^{|k-2|-1}`); away successor
has weight `w / sqrt 3`, `A = 3`, `C' = 1`. With `w <= 1` the weighted
average is at most `rho * (w * sqrt|m|) + 1 / sqrt 2`. -/
theorem lyapunov_odd {m m0 m1 C0 w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hC0 : 0 ≤ C0) (hC : (Real.sqrt 3 * w) ^ 2 * C0 ≤ 1)
    (hm0 : |m0| ≤ (1 * |m| + C0) / 2)
    (hm1 : |m1| ≤ (3 * |m| + 1) / 2) :
    (Real.sqrt 3 * w * Real.sqrt |m0|
        + (w / Real.sqrt 3) * Real.sqrt |m1|) / 2
      ≤ ((1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2)
          * (w * Real.sqrt |m|)
        + 1 / Real.sqrt 2 := by
  have hsqrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h := sqrt_drift (m := m) (m0 := m0) (m1 := m1) (A0 := 1) (A1 := 3)
    (C0 := C0) (C1 := 1) (w0 := Real.sqrt 3 * w) (w1 := w / Real.sqrt 3)
    (by norm_num) (by norm_num) hC0 (by norm_num)
    (mul_nonneg (le_of_lt hsqrt3) hw)
    (div_nonneg hw (le_of_lt hsqrt3)) hm0 hm1
  have hsqrt12 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have haway : (w / Real.sqrt 3) * Real.sqrt (3 / 2 : ℝ) = w / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3), div_mul_div_comm,
      mul_comm w (Real.sqrt 3)]
    exact mul_div_mul_left w (Real.sqrt 2) (ne_of_gt hsqrt3)
  have hinj0 : Real.sqrt 3 * w * Real.sqrt (C0 / 2) ≤ 1 / Real.sqrt 2 := by
    have heq : Real.sqrt 3 * w * Real.sqrt (C0 / 2)
        = Real.sqrt ((Real.sqrt 3 * w) ^ 2 * (C0 / 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (le_of_lt hsqrt3) hw)]
    rw [heq, ← hsqrt12]
    apply Real.sqrt_le_sqrt
    linarith [hC]
  have hinj1 : (w / Real.sqrt 3) * (1 / Real.sqrt 2) ≤ 1 / Real.sqrt 2 := by
    have h1 : w / Real.sqrt 3 ≤ 1 := by
      rw [div_le_one hsqrt3]
      have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith [hw1, h3]
    have h2 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    calc (w / Real.sqrt 3) * (1 / Real.sqrt 2)
        ≤ 1 * (1 / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = 1 / Real.sqrt 2 := one_mul _
  rw [hsqrt12, haway] at h
  have hcoef : ((Real.sqrt 3 * w * (1 / Real.sqrt 2) + w / Real.sqrt 2) / 2)
        * Real.sqrt |m|
      = ((1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2)
          * (w * Real.sqrt |m|) := by
    have h32 : Real.sqrt (3 / 2 : ℝ) = Real.sqrt 3 / Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
    rw [h32]
    ring
  rw [hcoef] at h
  linarith [h, hinj0, hinj1]

/-- Even-m Lyapunov row instantiated at `C = C_k`: hypothesis
`w^2 * 3^{|k-2|} <= 1` is exactly `w = 3^{-|k-2|/2}` squared. -/
theorem lyapunov_even_Ck {k m : ℤ} {w : ℝ} (hw : 0 ≤ w)
    (hm : Even m) (hC : w ^ 2 * (3 : ℝ) ^ |k - 2|.toNat ≤ 1) :
    (w * Real.sqrt |((m / 2 : ℤ) : ℝ)|
        + w * Real.sqrt |(((3 * m + Ck k) / 2 : ℤ) : ℝ)|) / 2
      ≤ ((1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2)
          * (w * Real.sqrt |(m : ℝ)|)
        + 1 / (2 * Real.sqrt 2) := by
  refine lyapunov_even hw hm (Ck_even k) ?_
  have habs : |(Ck k : ℝ)| ≤ (3 : ℝ) ^ |k - 2|.toNat := by
    have h := Ck_abs_le k
    have hcast : ((|Ck k| : ℤ) : ℝ) ≤ ((3 ^ |k - 2|.toNat : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at hcast
    exact hcast
  calc w ^ 2 * |(Ck k : ℝ)|
      ≤ w ^ 2 * (3 : ℝ) ^ |k - 2|.toNat :=
        mul_le_mul_of_nonneg_left habs (sq_nonneg w)
    _ ≤ 1 := hC

/-- Numeric drift constant: rho = (2^{-1/2} + (3/2)^{1/2}) / 2 < 0.966,
additive constant 1/sqrt 2 < 0.708. -/
theorem rho_lt : (1 / Real.sqrt 2 + Real.sqrt (3 / 2)) / 2 < 0.966 := by
  have h1 : 1 / Real.sqrt 2 < 0.7072 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))]
    have h : (1.4142 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    nlinarith [h]
  have h2 : Real.sqrt (3 / 2) < 1.2248 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1.2248)]
    norm_num
  linarith

theorem inv_sqrt_two_lt : 1 / Real.sqrt 2 < 0.708 := by
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))]
  have h : (1.4142 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  nlinarith [h]

#print axioms match_zero
#print axioms match_one
#print axioms val_drop
#print axioms mismatch_zero
#print axioms mismatch_one
#print axioms Ck_even
#print axioms Ck_abs_le
#print axioms Ck_ne_zero_of_ne_two
#print axioms sqrt_drift
#print axioms reach_halve
#print axioms reach_two_odd
#print axioms lyapunov_even
#print axioms lyapunov_odd
#print axioms lyapunov_even_Ck
#print axioms rho_lt

end CollatzConjecture.PairWalkEvenRun
