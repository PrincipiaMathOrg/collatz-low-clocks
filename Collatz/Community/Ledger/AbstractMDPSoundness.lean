import Mathlib

/-!
# Abstract-MDP soundness and `N` cases for the `(e, M)` chain

Supporting lemmas for findings note n-5ae3bbd4d8 (chain from
n-cf7bd9b312). The scaled coordinate is `N = M / 3 ^ max e 0`; the
four cases A-D for `N'` are proved from the integer transition
formulas. `M' mod 2^(K-1)` is determined by `M mod 2^K`, `e` and the
case, via the affine form `2 * M' = α * M + β`. Finally, abstract
value iteration is sound: if `V (h+1) (α s)` is at most the average
over `p` of a lower bound for `V h` on all abstract states
consistent with the true next state, then `V h (α s)` is at most the
probability of hitting `(0,0)` within `h` steps.
-/

namespace CollatzConjecture.AbstractMDPSoundness

/-- Next exponent `e'`: `e` if `M` even, `e - 1` if `M` odd and
`p = 1`, `e + 1` if `M` odd and `p = 0`. -/
def stepE (e M : ℤ) (p : ℕ) : ℤ :=
  if M % 2 = 0 then e else if p = 1 then e - 1 else e + 1

/-- Next `M'` from the transition formulas of n-cf7bd9b312.
`p ∈ {0, 1}` is the parity coin. -/
def stepM (e M : ℤ) (p : ℕ) : ℤ :=
  if M % 2 = 0 then
    if 0 ≤ e then ((3 : ℤ) ^ p * M + p * (3 ^ e.toNat - 1)) / 2
    else ((3 : ℤ) ^ p * M - p * (3 ^ (-e).toNat - 1)) / 2
  else if p = 1 then
    if 1 ≤ e then (M + 3 ^ (e - 1).toNat) / 2 else (3 * M + 1) / 2
  else
    if 0 ≤ e then (3 * M - 1) / 2
    else if e = -1 then (M - 1) / 2
    else (M - 3 ^ (-(e + 1)).toNat) / 2

/-- Scaled coordinate `N = M / 3 ^ max e 0` in `ℚ`. -/
def N (e M : ℤ) : ℚ := M / 3 ^ (max e 0).toNat

theorem N_of_nonneg {e M : ℤ} (he : 0 ≤ e) :
    N e M = M / 3 ^ e.toNat := by
  unfold N
  rw [max_eq_left he]

theorem N_of_nonpos {e M : ℤ} (he : e ≤ 0) :
    N e M = M := by
  unfold N
  rw [max_eq_right he]
  simp

/-- Case A: `M` even, `p = 0`: `e' = e`, `N' = N / 2`. -/
theorem caseA {e M : ℤ} (hM : M % 2 = 0) :
    stepE e M 0 = e ∧ N (stepE e M 0) (stepM e M 0) = N e M / 2 := by
  refine ⟨by unfold stepE; rw [if_pos hM], ?_⟩
  unfold stepE stepM
  rw [if_pos hM, if_pos hM]
  by_cases he : 0 ≤ e
  · rw [if_pos he]
    simp only [Nat.cast_ofNat, pow_zero, zero_mul, add_zero, one_mul, Nat.cast_zero]
    rw [N_of_nonneg he, N_of_nonneg he]
    have hdiv : ((M / 2 : ℤ) : ℚ) = M / 2 := by
      rw [Int.cast_div (by omega) (by norm_num)]; norm_num
    rw [hdiv]; ring
  · rw [if_neg he]
    simp only [Nat.cast_ofNat, pow_zero, zero_mul, sub_zero, one_mul, Nat.cast_zero]
    have he' : e ≤ 0 := by omega
    rw [N_of_nonpos he', N_of_nonpos he']
    have hdiv : ((M / 2 : ℤ) : ℚ) = M / 2 := by
      rw [Int.cast_div (by omega) (by norm_num)]; norm_num
    rw [hdiv]

/-- Case B: `M` even, `p = 1`: `e' = e`, `N' = (3N + 1 - 3^(-e)) / 2`
where `3^(-e)` is read in `ℚ` as `(3 : ℚ) ^ (-e)`. -/
theorem caseB {e M : ℤ} (hM : M % 2 = 0) :
    stepE e M 1 = e ∧
      N (stepE e M 1) (stepM e M 1) =
        (3 * N e M + 1 - (3 : ℚ) ^ (-e)) / 2 := by
  refine ⟨by unfold stepE; rw [if_pos hM], ?_⟩
  unfold stepE stepM
  rw [if_pos hM, if_pos hM]
  by_cases he : 0 ≤ e
  · rw [if_pos he]
    simp only [Nat.cast_one, one_mul]
    have h3 : ((3 : ℤ) ^ (1 : ℕ) * M + (3 ^ e.toNat - 1)) =
        3 * M + (3 ^ e.toNat - 1) := by ring
    rw [h3, N_of_nonneg he, N_of_nonneg he]
    have hdiv : (((3 * M + (3 ^ e.toNat - 1)) / 2 : ℤ) : ℚ) =
        (3 * M + (3 ^ e.toNat - 1)) / 2 := by
      rw [Int.cast_div (by
        have hodd : (3 : ℤ) ^ e.toNat % 2 = 1 :=
          Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
        omega) (by norm_num)]
      push_cast; ring
    rw [hdiv]
    have hpow : (3 : ℚ) ^ e.toNat ≠ 0 := by positivity
    have hze : (3 : ℚ) ^ (-e) = 1 / 3 ^ e.toNat := by
      conv_lhs => rw [show (-e : ℤ) = -(e.toNat : ℤ) by omega,
        zpow_neg, zpow_natCast]
      rw [one_div]
    rw [hze]
    field_simp
    ring
  · rw [if_neg he]
    have he' : e ≤ 0 := by omega
    simp only [Nat.cast_one, one_mul]
    have h3 : ((3 : ℤ) ^ (1 : ℕ) * M - (3 ^ (-e).toNat - 1)) =
        3 * M - (3 ^ (-e).toNat - 1) := by ring
    rw [h3, N_of_nonpos he', N_of_nonpos he']
    have hdiv : (((3 * M - (3 ^ (-e).toNat - 1)) / 2 : ℤ) : ℚ) =
        (3 * M - (3 ^ (-e).toNat - 1)) / 2 := by
      rw [Int.cast_div (by
        have hodd : (3 : ℤ) ^ (-e).toNat % 2 = 1 :=
          Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
        omega) (by norm_num)]
      push_cast; ring
    rw [hdiv]
    have hze : (3 : ℚ) ^ (-e) = 3 ^ (-e).toNat := by
      conv_lhs => rw [show (-e : ℤ) = ((-e).toNat : ℤ) by omega,
        zpow_natCast]
    rw [hze]
    push_cast
    ring

/-- Case C: `M` odd, `p = 1`: `e' = e - 1`, `N' = (3N + 1) / 2`. -/
theorem caseC {e M : ℤ} (hM : M % 2 ≠ 0) :
    stepE e M 1 = e - 1 ∧
      N (stepE e M 1) (stepM e M 1) = (3 * N e M + 1) / 2 := by
  refine ⟨by unfold stepE; rw [if_neg hM, if_pos rfl], ?_⟩
  unfold stepE stepM
  rw [if_neg hM, if_pos rfl, if_neg hM, if_pos rfl]
  by_cases he : 1 ≤ e
  · rw [if_pos he, N_of_nonneg (by omega : 0 ≤ e - 1),
      N_of_nonneg (by omega : 0 ≤ e)]
    have hdiv : (((M + 3 ^ (e - 1).toNat) / 2 : ℤ) : ℚ) =
        (M + 3 ^ (e - 1).toNat) / 2 := by
      rw [Int.cast_div (by
        have hodd : (3 : ℤ) ^ (e - 1).toNat % 2 = 1 :=
          Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
        omega) (by norm_num)]
      push_cast; ring
    rw [hdiv]
    have hpow : (3 : ℚ) ^ (e - 1).toNat ≠ 0 := by positivity
    have hsplit : (3 : ℚ) ^ e.toNat = 3 * 3 ^ (e - 1).toNat := by
      have h1 : e.toNat = (e - 1).toNat + 1 := by omega
      rw [h1, pow_add]
      ring
    rw [hsplit]
    field_simp
  · rw [if_neg he, N_of_nonpos (by omega : e - 1 ≤ 0),
      N_of_nonpos (by omega : e ≤ 0)]
    have hdiv : (((3 * M + 1) / 2 : ℤ) : ℚ) = (3 * M + 1) / 2 := by
      rw [Int.cast_div (by omega) (by norm_num)]
      push_cast; ring
    rw [hdiv]

/-- Case D: `M` odd, `p = 0`: `e' = e + 1`,
`N' = (N - 3^(-(e+1))) / 2`. -/
theorem caseD {e M : ℤ} (hM : M % 2 ≠ 0) :
    stepE e M 0 = e + 1 ∧
      N (stepE e M 0) (stepM e M 0) =
        (N e M - (3 : ℚ) ^ (-(e + 1))) / 2 := by
  refine ⟨by unfold stepE; rw [if_neg hM, if_neg (by norm_num)], ?_⟩
  unfold stepE stepM
  rw [if_neg hM, if_neg (by norm_num : ¬ (0 : ℕ) = 1),
    if_neg hM, if_neg (by norm_num : ¬ (0 : ℕ) = 1)]
  by_cases he : 0 ≤ e
  · rw [if_pos he, N_of_nonneg (by omega : 0 ≤ e + 1),
      N_of_nonneg he]
    have hdiv : (((3 * M - 1) / 2 : ℤ) : ℚ) = (3 * M - 1) / 2 := by
      rw [Int.cast_div (by omega) (by norm_num)]
      push_cast; ring
    rw [hdiv]
    have hze : (3 : ℚ) ^ (-(e + 1)) = 1 / 3 ^ (e + 1).toNat := by
      rw [show (-(e + 1) : ℤ) = -((e + 1).toNat : ℤ) by omega,
        zpow_neg, zpow_natCast, one_div]
    rw [hze]
    have hsplit : (3 : ℚ) ^ (e + 1).toNat = 3 * 3 ^ e.toNat := by
      have h1 : (e + 1).toNat = e.toNat + 1 := by omega
      rw [h1, pow_add]
      ring
    rw [hsplit]
    have hpow : (3 : ℚ) ^ e.toNat ≠ 0 := by positivity
    field_simp
  · rw [if_neg he]
    by_cases he1 : e = -1
    · subst he1
      rw [if_pos rfl]
      norm_num [N]
      have hdiv : (((M - 1) / 2 : ℤ) : ℚ) = (M - 1) / 2 := by
        rw [Int.cast_div (by omega) (by norm_num)]
        push_cast; ring
      rw [hdiv]
    · rw [if_neg he1, N_of_nonpos (by omega : e + 1 ≤ 0),
        N_of_nonpos (by omega : e ≤ 0)]
      have hdiv : (((M - 3 ^ (-(e + 1)).toNat) / 2 : ℤ) : ℚ) =
          (M - 3 ^ (-(e + 1)).toNat) / 2 := by
        rw [Int.cast_div (by
          have hodd : (3 : ℤ) ^ (-(e + 1)).toNat % 2 = 1 :=
            Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
          omega) (by norm_num)]
        push_cast; ring
      rw [hdiv]
      have hze : (3 : ℚ) ^ (-(e + 1)) = 3 ^ (-(e + 1)).toNat := by
        conv_lhs => rw [show (-(e + 1) : ℤ) = ((-(e + 1)).toNat : ℤ) by omega,
          zpow_natCast]
      rw [hze]

/-- Affine form: `2 * M' = α * M + β` with `α ∈ {1, 3}` and `β`
depending only on `e` and the case. -/
theorem affine_form (e M : ℤ) (p : ℕ) (hp : p = 0 ∨ p = 1) :
    ∃ α β : ℤ, (α = 1 ∨ α = 3) ∧ 2 * stepM e M p = α * M + β := by
  unfold stepM
  by_cases hM : M % 2 = 0
  · rw [if_pos hM]
    by_cases he : 0 ≤ e
    · rw [if_pos he]
      refine ⟨3 ^ p, p * (3 ^ e.toNat - 1), ?_, ?_⟩
      · rcases hp with rfl | rfl <;> simp
      · have hodd : (3 : ℤ) ^ e.toNat % 2 = 1 :=
          Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
        have hdiv : 2 * (((3 : ℤ) ^ p * M + p * (3 ^ e.toNat - 1)) / 2) =
            (3 : ℤ) ^ p * M + p * (3 ^ e.toNat - 1) := by
          apply Int.mul_ediv_cancel'
          rcases hp with rfl | rfl <;> omega
        exact hdiv
    · rw [if_neg he]
      refine ⟨3 ^ p, -p * (3 ^ (-e).toNat - 1), ?_, ?_⟩
      · rcases hp with rfl | rfl <;> simp
      · have hodd : (3 : ℤ) ^ (-e).toNat % 2 = 1 :=
          Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
        have hdiv : 2 * (((3 : ℤ) ^ p * M - p * (3 ^ (-e).toNat - 1)) / 2) =
            (3 : ℤ) ^ p * M - p * (3 ^ (-e).toNat - 1) := by
          apply Int.mul_ediv_cancel'
          rcases hp with rfl | rfl <;> omega
        rw [hdiv]; ring
  · rw [if_neg hM]
    by_cases hp1 : p = 1
    · subst hp1
      rw [if_pos rfl]
      by_cases he : 1 ≤ e
      · rw [if_pos he]
        refine ⟨1, 3 ^ (e - 1).toNat, Or.inl rfl, ?_⟩
        have hodd : (3 : ℤ) ^ (e - 1).toNat % 2 = 1 :=
          Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
        have hdiv : 2 * ((M + 3 ^ (e - 1).toNat) / 2) =
            M + 3 ^ (e - 1).toNat :=
          Int.mul_ediv_cancel' (by omega)
        rw [hdiv]; ring
      · rw [if_neg he]
        refine ⟨3, 1, Or.inr rfl, ?_⟩
        have hdiv : 2 * ((3 * M + 1) / 2) = 3 * M + 1 :=
          Int.mul_ediv_cancel' (by omega)
        rw [hdiv]
    · have hp0 : p = 0 := by omega
      subst hp0
      rw [if_neg (by norm_num : ¬ (0 : ℕ) = 1)]
      by_cases he : 0 ≤ e
      · rw [if_pos he]
        refine ⟨3, -1, Or.inr rfl, ?_⟩
        have hdiv : 2 * ((3 * M - 1) / 2) = 3 * M - 1 :=
          Int.mul_ediv_cancel' (by omega)
        rw [hdiv]; ring
      · rw [if_neg he]
        by_cases he1 : e = -1
        · subst he1
          rw [if_pos rfl]
          refine ⟨1, -1, Or.inl rfl, ?_⟩
          have hdiv : 2 * ((M - 1) / 2) = M - 1 :=
            Int.mul_ediv_cancel' (by omega)
          rw [hdiv]; ring
        · rw [if_neg he1]
          refine ⟨1, -3 ^ (-(e + 1)).toNat, Or.inl rfl, ?_⟩
          have hodd : (3 : ℤ) ^ (-(e + 1)).toNat % 2 = 1 :=
            Int.odd_iff.mp (Odd.pow ⟨1, by norm_num⟩)
          have hdiv : 2 * ((M - 3 ^ (-(e + 1)).toNat) / 2) =
              M - 3 ^ (-(e + 1)).toNat :=
            Int.mul_ediv_cancel' (by omega)
          rw [hdiv]; ring

/-- `M' mod 2^(K-1)` is determined by `M mod 2^K`, `e`, and the
case: congruent inputs (same `e`, same `p`, same parity case via the
affine coefficients) give congruent outputs mod `2^(K-1)`. -/
theorem residue_determined {e M M' : ℤ} {p K : ℕ} (hp : p = 0 ∨ p = 1)
    (hK : 1 ≤ K) (hcong : M ≡ M' [ZMOD 2 ^ K])
    (hcase : ∃ α β : ℤ, 2 * stepM e M p = α * M + β ∧
      2 * stepM e M' p = α * M' + β) :
    stepM e M p ≡ stepM e M' p [ZMOD 2 ^ (K - 1)] := by
  obtain ⟨α, β, h1, h2⟩ := hcase
  have hdvd : (2 : ℤ) ^ K ∣ M' - M := Int.modEq_iff_dvd.mp hcong
  obtain ⟨c, hc⟩ := hdvd
  have hdiff : 2 * (stepM e M' p - stepM e M p) = α * (M' - M) := by
    linarith [h1, h2]
  have hpow : (2 : ℤ) ^ K = 2 * 2 ^ (K - 1) := by
    have h1 : K = (K - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [pow_add]
    ring
  rw [Int.modEq_iff_dvd]
  refine ⟨α * c, ?_⟩
  have : 2 * (stepM e M' p - stepM e M p) =
      2 * (2 ^ (K - 1) * (α * c)) := by
    rw [hdiff, hc, hpow]
    ring
  have h2ne : (2 : ℤ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h2ne this

/-- Hitting probability within `h` steps for a deterministic
transition `next p s`, `p ∈ {0, 1}` fair, tgt absorbing. -/
noncomputable def hitProb {S : Type*} [DecidableEq S] (next : ℕ → S → S) (tgt : S) :
    ℕ → S → ℝ
  | 0, s => if s = tgt then 1 else 0
  | h + 1, s =>
      if s = tgt then 1
      else (hitProb next tgt h (next 0 s) +
        hitProb next tgt h (next 1 s)) / 2

/-- Finite-horizon soundness for a subsolution `W`. -/
theorem subsolution_sound {S : Type*} [DecidableEq S] (next : ℕ → S → S) (tgt : S)
    (W : ℕ → S → ℝ)
    (hbase : ∀ s, W 0 s ≤ if s = tgt then 1 else 0)
    (htgt : ∀ h, W h tgt ≤ 1)
    (hstep : ∀ h s, s ≠ tgt →
      W (h + 1) s ≤ (W h (next 0 s) + W h (next 1 s)) / 2) :
    ∀ h s, W h s ≤ hitProb next tgt h s := by
  intro h
  induction h with
  | zero => intro s; exact hbase s
  | succ h ih =>
    intro s
    by_cases hs : s = tgt
    · subst hs
      show W (h + 1) s ≤
        (if s = s then (1 : ℝ) else
          (hitProb next s h (next 0 s) +
            hitProb next s h (next 1 s)) / 2)
      rw [if_pos rfl]
      exact htgt (h + 1)
    · show W (h + 1) s ≤
        (if s = tgt then (1 : ℝ) else
          (hitProb next tgt h (next 0 s) +
            hitProb next tgt h (next 1 s)) / 2)
      rw [if_neg hs]
      exact le_trans (hstep h s hs)
        (by linarith [ih (next 0 s), ih (next 1 s)])

/-- Abstract-MDP soundness: `V h (α s) ≤ P(hit tgt within h)`
when each abstract update averages lower bounds over all abstract
states consistent with the true next state. -/
theorem abstract_sound {S A : Type*} [DecidableEq S] (next : ℕ → S → S) (tgt : S)
    (α : S → A) (V : ℕ → A → ℝ)
    (consistent : ℕ → S → Set A)
    (hcons : ∀ p s, α (next p s) ∈ consistent p s)
    (hbase : ∀ s, V 0 (α s) ≤ if s = tgt then 1 else 0)
    (htgt : ∀ h, V h (α tgt) ≤ 1)
    (hstep : ∀ h s, s ≠ tgt →
      ∃ m0 m1 : ℝ,
        (∀ a ∈ consistent 0 s, m0 ≤ V h a) ∧
        (∀ a ∈ consistent 1 s, m1 ≤ V h a) ∧
        V (h + 1) (α s) ≤ (m0 + m1) / 2) :
    ∀ h s, V h (α s) ≤ hitProb next tgt h s := by
  apply subsolution_sound next tgt (fun h s => V h (α s)) hbase
    htgt
  intro h s hs
  obtain ⟨m0, m1, hm0, hm1, hle⟩ := hstep h s hs
  have h0 : m0 ≤ V h (α (next 0 s)) := hm0 _ (hcons 0 s)
  have h1 : m1 ≤ V h (α (next 1 s)) := hm1 _ (hcons 1 s)
  linarith

end CollatzConjecture.AbstractMDPSoundness
