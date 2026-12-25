import Collatz.Community.Ledger.ExactPrefixCashCore
import Collatz.Community.Ledger.ShortcutBasics

/- Exact prefix cash boundary, iterate slice
   (lean-1e58de8b651e), completing the stated iff of
   n-0f5300f6d4: the affine representation and signed
   intercept bounds for shortcutStep^[i] X,
   X = 3^(h+2) * w - 1, are derived by induction on i
   (o = shortcutOddCount i X), then combined with
   ExactPrefixCashCore.exact_boundary.
   NOT established: the LowerCash150 lower arm or the
   TriplingOneFamilySparseRequests.interval / StepOnS
   identification. Collatz is not proved. -/

namespace ExactPrefixCashIterateCore

open CollatzConjecture

/-- Affine representation with signed intercept bounds
    for every prefix of the shortcut orbit of
    X = 3^(h+2) * w - 1, by induction on the prefix
    length. The upper bound is the cleared form of
    c <= (3/2)^o - 1. -/
theorem repr_bounds {h w : ℕ} (hw : 0 < w) (i : ℕ) :
    ∃ D : ℤ,
      (2 ^ i : ℤ) * shortcutStep^[i] (3 ^ (h + 2) * w - 1)
        = 3 ^ (h + 2 + shortcutOddCount i (3 ^ (h + 2) * w - 1)) * w + D
      ∧ -(2 ^ i : ℤ) ≤ D
      ∧ (2 ^ shortcutOddCount i (3 ^ (h + 2) * w - 1) : ℤ) * D
          ≤ 2 ^ i * (3 ^ shortcutOddCount i (3 ^ (h + 2) * w - 1)
              - 2 ^ shortcutOddCount i (3 ^ (h + 2) * w - 1)) := by
  induction i with
  | zero =>
    refine ⟨-1, ?_, by norm_num, by norm_num⟩
    have hX : ((3 ^ (h + 2) * w - 1 : ℕ) : ℤ)
        = 3 ^ (h + 2) * w - 1 := by
      have hpos : 0 < 3 ^ (h + 2) * w := by positivity
      rw [Nat.cast_sub (by omega : 1 ≤ 3 ^ (h + 2) * w)]
      push_cast
      ring
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    have hoc : shortcutOddCount 0 (3 ^ (h + 2) * w - 1) = 0 := rfl
    rw [hoc]
    simp only [Nat.add_zero]
    rw [hX]
    ring
  | succ i ih =>
    obtain ⟨D, hrep, hDlo, hDhi⟩ := ih
    set X := 3 ^ (h + 2) * w - 1 with hXdef
    set Y := shortcutStep^[i] X with hYdef
    set o := shortcutOddCount i X with hodef
    have hsucc : shortcutStep^[i + 1] X = shortcutStep Y := by
      rw [Function.iterate_succ_apply']
    have hoc : shortcutOddCount (i + 1) X = o + Y % 2 :=
      shortcutOddCount_succ_last i X
    have h2i : (0 : ℤ) < 2 ^ i := by positivity
    have h32o : (2 : ℤ) ^ o ≤ 3 ^ o :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) o
    rcases Nat.mod_two_eq_zero_or_one Y with hpar | hpar
    · -- Even step: D unchanged, odd count unchanged.
      refine ⟨D, ?_, ?_, ?_⟩
      · rw [hsucc, hoc, hpar]
        simp only [Nat.add_zero]
        have h2 : (2 : ℤ) * shortcutStep Y = Y := by
          exact_mod_cast two_mul_shortcutStep_of_mod_two_eq_zero hpar
        calc (2 ^ (i + 1) : ℤ) * shortcutStep Y
            = 2 ^ i * (2 * shortcutStep Y) := by
              rw [pow_succ]; ring
          _ = 2 ^ i * Y := by rw [h2]
          _ = 3 ^ (h + 2 + o) * w + D := hrep
      · have : (2 : ℤ) ^ i ≤ 2 ^ (i + 1) := by
          rw [pow_succ]; nlinarith [h2i]
        linarith
      · rw [hoc, hpar]
        simp only [Nat.add_zero]
        have hfactor : (0 : ℤ) ≤ 3 ^ o - 2 ^ o := by linarith
        have hle : (2 : ℤ) ^ i * (3 ^ o - 2 ^ o)
            ≤ 2 ^ (i + 1) * (3 ^ o - 2 ^ o) := by
          apply mul_le_mul_of_nonneg_right _ hfactor
          rw [pow_succ]; nlinarith [h2i]
        linarith
    · -- Odd step: D ↦ 3D + 2^i, odd count increments.
      refine ⟨3 * D + 2 ^ i, ?_, ?_, ?_⟩
      · rw [hsucc, hoc, hpar]
        have h2 : (2 : ℤ) * shortcutStep Y = 3 * Y + 1 := by
          exact_mod_cast two_mul_shortcutStep_of_mod_two_eq_one hpar
        have h3pow : (3 : ℤ) ^ (h + 2 + (o + 1))
            = 3 * 3 ^ (h + 2 + o) := by
          rw [show h + 2 + (o + 1) = (h + 2 + o) + 1 by ring,
            pow_succ]
          ring
        calc (2 ^ (i + 1) : ℤ) * shortcutStep Y
            = 2 ^ i * (2 * shortcutStep Y) := by
              rw [pow_succ]; ring
          _ = 2 ^ i * (3 * Y + 1) := by rw [h2]
          _ = 3 * (2 ^ i * Y) + 2 ^ i := by ring
          _ = 3 * (3 ^ (h + 2 + o) * w + D) + 2 ^ i := by rw [hrep]
          _ = 3 ^ (h + 2 + (o + 1)) * w + (3 * D + 2 ^ i) := by
              rw [h3pow]; ring
      · rw [pow_succ]
        nlinarith [hDlo, h2i]
      · rw [hoc, hpar]
        rw [pow_succ, pow_succ, pow_succ]
        nlinarith [hDhi, h2i]

set_option maxHeartbeats 0 in
/-- The stated exact prefix cash iff: for every prefix
    i <= n whose odd count o <= q, direct payment at
    clock i is exactly the integer boundary crossing.
    No constraint on parity ordering. -/
theorem exact_prefix_cash {h w k n q i : ℕ}
    (hv : 2 ^ h * w = 17 + 243 * k)
    (hwin : (27 * 196609 * 3 ^ q + 2 * 2 ^ q) * 2 ^ n < w * 2 ^ q)
    (hi : i ≤ n)
    (ho : shortcutOddCount i (3 ^ (h + 2) * w - 1) ≤ q) :
    196609 * shortcutStep^[i] (3 ^ (h + 2) * w - 1) ≤ 10 + 144 * k ↔
      27 * 196609
          * 3 ^ (h + 2 + shortcutOddCount i (3 ^ (h + 2) * w - 1))
        < 16 * 2 ^ (h + i) := by
  have hw : 0 < w := by
    by_contra hw
    have : w = 0 := Nat.eq_zero_of_not_pos hw
    subst this
    simp at hv
    omega
  obtain ⟨D, hrep, hDlo, hDhi⟩ := repr_bounds hw i
  set o := shortcutOddCount i (3 ^ (h + 2) * w - 1) with hodef
  have hDhiq : (2 ^ q : ℤ) * D ≤ 2 ^ i * (3 ^ q - 2 ^ q) := by
    have h2i : (0 : ℤ) < 2 ^ i := by positivity
    have h32q : (2 : ℤ) ^ q ≤ 3 ^ q :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) q
    by_cases hD : D ≤ 0
    · have h1 : (2 ^ q : ℤ) * D ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hD
      have h2 : (0 : ℤ) ≤ 2 ^ i * (3 ^ q - 2 ^ q) := by
        apply mul_nonneg (le_of_lt h2i)
        linarith
      linarith
    · have hDpos : 0 < D := lt_of_not_ge hD
      have hpow : (2 : ℤ) ^ (q - o) * 2 ^ o = 2 ^ q := by
        rw [← pow_add, Nat.sub_add_cancel ho]
      have hstep : (2 ^ q : ℤ) * D
          ≤ 2 ^ (q - o) * (2 ^ i * (3 ^ o - 2 ^ o)) := by
        have hmul := mul_le_mul_of_nonneg_left hDhi
          (by positivity : (0 : ℤ) ≤ 2 ^ (q - o))
        calc (2 ^ q : ℤ) * D
            = 2 ^ (q - o) * (2 ^ o * D) := by
              rw [← hpow]; ring
          _ ≤ 2 ^ (q - o) * (2 ^ i * (3 ^ o - 2 ^ o)) := hmul
      have hbound : (2 : ℤ) ^ (q - o) * 3 ^ o ≤ 3 ^ q := by
        calc (2 : ℤ) ^ (q - o) * 3 ^ o
            ≤ 3 ^ (q - o) * 3 ^ o := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ = 3 ^ q := by
              rw [← pow_add, Nat.sub_add_cancel ho]
      calc (2 ^ q : ℤ) * D
          ≤ 2 ^ (q - o) * (2 ^ i * (3 ^ o - 2 ^ o)) := hstep
        _ = 2 ^ i * (2 ^ (q - o) * 3 ^ o - 2 ^ q) := by
            have := hpow
            nlinarith [this]
        _ ≤ 2 ^ i * (3 ^ q - 2 ^ q) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt h2i)
            linarith
  exact ExactPrefixCashCore.exact_boundary hv hwin hi hrep hDlo hDhiq

end ExactPrefixCashIterateCore
