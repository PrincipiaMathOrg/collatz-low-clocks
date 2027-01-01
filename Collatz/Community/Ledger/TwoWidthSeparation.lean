import Mathlib

/-!
# Elementary two-width separation for donor powers

Source: n-fdede548a3 (antoKeinanen), elementary spacing paragraph.
No external Diophantine / logarithm input: the only inputs are
`3 ^ min Q₁ Q₂ ∣ 3 ^ Q₂ - 2 ^ k * 3 ^ Q₁` (as an integer multiple)
and elementary exponential-versus-polynomial bounds.

Main statements:
* `pair_eq`: for `H ≥ 2`, two pairs with `4H ≤ Mᵢ ≤ 11H`,
  `|3 ^ Qᵢ - 2 ^ Mᵢ| ≤ 4H²` and `M`'s separated by at most `H`
  are identical.
* `exists_width_no_pair`: for `30 * L ≤ h`, at least one of the two
  windows `M ∈ [5h - 10L, 5h]` (width `J = 4h`) and
  `M ∈ [5h - 30L, 5h - 20L]` (width `J = 4h - 20L`) contains no pair
  with `|3 ^ Q - 2 ^ M| ≤ h²`.
* `exists_width_no_pair_clog`: the same with `L = Nat.clog 2 h`
  (i.e. `⌈log₂ h⌉`) for `h ≥ 270`.
-/

namespace TwoWidthSeparation

/-- Polynomial bound used in the spacing estimate: `4H² ≤ 2 ^ (2H)` for `H ≥ 2`. -/
theorem four_mul_sq_le (H : ℕ) (hH : 2 ≤ H) : 4 * H ^ 2 ≤ 2 ^ (2 * H) := by
  induction H, hH using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hpow : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by ring
      rw [hpow]
      nlinarith [ih, hn]

/-- Spacing bound: `4H² * (2 + 2 ^ H) < 2 ^ (4H)` for `H ≥ 2`.
Equivalently `4H² * (1 + 2 ^ H) < 2 ^ (4H) - 4H²`. Sharp for this
route at `H = 1`, where both sides of the latter are `12`. -/
theorem spacing_bound (H : ℕ) (hH : 2 ≤ H) :
    4 * H ^ 2 * (2 + 2 ^ H) < 2 ^ (4 * H) := by
  have ha : 4 * H ^ 2 ≤ 2 ^ (2 * H) := four_mul_sq_le H hH
  have hb : 2 + 2 ^ H < 2 ^ (H + 1) := by
    have h1 : 2 < 2 ^ H := by
      calc 2 = 2 ^ 1 := by norm_num
        _ < 2 ^ H := Nat.pow_lt_pow_right (by norm_num) hH
    have h2 : 2 ^ (H + 1) = 2 ^ H + 2 ^ H := by ring
    omega
  have hpos : 0 < 2 ^ (2 * H) := pow_pos (by norm_num) _
  calc 4 * H ^ 2 * (2 + 2 ^ H)
      ≤ 2 ^ (2 * H) * (2 + 2 ^ H) := Nat.mul_le_mul_right _ ha
    _ < 2 ^ (2 * H) * 2 ^ (H + 1) := by
        exact (Nat.mul_lt_mul_left hpos).mpr hb
    _ = 2 ^ (3 * H + 1) := by rw [← pow_add]; congr 1; ring
    _ < 2 ^ (4 * H) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- Ordered form of the pair identity: `M₁ ≤ M₂ ≤ M₁ + H`. -/
theorem pair_eq_of_le {H Q₁ M₁ Q₂ M₂ : ℕ} (hH : 2 ≤ H)
    (hM₁ : 4 * H ≤ M₁) (hM₂ : 4 * H ≤ M₂)
    (he₁ : |(3 ^ Q₁ : ℤ) - 2 ^ M₁| ≤ 4 * (H : ℤ) ^ 2)
    (he₂ : |(3 ^ Q₂ : ℤ) - 2 ^ M₂| ≤ 4 * (H : ℤ) ^ 2)
    (hle : M₁ ≤ M₂) (hsep : M₂ ≤ M₁ + H) :
    Q₁ = Q₂ ∧ M₁ = M₂ := by
  set k := M₂ - M₁ with hk
  have hkH : k ≤ H := by omega
  have hM₂eq : M₂ = M₁ + k := by omega
  -- The key integer whose vanishing we force.
  set D : ℤ := (3 ^ Q₂ : ℤ) - 2 ^ k * 3 ^ Q₁ with hD
  have hDexpr : D = ((3 ^ Q₂ : ℤ) - 2 ^ M₂) - 2 ^ k * ((3 ^ Q₁ : ℤ) - 2 ^ M₁) := by
    rw [hD, hM₂eq]
    rw [pow_add]
    ring
  have hDbound : |D| ≤ 4 * (H : ℤ) ^ 2 * (1 + 2 ^ H) := by
    rw [hDexpr]
    calc |((3 ^ Q₂ : ℤ) - 2 ^ M₂) - 2 ^ k * ((3 ^ Q₁ : ℤ) - 2 ^ M₁)|
        ≤ |(3 ^ Q₂ : ℤ) - 2 ^ M₂| + |2 ^ k * ((3 ^ Q₁ : ℤ) - 2 ^ M₁)| :=
          abs_sub _ _
      _ ≤ 4 * (H : ℤ) ^ 2 + 2 ^ k * (4 * (H : ℤ) ^ 2) := by
          gcongr
          · rw [abs_mul]
            have : |(2 : ℤ) ^ k| = 2 ^ k := by
              rw [abs_of_nonneg (by positivity)]
            rw [this]
            exact mul_le_mul_of_nonneg_left he₁ (by positivity)
      _ ≤ 4 * (H : ℤ) ^ 2 * (1 + 2 ^ H) := by
          have hk2 : (2 : ℤ) ^ k ≤ 2 ^ H :=
            pow_le_pow_right₀ (by norm_num) hkH
          nlinarith [sq_nonneg (H : ℤ), hk2,
            show (0 : ℤ) ≤ 4 * (H : ℤ) ^ 2 by positivity]
  -- Lower bound for each `3 ^ Qᵢ`.
  have hQ : ∀ Q M : ℕ, 4 * H ≤ M →
      |(3 ^ Q : ℤ) - 2 ^ M| ≤ 4 * (H : ℤ) ^ 2 →
      (2 : ℤ) ^ (4 * H) - 4 * (H : ℤ) ^ 2 ≤ 3 ^ Q := by
    intro Q M hM he
    have h2M : (2 : ℤ) ^ (4 * H) ≤ 2 ^ M :=
      pow_le_pow_right₀ (by norm_num) hM
    have := neg_abs_le ((3 ^ Q : ℤ) - 2 ^ M)
    linarith
  have hmin : (2 : ℤ) ^ (4 * H) - 4 * (H : ℤ) ^ 2 ≤ 3 ^ (min Q₁ Q₂) := by
    rcases le_total Q₁ Q₂ with h | h
    · rw [min_eq_left h]; exact hQ Q₁ M₁ hM₁ he₁
    · rw [min_eq_right h]; exact hQ Q₂ M₂ hM₂ he₂
  -- If `D ≠ 0`, then `3 ^ min Q₁ Q₂ ≤ |D|`.
  have hD0 : D = 0 := by
    by_contra hne
    obtain ⟨t, ht, ht0⟩ : ∃ t : ℤ, D = 3 ^ (min Q₁ Q₂) * t ∧ t ≠ 0 := by
      rcases le_total Q₁ Q₂ with h | h
      · refine ⟨(3 : ℤ) ^ (Q₂ - Q₁) - 2 ^ k, ?_, ?_⟩
        · rw [min_eq_left h, hD]
          have : (3 : ℤ) ^ Q₂ = 3 ^ Q₁ * 3 ^ (Q₂ - Q₁) := by
            rw [← pow_add, Nat.add_sub_cancel' h]
          rw [this]; ring
        · intro ht
          apply hne
          rw [min_eq_left h] at *
          -- from the factorisation below; proved after `ht` rewriting
          have hfact : D = (3 : ℤ) ^ Q₁ * ((3 : ℤ) ^ (Q₂ - Q₁) - 2 ^ k) := by
            rw [hD]
            have h3 : (3 : ℤ) ^ Q₂ = 3 ^ Q₁ * 3 ^ (Q₂ - Q₁) := by
              rw [← pow_add, Nat.add_sub_cancel' h]
            rw [h3]; ring
          rw [hfact, ht, mul_zero]
      · refine ⟨1 - 2 ^ k * (3 : ℤ) ^ (Q₁ - Q₂), ?_, ?_⟩
        · rw [min_eq_right h, hD]
          have : (3 : ℤ) ^ Q₁ = 3 ^ Q₂ * 3 ^ (Q₁ - Q₂) := by
            rw [← pow_add, Nat.add_sub_cancel' h]
          rw [this]; ring
        · intro ht
          apply hne
          have hfact : D = (3 : ℤ) ^ Q₂ * (1 - 2 ^ k * (3 : ℤ) ^ (Q₁ - Q₂)) := by
            rw [hD]
            have h3 : (3 : ℤ) ^ Q₁ = 3 ^ Q₂ * 3 ^ (Q₁ - Q₂) := by
              rw [← pow_add, Nat.add_sub_cancel' h]
            rw [h3]; ring
          rw [hfact, ht, mul_zero]
    have ht1 : (1 : ℤ) ≤ |t| := Int.one_le_abs ht0
    have h3pos : (0 : ℤ) ≤ 3 ^ (min Q₁ Q₂) := by positivity
    have hle : (3 : ℤ) ^ (min Q₁ Q₂) ≤ |D| := by
      rw [ht, abs_mul, abs_of_nonneg h3pos]
      nlinarith [ht1, h3pos]
    have hspace : (4 : ℤ) * H ^ 2 * (2 + 2 ^ H) < 2 ^ (4 * H) := by
      exact_mod_cast spacing_bound H hH
    nlinarith [hDbound, hmin, hle, hspace]
  -- `D = 0` forces `k = 0` by parity, then `Q₁ = Q₂`.
  have hnat : 3 ^ Q₂ = 2 ^ k * 3 ^ Q₁ := by
    have : (3 ^ Q₂ : ℤ) = 2 ^ k * 3 ^ Q₁ := by
      have := hD0
      rw [hD] at this
      linarith [this]
    exact_mod_cast this
  have hk0 : k = 0 := by
    by_contra hkne
    have hodd : Odd (3 ^ Q₂) := Odd.pow (by norm_num)
    rw [hnat] at hodd
    have heven : Even (2 ^ k * 3 ^ Q₁) := by
      apply Even.mul_right
      exact ⟨2 ^ (k - 1), by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hkne)]
        rw [pow_succ]; ring⟩
    exact Nat.not_even_iff_odd.mpr hodd heven
  have hMeq : M₁ = M₂ := by omega
  have hQeq : Q₁ = Q₂ := by
    rw [hk0] at hnat
    simp at hnat
    exact hnat.symm
  exact ⟨hQeq, hMeq⟩

/-- **Pair identity.** For `H ≥ 2`, two positive pairs `(Qᵢ, Mᵢ)` with
`4H ≤ Mᵢ ≤ 11H`, `|3 ^ Qᵢ - 2 ^ Mᵢ| ≤ 4H²` and `M`'s separated by at
most `H` are identical. (Positivity of `Qᵢ` is not needed; `Mᵢ ≥ 4H`
already forces it in any non-vacuous instance. The upper bound `11H`
is likewise not needed for the identity itself.) -/
theorem pair_eq {H Q₁ M₁ Q₂ M₂ : ℕ} (hH : 2 ≤ H)
    (hM₁ : 4 * H ≤ M₁) (_hM₁' : M₁ ≤ 11 * H)
    (hM₂ : 4 * H ≤ M₂) (_hM₂' : M₂ ≤ 11 * H)
    (he₁ : |(3 ^ Q₁ : ℤ) - 2 ^ M₁| ≤ 4 * (H : ℤ) ^ 2)
    (he₂ : |(3 ^ Q₂ : ℤ) - 2 ^ M₂| ≤ 4 * (H : ℤ) ^ 2)
    (hsep₁ : M₁ ≤ M₂ + H) (hsep₂ : M₂ ≤ M₁ + H) :
    Q₁ = Q₂ ∧ M₁ = M₂ := by
  rcases le_total M₁ M₂ with h | h
  · exact pair_eq_of_le hH hM₁ hM₂ he₁ he₂ h (by omega)
  · obtain ⟨hQ, hM⟩ := pair_eq_of_le hH hM₂ hM₁ he₂ he₁ h (by omega)
    exact ⟨hQ.symm, hM.symm⟩

/-- **Two-width application.** If `30 * L ≤ h` and `L ≥ 1`, at least one
of the windows `M ∈ [5h - 10L, 5h]` (width `J = 4h`, window
`[h + J - 10L, h + J]`) and `M ∈ [5h - 30L, 5h - 20L]`
(width `J = 4h - 20L`) contains no pair with `|3 ^ Q - 2 ^ M| ≤ h²`. -/
theorem exists_width_no_pair {h L : ℕ} (hh : 2 ≤ h) (hL : 1 ≤ L)
    (h30 : 30 * L ≤ h) :
    (¬ ∃ Q M : ℕ, 5 * h - 10 * L ≤ M ∧ M ≤ 5 * h ∧
        |(3 ^ Q : ℤ) - 2 ^ M| ≤ (h : ℤ) ^ 2) ∨
    (¬ ∃ Q M : ℕ, 5 * h - 30 * L ≤ M ∧ M ≤ 5 * h - 20 * L ∧
        |(3 ^ Q : ℤ) - 2 ^ M| ≤ (h : ℤ) ^ 2) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨Q₁, M₁, hM₁lo, hM₁hi, he₁⟩, ⟨Q₂, M₂, hM₂lo, hM₂hi, he₂⟩⟩ := hcon
  have he₁' : |(3 ^ Q₁ : ℤ) - 2 ^ M₁| ≤ 4 * (h : ℤ) ^ 2 := by
    have : (h : ℤ) ^ 2 ≤ 4 * (h : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (h : ℤ)]
    linarith
  have he₂' : |(3 ^ Q₂ : ℤ) - 2 ^ M₂| ≤ 4 * (h : ℤ) ^ 2 := by
    have : (h : ℤ) ^ 2 ≤ 4 * (h : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (h : ℤ)]
    linarith
  obtain ⟨-, hMeq⟩ := pair_eq hh
    (by omega) (by omega) (by omega) (by omega) he₁' he₂' (by omega) (by omega)
  omega

/-- `30 * L ≤ 2 ^ (L - 1)` for `L ≥ 10`. -/
theorem thirty_mul_le_pow_pred (L : ℕ) (hL : 10 ≤ L) :
    30 * L ≤ 2 ^ (L - 1) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hpow : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
        have : n + 1 - 1 = (n - 1) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hpow]
      omega

/-- For `h ≥ 270`, `30 * ⌈log₂ h⌉ ≤ h`. -/
theorem thirty_mul_clog_le {h : ℕ} (hh : 270 ≤ h) :
    30 * Nat.clog 2 h ≤ h := by
  set L := Nat.clog 2 h with hLdef
  rcases le_or_gt L 9 with hL | hL
  · omega
  · have hlt : 2 ^ (L - 1) < h := Nat.pow_pred_clog_lt_self 2 (by omega)
    have := thirty_mul_le_pow_pred L (by omega)
    omega

/-- **Two-width application with `L = ⌈log₂ h⌉`.** For all `h ≥ 270`,
at least one of `J = 4h` and `J = 4h - 20 * ⌈log₂ h⌉` has no near
equality `|3 ^ Q - 2 ^ M| ≤ h²` with `M` in its window
`[h + J - 10L, h + J]`, written here in the equivalent
`[5h - 10L, 5h]` / `[5h - 30L, 5h - 20L]` form. -/
theorem exists_width_no_pair_clog {h : ℕ} (hh : 270 ≤ h) :
    (¬ ∃ Q M : ℕ, 5 * h - 10 * Nat.clog 2 h ≤ M ∧ M ≤ 5 * h ∧
        |(3 ^ Q : ℤ) - 2 ^ M| ≤ (h : ℤ) ^ 2) ∨
    (¬ ∃ Q M : ℕ, 5 * h - 30 * Nat.clog 2 h ≤ M ∧
        M ≤ 5 * h - 20 * Nat.clog 2 h ∧
        |(3 ^ Q : ℤ) - 2 ^ M| ≤ (h : ℤ) ^ 2) := by
  have hLpos : 1 ≤ Nat.clog 2 h := Nat.clog_pos (by norm_num) (by omega)
  exact exists_width_no_pair (by omega) hLpos (thirty_mul_clog_le hh)

end TwoWidthSeparation
