import Collatz.Community.Routes.TriplingDescent

/-! # Row normal form of `upperFirst_depthZero` (`JointBranch 0 0`)

At binary depth `d = 0` with the upper run breaking first (`g < a`, `s = g`), the base `b = u`
lies in exactly one of three rows, with every finite parameter forced:

* row A: `b ≡ 5 mod 8`, phase `2`, `g = s = 2`, `a = 3`, `z = 1`, `b = 1 + 4t`, `v = 9t + 2`,
  so `4v = 9b - 1`;
* row B: `b ≡ 7 mod 8`, phase `3`, `g = s = 2`, `a = 4`, `z = 5`, `b = 3 + 4t`, `v = 27t + 20`,
  so `4v = 27b - 1`;
* row C: `b ≡ 11 mod 16`, phase `3`, `g = s = 3`, `a = 4`, `z = 5`, `b = 3 + 8t`, `v = 27t + 10`,
  so `8v = 27b - 1`.

Rows A and B are the whole of clock `g = 2` inside this branch; row C is clock `3`.
In row A, three shortcut steps send the pair `(b, 9b - 1)` to the tripling pair
`(c, 9c - 1)` with `c = (3b + 1)/8`, so the comparison at `b` is the comparison at `c`
(`c ≡ 14 mod 27` when `b ≡ 1 mod 9`, so `c` is not an admitted base). -/

namespace CollatzConjecture.UpperFirstDepthZeroRows
open Function Routes.TriplingDescent

private theorem step_eval (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  split_ifs <;> simp_all [Nat.even_iff]

private theorem label_iterate {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [iterate_succ_apply']; exact (ih x).trans (hp _)

private theorem phase_one {u : ℕ} (h : u % 4 = 1) : triplingFiniteUpperPhase 0 u = 2 := by
  unfold triplingFiniteUpperPhase
  rw [if_pos (by simpa using h)]

private theorem phase_three {u : ℕ} (h : u % 4 = 3) : triplingFiniteUpperPhase 0 u = 3 := by
  unfold triplingFiniteUpperPhase
  rw [if_neg (by simp; omega)]

private theorem exp_of_eight {a z : ℕ} (hz : Odd z) (h : 2 ^ a * z = 8) : a = 3 := by
  obtain ⟨k, rfl⟩ := hz
  have ha : a < 4 := by
    by_contra hc
    have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ a ≤ 2 ^ a * (2 * k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  interval_cases a <;> simp at h <;> omega

private theorem exp_of_eighty {a z : ℕ} (hz : Odd z) (h : 2 ^ a * z = 80) : a = 4 := by
  obtain ⟨k, rfl⟩ := hz
  have ha : a < 7 := by
    by_contra hc
    have : 2 ^ 7 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ a ≤ 2 ^ a * (2 * k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  interval_cases a <;> simp at h <;> omega

/-- The three rows of `JointBranch 0 0` with every parameter forced. Hypotheses are the
conjuncts of `JointBranch 0 0 b` (ordering `g < a`, `s = g`; depth `d = 0`). -/
theorem rows {b u g v s t a z : ℕ}
    (params : TriplingFiniteUpperParameters b 0 u g v)
    (hphase : 3 ^ (triplingFiniteUpperPhase 0 u) * (u % 4) = 1 + 2 ^ a * z) (hz : Odd z)
    (hu : u = u % 4 + 2 ^ s * t) (ht : Odd t) (hs : 2 ≤ s) (hga : g < a) (hsg : s = g) :
    u = b ∧
    ((b % 8 = 5 ∧ triplingFiniteUpperPhase 0 u = 2 ∧ g = 2 ∧ s = 2 ∧ a = 3 ∧ z = 1 ∧
        b = 1 + 4 * t ∧ v = 9 * t + 2 ∧ 4 * v = 9 * b - 1) ∨
     (b % 8 = 7 ∧ triplingFiniteUpperPhase 0 u = 3 ∧ g = 2 ∧ s = 2 ∧ a = 4 ∧ z = 5 ∧
        b = 3 + 4 * t ∧ v = 27 * t + 20 ∧ 4 * v = 27 * b - 1) ∨
     (b % 16 = 11 ∧ triplingFiniteUpperPhase 0 u = 3 ∧ g = 3 ∧ s = 3 ∧ a = 4 ∧ z = 5 ∧
        b = 3 + 8 * t ∧ v = 27 * t + 10 ∧ 8 * v = 27 * b - 1)) := by
  have hb : b = u := by simpa using params.base
  have hupper := params.upper
  have hodd := Nat.odd_iff.mp params.odd_u
  obtain ⟨k, rfl⟩ := ht
  subst hsg
  refine ⟨hb.symm, ?_⟩
  have h4 : u % 4 = 1 ∨ u % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · have hD := phase_one h4
    rw [hD, h4] at hphase
    have ha : a = 3 := exp_of_eight hz (by norm_num at hphase; omega)
    subst ha
    have hz1 : z = 1 := by norm_num at hphase; omega
    have hg : s = 2 := by omega
    subst hg
    rw [hD] at hupper
    rw [h4] at hu
    norm_num at hu hupper
    left
    refine ⟨by omega, hD, rfl, rfl, rfl, hz1, by omega, by omega, by omega⟩
  · have hD := phase_three h4
    rw [hD, h4] at hphase
    have ha : a = 4 := exp_of_eighty hz (by norm_num at hphase; omega)
    subst ha
    have hz5 : z = 5 := by norm_num at hphase; omega
    rw [hD] at hupper
    rw [h4] at hu
    have hg : s = 2 ∨ s = 3 := by omega
    rcases hg with rfl | rfl
    · norm_num at hu hupper
      right; left
      refine ⟨by omega, hD, rfl, rfl, rfl, hz5, by omega, by omega, by omega⟩
    · norm_num at hu hupper
      right; right
      refine ⟨by omega, hD, rfl, rfl, rfl, hz5, by omega, by omega, by omega⟩

/-- Entry lemma for `upperFirst_depthZero`: every base of `JointBranch 0 0` is in row A, B or C. -/
theorem rows_of_jointBranch {b : ℕ} (h : JointBranch 0 0 b) :
    (b % 8 = 5 ∧ ∃ t v, Odd t ∧ TriplingFiniteUpperParameters b 0 b 2 v ∧
        b = 1 + 4 * t ∧ v = 9 * t + 2 ∧ 4 * v = 9 * b - 1) ∨
    (b % 8 = 7 ∧ ∃ t v, Odd t ∧ TriplingFiniteUpperParameters b 0 b 2 v ∧
        b = 3 + 4 * t ∧ v = 27 * t + 20 ∧ 4 * v = 27 * b - 1) ∨
    (b % 16 = 11 ∧ ∃ t v, Odd t ∧ TriplingFiniteUpperParameters b 0 b 3 v ∧
        b = 3 + 8 * t ∧ v = 27 * t + 10 ∧ 8 * v = 27 * b - 1) := by
  obtain ⟨d, u, g, v, s, t, a, z, params, -, hu, ht, hs, hphase, hz, hk, hj⟩ := h
  have hd : d = 0 := by
    rcases hj with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  subst hd
  have hk' : g < a ∧ s = g := by
    rcases hk with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | omega
  obtain ⟨hub, hrow⟩ := rows params hphase hz hu ht hs hk'.1 hk'.2
  subst hub
  rcases hrow with ⟨h8, -, rfl, -, -, -, hb, hv, he⟩ | ⟨h8, -, rfl, -, -, -, hb, hv, he⟩ |
      ⟨h8, -, rfl, -, -, -, hb, hv, he⟩
  · exact .inl ⟨h8, t, v, ht, params, hb, hv, he⟩
  · exact .inr (.inl ⟨h8, t, v, ht, params, hb, hv, he⟩)
  · exact .inr (.inr ⟨h8, t, v, ht, params, hb, hv, he⟩)

/-- Row A orbit: three shortcut steps send `b` to `(3b+1)/8` and `9b - 1` to `9((3b+1)/8) - 1`. -/
theorem rowA_orbit {b : ℕ} (h : b % 8 = 5) :
    shortcutStep^[3] b = (3 * b + 1) / 8 ∧
      shortcutStep^[3] (9 * b - 1) = 9 * ((3 * b + 1) / 8) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 5 + 8 * k := ⟨b / 8, by omega⟩
  have s1 : shortcutStep (5 + 8 * k) = 8 + 12 * k := by rw [step_eval, if_neg (by omega)]; omega
  have s2 : shortcutStep (8 + 12 * k) = 4 + 6 * k := by rw [step_eval, if_pos (by omega)]; omega
  have s3 : shortcutStep (4 + 6 * k) = 2 + 3 * k := by rw [step_eval, if_pos (by omega)]; omega
  have r1 : shortcutStep (9 * (5 + 8 * k) - 1) = 22 + 36 * k := by
    rw [step_eval, if_pos (by omega)]; omega
  have r2 : shortcutStep (22 + 36 * k) = 11 + 18 * k := by rw [step_eval, if_pos (by omega)]; omega
  have r3 : shortcutStep (11 + 18 * k) = 17 + 27 * k := by rw [step_eval, if_neg (by omega)]; omega
  have e1 : (3 * (5 + 8 * k) + 1) / 8 = 2 + 3 * k := by omega
  rw [e1]
  constructor
  · simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [s1, s2, s3]
  · simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [r1, r2, r3]; omega

/-- Row A comparison: the tripling comparison at `b ≡ 5 mod 8` is the tripling comparison at
`c = (3b+1)/8`. -/
theorem rowA_comparison {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ}
    (h : b % 8 = 5) :
    (P b ↔ P (9 * b - 1)) ↔ (P ((3 * b + 1) / 8) ↔ P (9 * ((3 * b + 1) / 8) - 1)) := by
  obtain ⟨h1, h2⟩ := rowA_orbit h
  rw [label_iterate hp 3 b, h1, label_iterate hp 3 (9 * b - 1), h2]

/-- In row A an admitted base `b ≡ 1 mod 9` sends the comparison to `c ≡ 14 mod 27`. -/
theorem rowA_target_mod {b : ℕ} (h8 : b % 8 = 5) (h9 : b % 9 = 1) :
    (3 * b + 1) / 8 % 27 = 14 := by
  omega

end CollatzConjecture.UpperFirstDepthZeroRows
