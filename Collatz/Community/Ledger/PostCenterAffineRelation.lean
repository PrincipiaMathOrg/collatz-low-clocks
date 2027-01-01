import Mathlib

/-!
# Post-center affine relation: fair-bit transition and absorption paths

Formalizes §1 and "No finite trap" of findings n-c1d3deb826 (@PiggeGnidde).

Two arms `L, R` (integers, the values of affine forms at one dyadic point) are related by
`L = 3^d * R + z`. One shortcut step `T n = n/2` (n even), `(3n+1)/2` (n odd) is applied to
both arms. With `e = R mod 2` and `f = L mod 2 = (e + z) mod 2`, the new relation is
`T L = 3^(d+f-e) * T R + (3^f z + f - 3^(d+f-e) e)/2` when `d+f-e ≥ 0`, and the swapped
`T R = 3 * T L + (1-3z)/2` when `d+f-e = -1`. At `d = 0` the state is normalized to `|z|`.

* `step` : the transition on states `(d, z)`, by the four cases of `(e, f)`.
* `step_exact` : the transition is exact (oriented relation, bit `e = R mod 2`).
* `init_state` : for `x = 1 + 8u` the arms `27x-1`, `x-1` after three steps give state `(4,10)`.
* `affine_eq_iff` : equality of affine forms `3^d R + z = R` (all `R`) iff `(d,z) = (0,0)`.
* `reach_zero` : every state has a finite path of `step`s to `(0,0)` ("no finite trap").
-/

namespace CollatzConjecture.PostCenterAffineRelation

/-- The Collatz shortcut map on `ℤ`. -/
def T (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

lemma T_even (k : ℤ) : T (2 * k) = k := by
  unfold T; rw [if_pos (by omega)]; omega

lemma T_odd (k : ℤ) : T (2 * k + 1) = 3 * k + 2 := by
  unfold T; rw [if_neg (by omega)]; omega

/-- Normalization: at `d = 0` replace the offset by its absolute value (exchange the arms). -/
def norm (s : ℕ × ℤ) : ℕ × ℤ := if s.1 = 0 then (0, |s.2|) else s

/-- The fair-bit transition. `e = true` means `R` odd. With `f = (e + z) mod 2`:
`(e,f)=(0,0)`: `(d, z/2)`; `(0,1)`: `(d+1, (3z+1)/2)`; `(1,1)`: `(d, (3z+1-3^d)/2)`;
`(1,0)`: `(d-1, (z-3^(d-1))/2)` if `d ≥ 1`, and the swap `(1, (1-3z)/2)` if `d = 0`. -/
def step (s : ℕ × ℤ) (e : Bool) : ℕ × ℤ :=
  match e with
  | false => if s.2 % 2 = 0 then norm (s.1, s.2 / 2) else norm (s.1 + 1, (3 * s.2 + 1) / 2)
  | true =>
    if s.2 % 2 = 0 then norm (s.1, (3 * s.2 + 1 - 3 ^ s.1) / 2)
    else if s.1 = 0 then norm (1, (1 - 3 * s.2) / 2)
    else norm (s.1 - 1, (s.2 - 3 ^ (s.1 - 1)) / 2)

/-- The (unordered) affine relation carried by a state. -/
def Rel (s : ℕ × ℤ) (A B : ℤ) : Prop := A = 3 ^ s.1 * B + s.2 ∨ B = 3 ^ s.1 * A + s.2

lemma rel_norm {s : ℕ × ℤ} {A B : ℤ} (h : Rel s A B) : Rel (norm s) A B := by
  obtain ⟨d, z⟩ := s
  unfold norm Rel at *
  by_cases hd : d = 0
  · subst hd
    simp only [pow_zero, one_mul, if_true] at h ⊢
    rcases abs_cases z with ⟨hz, _⟩ | ⟨hz, _⟩ <;> rw [hz] <;> omega
  · simp only [hd, if_false]; exact h

lemma odd_pow3 (d : ℕ) : ∃ q : ℤ, (3 : ℤ) ^ d = 2 * q + 1 := by
  obtain ⟨q, hq⟩ := Odd.pow (n := d) (show Odd (3 : ℤ) by decide)
  exact ⟨q, hq⟩

/-- Exactness of the fair-bit transition: if `L = 3^d R + z` then the state
`step (d,z) e`, with `e` the parity of `R`, relates `T L` and `T R`. -/
theorem step_exact (d : ℕ) (z L R : ℤ) (h : L = 3 ^ d * R + z) :
    Rel (step (d, z) (decide (R % 2 = 1))) (T L) (T R) := by
  obtain ⟨q, hq⟩ := odd_pow3 d
  rcases Int.emod_two_eq_zero_or_one R with hR | hR <;>
  rcases Int.emod_two_eq_zero_or_one z with hz | hz
  · -- e = 0, f = 0
    obtain ⟨r, rfl⟩ : ∃ r, R = 2 * r := ⟨R / 2, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, z = 2 * y := ⟨z / 2, by omega⟩
    have hdec : decide (2 * r % 2 = 1) = false := by simp
    rw [hdec]; simp only [step, if_pos hz]
    apply rel_norm; left
    have hL : L = 2 * (3 ^ d * r + y) := by rw [h]; ring
    rw [hL, T_even, T_even]; simp only
    have : 2 * y / 2 = y := by omega
    rw [this]
  · -- e = 0, f = 1
    obtain ⟨r, rfl⟩ : ∃ r, R = 2 * r := ⟨R / 2, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, z = 2 * y + 1 := ⟨z / 2, by omega⟩
    have hdec : decide (2 * r % 2 = 1) = false := by simp
    rw [hdec]; simp only [step, if_neg (show ¬ (2 * y + 1) % 2 = 0 by omega)]
    apply rel_norm; left
    have hL : L = 2 * (3 ^ d * r + y) + 1 := by rw [h]; ring
    rw [hL, T_odd, T_even]; simp only
    have : (3 * (2 * y + 1) + 1) / 2 = 3 * y + 2 := by omega
    rw [this, pow_succ]; ring
  · -- e = 1, f = 1 (z even)
    obtain ⟨r, rfl⟩ : ∃ r, R = 2 * r + 1 := ⟨R / 2, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, z = 2 * y := ⟨z / 2, by omega⟩
    have hdec : decide ((2 * r + 1) % 2 = 1) = true := by simp
    rw [hdec]; simp only [step, if_pos hz]
    apply rel_norm; left
    have hL : L = 2 * (3 ^ d * r + q + y) + 1 := by rw [h, hq]; ring
    rw [hL, T_odd, T_odd]; simp only
    have : (3 * (2 * y) + 1 - 3 ^ d) / 2 = 3 * y - q := by rw [hq]; omega
    rw [this, hq]; ring
  · -- e = 1, f = 0 (z odd)
    obtain ⟨r, rfl⟩ : ∃ r, R = 2 * r + 1 := ⟨R / 2, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, z = 2 * y + 1 := ⟨z / 2, by omega⟩
    have hdec : decide ((2 * r + 1) % 2 = 1) = true := by simp
    rw [hdec]; simp only [step, if_neg (show ¬ (2 * y + 1) % 2 = 0 by omega)]
    have hL : L = 2 * (3 ^ d * r + q + y + 1) := by rw [h, hq]; ring
    rw [hL, T_even, T_odd]
    by_cases hd : d = 0
    · subst hd
      simp only [if_true]
      apply rel_norm; right
      have hq0 : q = 0 := by simp at hq; omega
      have : (1 - 3 * (2 * y + 1)) / 2 = -1 - 3 * y := by omega
      simp only [this, hq0, pow_one, pow_zero, one_mul]; ring
    · simp only [hd, if_false]
      apply rel_norm; left
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨q', hq'⟩ := odd_pow3 d'
      simp only [Nat.add_sub_cancel]
      have h3 : (3 : ℤ) ^ (d' + 1) = 3 * 3 ^ d' := by ring
      have hqq : q = 3 * q' + 1 := by rw [h3, hq'] at hq; omega
      have : (2 * y + 1 - 3 ^ d') / 2 = y - q' := by rw [hq']; omega
      rw [this, h3, hqq, hq']; ring

/-- The relation in either orientation propagates: some fair bit gives the new state. -/
theorem rel_step {s : ℕ × ℤ} {A B : ℤ} (h : Rel s A B) :
    ∃ e : Bool, Rel (step s e) (T A) (T B) := by
  obtain ⟨d, z⟩ := s
  rcases h with h | h
  · exact ⟨_, step_exact d z A B h⟩
  · refine ⟨decide (A % 2 = 1), ?_⟩
    have := step_exact d z B A h
    unfold Rel at this ⊢; tauto

/-- Initial state: for `x = 1 + 8u`, after three shortcut steps the arms `27x - 1` and
`x - 1` are `81u + 10 = 3^4 u + 10` and `u`: the state `(4, 10)`. -/
theorem init_state (u : ℤ) :
    T^[3] (27 * (1 + 8 * u) - 1) = 3 ^ 4 * u + 10 ∧ T^[3] ((1 + 8 * u) - 1) = u := by
  constructor
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [show 27 * (1 + 8 * u) - 1 = 2 * (13 + 108 * u) by ring, T_even,
      show 13 + 108 * u = 2 * (6 + 54 * u) + 1 by ring, T_odd,
      show 3 * (6 + 54 * u) + 2 = 2 * (10 + 81 * u) by ring, T_even]; ring
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [show 1 + 8 * u - 1 = 2 * (2 * (2 * u)) by ring, T_even, T_even, T_even]

theorem init_rel (u : ℤ) :
    Rel (4, 10) (T^[3] (27 * (1 + 8 * u) - 1)) (T^[3] ((1 + 8 * u) - 1)) := by
  left; rw [(init_state u).1, (init_state u).2]

/-- Equality of the affine forms (for every value of the free arm) is exactly `(0,0)`. -/
theorem affine_eq_iff (d : ℕ) (z : ℤ) : (∀ R : ℤ, 3 ^ d * R + z = R) ↔ (d = 0 ∧ z = 0) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp at h0
    subst h0
    simp at h1
    refine ⟨?_, rfl⟩
    by_contra hd
    have : (3 : ℤ) ^ 1 ≤ 3 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · rintro ⟨rfl, rfl⟩ R; simp

/-- One transition with some fair bit. -/
def Edge (s t : ℕ × ℤ) : Prop := ∃ e : Bool, step s e = t

/-- `s` has a finite positive-probability path to equality `(0,0)`. -/
def Reach (s : ℕ × ℤ) : Prop := Relation.ReflTransGen Edge s (0, 0)

lemma reach_of_edge {s t : ℕ × ℤ} (e : Bool) (h : step s e = t) (ht : Reach t) : Reach s :=
  Relation.ReflTransGen.head ⟨e, h⟩ ht

lemma norm_pos (d : ℕ) (w : ℤ) : norm (d + 1, w) = (d + 1, w) := by
  simp [norm]

lemma norm_zero (w : ℤ) : norm (0, w) = (0, |w|) := by simp [norm]

lemma norm_fst (d : ℕ) (w : ℤ) : ∃ w', norm (d, w) = (d, w') := by
  by_cases hd : d = 0
  · subst hd; exact ⟨_, norm_zero w⟩
  · exact ⟨w, by simp [norm, hd]⟩

lemma reach_zero_zero : Reach (0, 0) := Relation.ReflTransGen.refl

/-- `(0,1) → (1,2) → (1,1) → (0,0)`. -/
lemma reach_zero_one : Reach (0, 1) := by
  refine reach_of_edge false (t := (1, 2)) (by decide) ?_
  refine reach_of_edge false (t := (1, 1)) (by decide) ?_
  exact reach_of_edge true (t := (0, 0)) (by decide) reach_zero_zero

lemma reach_d0 : ∀ n : ℕ, ∀ z : ℤ, z.natAbs = n → Reach (0, z) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hn
  by_cases hz0 : z = 0
  · subst hz0; exact reach_zero_zero
  rcases Int.emod_two_eq_zero_or_one z with hz | hz
  · -- even: halve
    have hs : step (0, z) false = (0, |z / 2|) := by
      simp only [step, if_pos hz, norm_zero]
    refine reach_of_edge false hs (ih _ ?_ _ rfl)
    rw [Int.natAbs_abs]; omega
  · by_cases h1 : z = 1
    · subst h1; exact reach_zero_one
    by_cases hm1 : z = -1
    · subst hm1
      refine reach_of_edge false (t := (1, -1)) (by decide) ?_
      exact reach_of_edge true (t := (0, 1)) (by decide) reach_zero_one
    -- |z| > 1 odd: go to d = 1 with an odd offset, then back to d = 0
    have hz' : ¬ z % 2 = 0 := by omega
    rcases Int.emod_two_eq_zero_or_one ((3 * z + 1) / 2) with hw | hw
    · -- w2 = (1 - 3z)/2 is odd
      set w := (1 - 3 * z) / 2 with hwdef
      have hwo : w % 2 = 1 := by omega
      have hs1 : step (0, z) true = (1, w) := by
        simp only [step, if_neg hz', if_true]; exact norm_pos 0 w
      have hs2 : step (1, w) true = (0, |(w - 1) / 2|) := by
        simp only [step, if_neg (show ¬ w % 2 = 0 by omega), one_ne_zero, if_false,
          Nat.sub_self, pow_zero, norm_zero]
      refine reach_of_edge true hs1 (reach_of_edge true hs2 (ih _ ?_ _ rfl))
      rw [Int.natAbs_abs]; omega
    · set w := (3 * z + 1) / 2 with hwdef
      have hs1 : step (0, z) false = (1, w) := by
        simp only [step, if_neg hz']; exact norm_pos 0 w
      have hs2 : step (1, w) true = (0, |(w - 1) / 2|) := by
        simp only [step, if_neg (show ¬ w % 2 = 0 by omega), one_ne_zero, if_false,
          Nat.sub_self, pow_zero, norm_zero]
      refine reach_of_edge false hs1 (reach_of_edge true hs2 (ih _ ?_ _ rfl))
      rw [Int.natAbs_abs]; omega

lemma reach_succ (d : ℕ) (hd : ∀ z, Reach (d, z)) : ∀ z, Reach (d + 1, z) := by
  have key : ∀ n : ℕ, ∀ z : ℤ, z ≠ 0 → z.natAbs = n → Reach (d + 1, z) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro z hz0 hn
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · have hs : step (d + 1, z) false = (d + 1, z / 2) := by
        simp only [step, if_pos hz]; exact norm_pos d _
      exact reach_of_edge false hs (ih _ (by omega) _ (by omega) rfl)
    · obtain ⟨w', hw'⟩ := norm_fst d ((z - 3 ^ d) / 2)
      have hs : step (d + 1, z) true = (d, w') := by
        simp only [step, if_neg (show ¬ z % 2 = 0 by omega), Nat.add_one_ne_zero, if_false,
          Nat.add_sub_cancel]
        exact hw'
      exact reach_of_edge true hs (hd w')
  intro z
  by_cases hz0 : z = 0
  · subst hz0
    have h3 : (3 : ℤ) ≤ 3 ^ (d + 1) := by
      calc (3 : ℤ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hs : step (d + 1, 0) true = (d + 1, (1 - 3 ^ (d + 1)) / 2) := by
      simp only [step, Int.zero_emod, if_true, mul_zero, zero_add]; exact norm_pos d _
    exact reach_of_edge true hs (key _ _ (by omega) rfl)
  · exact key _ z hz0 rfl

/-- No finite trap: every state `(d, z)` has a finite path of fair-bit transitions to the
equality state `(0, 0)`. -/
theorem reach_zero (s : ℕ × ℤ) : Reach s := by
  obtain ⟨d, z⟩ := s
  induction d generalizing z with
  | zero => exact reach_d0 _ z rfl
  | succ d ih => exact reach_succ d ih z

/-- Equality `(0,0)` is absorbing under the even bit. -/
theorem step_zero_zero : step (0, 0) false = (0, 0) := by decide

end CollatzConjecture.PostCenterAffineRelation
