import Collatz.Community.Ledger.M331EndpointLock

/-! Normalized-form criterion for fixed-clock contact of affine families
(`lean-42366501cd3a`, source `n-1b05f60d09`).

Write `b = 2^e q`, `b' = 2^e' q'` with `q, q'` odd. Fixed shortcut clocks `i, j` with
`T^i (a + b z) = T^j (a' + b' z)` for every `z` exist iff the normalized odd-slope forms
`T^e a + (s_e(a) q) z` and `T^e' a' + (s_e'(a') q') z` are identical. The key step
`odd_forms`: two odd-slope forms meeting at fixed clocks have equal clocks, intercepts and
slopes. -/

namespace CollatzConjecture.NormalizedFormCriterion
open Function CollatzConjecture.M331EndpointLock

local notation "T" => shortcutStep

lemma step_double (x : ℕ) : T (2 * x) = x := by
  show (if Even (2 * x) then 2 * x / 2 else (3 * (2 * x) + 1) / 2) = x
  rw [if_pos (even_two_mul x)]; omega

lemma div_iter (k y : ℕ) : T^[k] (2 ^ k * y) = y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ, mul_comm (2 ^ k) 2, mul_assoc, step_double, ih]

lemma zero_odd (k x : ℕ) (h : shortcutOddCount k x = 0) : x = 2 ^ k * T^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    change shortcutOddCount k (T x) + (if Even x then 0 else 1) = 0 at h
    by_cases hx : Even x
    · rw [if_pos hx] at h
      have e1 := ih (T x) (by omega)
      have e2 : T x = x / 2 := by
        show (if Even x then x / 2 else (3 * x + 1) / 2) = x / 2
        rw [if_pos hx]
      rw [iterate_succ_apply, pow_succ, mul_comm (2 ^ k) 2, mul_assoc, ← e1, e2]
      obtain ⟨r, hr⟩ := hx; omega
    · rw [if_neg hx] at h; omega

lemma two_odd {a b u v : ℕ} (hu : Odd u) (hv : Odd v) (h : 2 ^ a * u = 2 ^ b * v) :
    a = b ∧ u = v := by
  have key : ∀ {a b u v : ℕ}, Odd u → 2 ^ a * u = 2 ^ b * v → a ≤ b → a = b ∧ u = v := by
    intro a b u v hu h hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    cases d with
    | zero => simpa using h'
    | succ d =>
      exfalso
      rw [pow_succ, mul_comm (2 ^ d) 2, mul_assoc] at h'
      obtain ⟨r, hr⟩ := hu
      generalize 2 ^ d * v = w at h'
      omega
  rcases le_total a b with hab | hab
  · exact key hu h hab
  · obtain ⟨h1, h2⟩ := key hv h.symm hab; exact ⟨h1.symm, h2.symm⟩

lemma exists_div (A B n : ℕ) (hB : Odd B) : ∃ z q, A + B * z = 2 ^ n * q := by
  induction n with
  | zero => exact ⟨0, A, by simp⟩
  | succ n ih =>
    obtain ⟨z, q, hq⟩ := ih
    rcases Nat.even_or_odd q with ⟨r, hr⟩ | hq'
    · exact ⟨z, r, by rw [hq, hr, pow_succ]; ring⟩
    · obtain ⟨r, hr⟩ := hq'.add_odd hB
      refine ⟨z + 2 ^ n, r, ?_⟩
      calc A + B * (z + 2 ^ n) = (A + B * z) + 2 ^ n * B := by ring
        _ = 2 ^ n * (q + B) := by rw [hq]; ring
        _ = 2 ^ (n + 1) * r := by rw [hr, pow_succ]; ring

lemma one_side {A B A' B' k m : ℕ} (hB : Odd B) (hB' : Odd B')
    (h : ∀ z, T^[k] (A + B * z) = T^[m] (A' + B' * z)) :
    k = m ∧ ∃ z0, B = 3 ^ shortcutOddCount m (A' + B' * z0) * B' ∧
      A + B * z0 = 2 ^ k * T^[k] (A + B * z0) := by
  obtain ⟨z0, q, hq⟩ := exists_div A B (k + m) hB
  have lhs : ∀ t, T^[k] (A + B * (z0 + 2 ^ (k + m) * t)) = 2 ^ m * (q + B * t) := by
    intro t
    rw [show A + B * (z0 + 2 ^ (k + m) * t) = 2 ^ k * (2 ^ m * (q + B * t)) by
      rw [show A + B * (z0 + 2 ^ (k + m) * t) = (A + B * z0) + 2 ^ (k + m) * (B * t) by ring,
        hq, pow_add]; ring, div_iter]
  have rhs : ∀ t, T^[m] (A' + B' * (z0 + 2 ^ (k + m) * t)) =
      T^[m] (A' + B' * z0) + shortcutSlope m (A' + B' * z0) * (2 ^ k * B') * t := by
    intro t
    rw [show A' + B' * (z0 + 2 ^ (k + m) * t) = (A' + B' * z0) + 2 ^ m * (2 ^ k * B') * t by
      rw [add_comm k m, pow_add]; ring, affine_iter]
  have e0 := h (z0 + 2 ^ (k + m) * 0)
  have e1 := h (z0 + 2 ^ (k + m) * 1)
  rw [lhs, rhs] at e0 e1
  simp only [mul_zero, add_zero, mul_one] at e0 e1
  have e2 : 2 ^ m * B = 2 ^ k * (3 ^ shortcutOddCount m (A' + B' * z0) * B') := by
    rw [← shortcutSlope_eq_three_pow]; rw [mul_add] at e1; rw [← e0] at e1
    have := Nat.add_left_cancel e1; rw [this]; ring
  obtain ⟨hkm, hBB⟩ := two_odd hB ((Odd.pow (by decide)).mul hB') e2
  refine ⟨hkm.symm, z0, hBB, ?_⟩
  have t0 := lhs 0
  simp only [mul_zero, add_zero] at t0
  rw [t0, hq, pow_add, mul_assoc]

/-- Two odd-slope forms meeting at fixed clocks are identical, with equal clocks. -/
theorem odd_forms {A B A' B' k m : ℕ} (hB : Odd B) (hB' : Odd B')
    (h : ∀ z, T^[k] (A + B * z) = T^[m] (A' + B' * z)) : k = m ∧ A = A' ∧ B = B' := by
  obtain ⟨hkm, z0, hBB, hA⟩ := one_side hB hB' h
  obtain ⟨-, z1, hBB', -⟩ := one_side hB' hB (fun z => (h z).symm)
  subst hkm
  have hpos : 0 < B := hB.pos
  have ho : shortcutOddCount k (A' + B' * z0) = 0 := by
    by_contra hne
    generalize shortcutOddCount k (A' + B' * z0) = o at hBB hne
    generalize shortcutOddCount k (A + B * z1) = o' at hBB'
    have h3 : 3 ≤ 3 ^ o := Nat.le_self_pow hne 3
    have h1 : 1 ≤ 3 ^ o' := Nat.one_le_pow _ _ (by norm_num)
    rw [hBB', ← mul_assoc] at hBB
    have h4 : 3 * B ≤ 3 ^ o * 3 ^ o' * B := Nat.mul_le_mul_right _ (by nlinarith)
    linarith
  rw [ho, pow_zero, one_mul] at hBB
  subst hBB
  have hA' := zero_odd k _ ho
  rw [← h z0, ← hA] at hA'
  exact ⟨rfl, by omega, rfl⟩

/-- Normalized-form criterion. -/
theorem criterion (a b a' b' e e' q q' : ℕ) (hq : Odd q) (hq' : Odd q')
    (hb : b = 2 ^ e * q) (hb' : b' = 2 ^ e' * q') :
    (∃ i j, ∀ z, T^[i] (a + b * z) = T^[j] (a' + b' * z)) ↔
      (T^[e] a = T^[e'] a' ∧ shortcutSlope e a * q = shortcutSlope e' a' * q') := by
  subst hb hb'
  constructor
  · rintro ⟨i, j, h⟩
    have key : ∀ z, T^[i + e'] (T^[e] a + shortcutSlope e a * q * z) =
        T^[j + e] (T^[e'] a' + shortcutSlope e' a' * q' * z) := by
      intro z
      have := persist h (e + e') z
      rw [show i + (e + e') = (i + e') + e by omega, show j + (e + e') = (j + e) + e' by omega,
        iterate_add_apply T (i + e') e, iterate_add_apply T (j + e) e', affine_iter,
        affine_iter] at this
      exact this
    obtain ⟨-, hA, hB⟩ := odd_forms ((slope_odd e a).mul hq) ((slope_odd e' a').mul hq') key
    exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩
    refine ⟨e, e', fun z => ?_⟩
    rw [affine_iter, affine_iter, hA, hB]

end CollatzConjecture.NormalizedFormCriterion
