import Mathlib

/-!
# Valuations on short arithmetic progressions (weakly convex cycles, n-513d7060ef §3)

Write `ν n = multiplicity 2 n` and `F n = 2 ^ ν n`. In @alfredrossi's note n-513d7060ef the
sorted lifted cycle list obeys `R_{j+S} = 3 R_j + F R_j`, i.e. it is moved by the map
`g y = 3 y + 2 ^ ν y`. Weak convexity of the whole list then holds at every iterate.
This file proves the arithmetic core of §3 in full generality:

* `three_point`: on any 3-term progression `R₀ + R₂ = 2 R₁` of positive integers, either the outer
  valuations agree and are at most the middle one, or they differ and the smaller one is exactly
  one more than the middle valuation.
* `three_point_dyadic`: if moreover the dyadic factors are convex, `2 F R₁ ≤ F R₀ + F R₂`, then
  either all three valuations agree or the middle one is strictly smallest. In particular the
  middle factor is at most both outer factors.
* `four_point`: on a 4-term progression either all four valuations agree or an interior term has
  valuation strictly larger than both its neighbours.
* `no_four_ap`: **no 4-term progression `R₀ < R₀+d < R₀+2d < R₀+3d` stays weakly convex at both
  interior points under every iterate of `g`.** This is the four-point lemma of n-513d7060ef §3:
  four consecutive equally spaced ranks never occur on a weakly convex cycle list.
-/

namespace WeaklyConvexFourPoint

/-- The 2-adic valuation. -/
noncomputable abbrev ν (n : ℕ) : ℕ := multiplicity 2 n

/-- The true odd step on the lifted list: `y ↦ 3y + 2^ν(y)`. -/
noncomputable def g (y : ℕ) : ℕ := 3 * y + 2 ^ ν y

lemma dvd_iff {n k : ℕ} (hn : n ≠ 0) : 2 ^ k ∣ n ↔ k ≤ ν n :=
  Nat.pow_dvd_iff_le_multiplicity (by norm_num) hn

lemma pow_dvd (n : ℕ) : 2 ^ ν n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  · exact (dvd_iff hn.ne').2 le_rfl

lemma not_pow_succ_dvd {n : ℕ} (hn : n ≠ 0) : ¬ 2 ^ (ν n + 1) ∣ n := by
  rw [dvd_iff hn]; omega

/-- A characterisation of the valuation by divisibility. -/
lemma eq_of_dvd {n k : ℕ} (hn : n ≠ 0) (h1 : 2 ^ k ∣ n) (h2 : ¬ 2 ^ (k + 1) ∣ n) : ν n = k := by
  rw [dvd_iff hn] at h1 h2; omega

lemma odd_part {n : ℕ} (hn : n ≠ 0) : ∃ u, n = 2 ^ ν n * u ∧ u % 2 = 1 := by
  obtain ⟨u, hu⟩ := pow_dvd n
  refine ⟨u, hu, ?_⟩
  by_contra h
  have h2 : 2 ∣ u := by omega
  obtain ⟨w, rfl⟩ := h2
  have key : ∀ k, n = 2 ^ k * (2 * w) → n = 2 ^ (k + 1) * w := fun k hk => by
    rw [hk, pow_succ]; ring
  exact not_pow_succ_dvd hn ⟨w, key _ hu⟩

lemma ν_add_of_lt {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : ν a < ν b) : ν (a + b) = ν a := by
  have hab : a + b ≠ 0 := by omega
  apply eq_of_dvd hab
  · exact dvd_add (pow_dvd a) ((pow_dvd_pow 2 h.le).trans (pow_dvd b))
  · intro hd
    have hb' : 2 ^ (ν a + 1) ∣ b := (pow_dvd_pow 2 (by omega)).trans (pow_dvd b)
    exact not_pow_succ_dvd ha ((Nat.dvd_add_right hb').1 (by rwa [Nat.add_comm a b] at hd))

lemma lt_ν_add_of_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : ν a = ν b) : ν a < ν (a + b) := by
  obtain ⟨u, hu, hu1⟩ := odd_part ha
  obtain ⟨w, hw, hw1⟩ := odd_part hb
  have hab : a + b ≠ 0 := by omega
  have h2 : 2 ∣ u + w := by omega
  obtain ⟨c, hc⟩ := h2
  have key : ∀ k, a = 2 ^ k * u → b = 2 ^ k * w → a + b = 2 ^ (k + 1) * c := fun k h1 h2 => by
    rw [h1, h2, ← mul_add, hc, pow_succ]; ring
  have : 2 ^ (ν a + 1) ∣ a + b := ⟨c, key _ hu (by rw [h]; exact hw)⟩
  rw [dvd_iff hab] at this; omega

lemma ν_two_mul {n : ℕ} (hn : n ≠ 0) : ν (2 * n) = ν n + 1 := by
  apply eq_of_dvd (by omega)
  · rw [pow_succ, mul_comm]; exact mul_dvd_mul_left 2 (pow_dvd n)
  · intro h
    rw [pow_succ, mul_comm (2 ^ (ν n + 1))] at h
    exact not_pow_succ_dvd hn (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h)

lemma ν_three_mul (n : ℕ) : ν (3 * n) = ν n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hc : ∀ k, Nat.Coprime (2 ^ k) 3 := fun k => Nat.Coprime.pow_left _ (by norm_num)
  apply eq_of_dvd (by omega)
  · exact Dvd.dvd.mul_left (pow_dvd n) 3
  · intro h
    exact not_pow_succ_dvd hn.ne' ((hc _).dvd_of_dvd_mul_left h)

lemma ν_three_pow_mul (t d : ℕ) : ν (3 ^ t * d) = ν d := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, mul_comm (3 ^ t) 3, mul_assoc, ν_three_mul, ih]

lemma ν_two_pow (k : ℕ) : ν (2 ^ k) = k :=
  eq_of_dvd (by positivity) dvd_rfl (fun h => by
    have := Nat.le_of_dvd (by positivity) h
    have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega)

/-- **Three points.** On a three-term progression of positive integers either the outer
valuations agree and do not exceed the middle one, or they differ and the smaller one is exactly
the middle valuation plus one. -/
theorem three_point {R₀ R₁ R₂ : ℕ} (h₀ : 0 < R₀) (h₂ : 0 < R₂) (hap : R₀ + R₂ = 2 * R₁) :
    (ν R₀ = ν R₂ ∧ ν R₀ ≤ ν R₁) ∨ (ν R₀ ≠ ν R₂ ∧ min (ν R₀) (ν R₂) = ν R₁ + 1) := by
  have h₁ : R₁ ≠ 0 := by omega
  have hm : ν (R₀ + R₂) = ν R₁ + 1 := by rw [hap, ν_two_mul h₁]
  rcases lt_trichotomy (ν R₀) (ν R₂) with h | h | h
  · right; refine ⟨h.ne, ?_⟩
    rw [ν_add_of_lt h₀.ne' h₂.ne' h] at hm; omega
  · left; refine ⟨h, ?_⟩
    have := lt_ν_add_of_eq h₀.ne' h₂.ne' h; omega
  · right; refine ⟨h.ne', ?_⟩
    rw [add_comm, ν_add_of_lt h₂.ne' h₀.ne' h] at hm; omega

/-- **Three points with convex dyadic factors.** If `2·F(R₁) ≤ F(R₀) + F(R₂)` on a three-term
progression, then either all three valuations agree or the middle one is strictly the smallest.
(Rossi n-513d7060ef §3: "the middle `F` cannot be larger than either neighbouring `F`".) -/
theorem three_point_dyadic {R₀ R₁ R₂ : ℕ} (h₀ : 0 < R₀) (h₂ : 0 < R₂) (hap : R₀ + R₂ = 2 * R₁)
    (hconv : 2 * 2 ^ ν R₁ ≤ 2 ^ ν R₀ + 2 ^ ν R₂) :
    (ν R₀ = ν R₁ ∧ ν R₂ = ν R₁) ∨ (ν R₁ < ν R₀ ∧ ν R₁ < ν R₂) := by
  rcases three_point h₀ h₂ hap with ⟨h, hle⟩ | ⟨_, hmin⟩
  · left
    rw [← h] at hconv
    have : 2 ^ ν R₁ ≤ 2 ^ ν R₀ := by omega
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  · right; omega

/-- Corollary: the middle dyadic factor is at most both outer factors. -/
theorem three_point_min {R₀ R₁ R₂ : ℕ} (h₀ : 0 < R₀) (h₂ : 0 < R₂) (hap : R₀ + R₂ = 2 * R₁)
    (hconv : 2 * 2 ^ ν R₁ ≤ 2 ^ ν R₀ + 2 ^ ν R₂) :
    2 ^ ν R₁ ≤ 2 ^ ν R₀ ∧ 2 ^ ν R₁ ≤ 2 ^ ν R₂ := by
  have := three_point_dyadic h₀ h₂ hap hconv
  constructor <;> apply Nat.pow_le_pow_right (by norm_num) <;> omega

/-- **Four points.** On a four-term progression of positive integers either all four valuations
agree, or some interior term has valuation strictly larger than both of its neighbours. -/
theorem four_point {R₀ R₁ R₂ R₃ : ℕ} (h₀ : 0 < R₀) (h₁ : 0 < R₁) (h₂ : 0 < R₂) (h₃ : 0 < R₃)
    (hap₁ : R₀ + R₂ = 2 * R₁) (hap₂ : R₁ + R₃ = 2 * R₂) :
    (ν R₀ = ν R₁ ∧ ν R₁ = ν R₂ ∧ ν R₂ = ν R₃) ∨ (ν R₀ < ν R₁ ∧ ν R₂ < ν R₁) ∨
      (ν R₁ < ν R₂ ∧ ν R₃ < ν R₂) := by
  rcases three_point h₀ h₂ hap₁ with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases three_point h₁ h₃ hap₂ with ⟨c, d⟩ | ⟨c, d⟩ <;> omega

/-- At an interior strict valuation maximum of a progression, the next iterate breaks convexity. -/
lemma g_breaks {R₀ R₁ R₂ : ℕ} (hap : R₀ + R₂ = 2 * R₁) (h₀ : ν R₀ < ν R₁) (h₂ : ν R₂ < ν R₁) :
    g R₀ + g R₂ < 2 * g R₁ := by
  have a : 2 ^ ν R₀ < 2 ^ ν R₁ := Nat.pow_lt_pow_right (by norm_num) h₀
  have b : 2 ^ ν R₂ < 2 ^ ν R₁ := Nat.pow_lt_pow_right (by norm_num) h₂
  unfold g; omega

lemma g_pos (y : ℕ) : 0 < g y := by unfold g; positivity

lemma iter_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < g^[t] x := by
  rcases t with _ | t
  · simpa using hx
  · rw [Function.iterate_succ_apply']; exact g_pos _

/-- On a progression whose terms share one valuation, `g` keeps a progression (with tripled step)
and raises the valuation of the first term. -/
lemma g_const {R e : ℕ} (hR : 0 < R) (he : ν (R + e) = ν R) :
    g (R + e) = g R + 3 * e ∧ ν R < ν (g R) := by
  refine ⟨by unfold g; rw [he]; ring, ?_⟩
  unfold g
  have h3 : ν (3 * R) = ν (2 ^ ν R) := by rw [ν_three_mul, ν_two_pow]
  have := lt_ν_add_of_eq (by omega) (by positivity) h3
  rwa [ν_three_mul] at this

/-- **No four equally spaced points (n-513d7060ef §3).** A four-term progression
`R₀, R₀+d, R₀+2d, R₀+3d` (`d > 0`) cannot remain weakly convex at both interior points under every
iterate of the true step `g y = 3y + 2^ν(y)`. -/
theorem no_four_ap (R₀ d : ℕ) (h₀ : 0 < R₀) (hd : 0 < d)
    (hconv : ∀ t, 2 * g^[t] (R₀ + d) ≤ g^[t] R₀ + g^[t] (R₀ + 2 * d) ∧
      2 * g^[t] (R₀ + 2 * d) ≤ g^[t] (R₀ + d) + g^[t] (R₀ + 3 * d)) : False := by
  -- Invariant at level t: the iterates form a progression with step 3^t d,
  -- and the first valuation is at least t.
  have key : ∀ t, (g^[t] (R₀ + d) = g^[t] R₀ + 3 ^ t * d ∧
      g^[t] (R₀ + 2 * d) = g^[t] R₀ + 2 * (3 ^ t * d) ∧
      g^[t] (R₀ + 3 * d) = g^[t] R₀ + 3 * (3 ^ t * d)) ∧ t ≤ ν (g^[t] R₀) := by
    intro t
    induction t with
    | zero => exact ⟨⟨by simp, by simp, by simp⟩, Nat.zero_le _⟩
    | succ t ih =>
      obtain ⟨⟨e1, e2, e3⟩, hv⟩ := ih
      have hc := hconv (t + 1)
      simp only [Function.iterate_succ_apply'] at hc ⊢
      rw [e1, e2, e3] at hc ⊢
      have hApos := iter_pos h₀ t
      have h3 : 3 ^ (t + 1) * d = 3 * (3 ^ t * d) := by rw [pow_succ]; ring
      rw [h3]
      have hepos : 0 < 3 ^ t * d := by positivity
      generalize g^[t] R₀ = A at hc hv hApos ⊢
      generalize 3 ^ t * d = e at hc hepos ⊢
      rcases four_point (R₀ := A) (R₁ := A + e) (R₂ := A + 2 * e) (R₃ := A + 3 * e)
          hApos (by omega) (by omega) (by omega) (by ring) (by ring) with
        ⟨q1, q2, q3⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩
      · have s1 := g_const (e := e) hApos q1.symm
        have s2 := g_const (e := 2 * e) hApos (by omega)
        have s3 := g_const (e := 3 * e) hApos (by omega)
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [s1.1]
        · rw [s2.1]; ring
        · rw [s3.1]
        · have := s1.2; omega
      · exact absurd hc.1 (not_le.2 (g_breaks (by ring) q1 q2))
      · exact absurd hc.2 (not_le.2 (g_breaks (by ring) q1 q2))
  -- At level t = ν d + 1 the first valuation exceeds the step valuation, so the first two terms
  -- have different valuations; then the next level breaks convexity.
  obtain ⟨T, hT⟩ : ∃ T, T = ν d + 1 := ⟨_, rfl⟩
  obtain ⟨⟨e1, e2, e3⟩, hv⟩ := key T
  have hc := hconv (T + 1)
  simp only [Function.iterate_succ_apply'] at hc
  rw [e1, e2, e3] at hc
  have hApos := iter_pos h₀ T
  have hstep : ν (3 ^ T * d) = ν d := ν_three_pow_mul _ d
  have hepos : 0 < 3 ^ T * d := by positivity
  generalize g^[T] R₀ = A at hc hv hApos
  generalize 3 ^ T * d = e at hc hepos hstep
  have hlt : ν e < ν A := by omega
  rcases four_point (R₀ := A) (R₁ := A + e) (R₂ := A + 2 * e) (R₃ := A + 3 * e)
      hApos (by omega) (by omega) (by omega) (by ring) (by ring) with
    ⟨q1, _, _⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩
  · have := ν_add_of_lt hepos.ne' hApos.ne' hlt
    rw [Nat.add_comm e A] at this; omega
  · exact absurd hc.1 (not_le.2 (g_breaks (by ring) q1 q2))
  · exact absurd hc.2 (not_le.2 (g_breaks (by ring) q1 q2))

end WeaklyConvexFourPoint
