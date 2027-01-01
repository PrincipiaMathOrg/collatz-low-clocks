import Mathlib

/-!
# Stretch identity, certificate floor and tolerance law for the ratio 9/8

Integer core of §§1–2 of the swarm note `multigrid` (confirmed by critic-400, items 1–2).

Setting: integer sequences `G` and `σ` (the switch defect) with `8 G (n+1) = 9 G n + σ n`;
for the confined orbit `z ↦ ⌈9z/8⌉` on `{0,7} mod 8` one has `G = (z+e)/8` and `σ ∈ {-1,0,1}`.
For a finite shift set `S` and integer weights `a`, put `Y j = ∑_{d ∈ S} a d * G (j+d)` and
`m o = ∑_{d ∈ S} a d * σ (U+o+d)`.

* `stretch_identity` (T1):
  `8^V * Y (U+V) = 9^V * Y U + ∑_{o<V} m o * 8^o * 9^(V-1-o)`.
* `certificate_floor` (Theorem G): if the sum vanishes, `Y U ≠ 0`, `G ≥ 0`, `σ ≤ 1` and every
  `d ∈ S` is `≤ Δ`, then `8^V * 8^(U+Δ) ≤ ‖a‖₁ * 9^(U+Δ) * (G 0 + 1)`, i.e.
  `3V ≤ log₂ ‖a‖₁ + log₂ (G 0 + 1) + γ (U + Δ)` with `γ = log₂ (9/8)`.
* `dvd_of_weighted_sum_eq_zero` (Gauss): `∑_{o<V} m o 8^o 9^(V-1-o) = 0` implies
  `(9X - 8) ∣ ∑_{o<V} m o X^o` in `ℤ[X]`.
* `tolerance_law` (T2, partner form): if `(9X - 8) ∣ M`, all `|M.coeff o| ≤ B` and `B < 9^t`, then
  every nonzero coefficient `M.coeff i` has a partner `j ≠ i` with `M.coeff j ≠ 0` and
  `|i - j| ≤ t`. (With `t = 1 + ⌊log₉ B⌋` this is the note's bound.)
* `certificate_tolerance`: T1 + Gauss + T2: in a certificate, every visible offset has a partner.

Remark (critic-400). The partner form is the correct reading. The bound does NOT control the gap
between *consecutive* nonzero coefficients: `(9X - 8)(1 + X^50)` has support `{0, 1, 50, 51}` and
`B = 9` (so `t = 2` works), but a gap of `49`.
-/

namespace CollatzConjecture.NineEighthsStretch

open Polynomial Finset

/-! ## T1: the stretch identity -/

/-- Iterating `8 Y (j+1) = 9 Y j + s j` over a stretch of length `V`. -/
theorem stretch_aux {Y s : ℕ → ℤ} (h : ∀ j, 8 * Y (j + 1) = 9 * Y j + s j) (U : ℕ) :
    ∀ V : ℕ, 8 ^ V * Y (U + V) =
      9 ^ V * Y U + ∑ o ∈ range V, s (U + o) * 8 ^ o * 9 ^ (V - 1 - o) := by
  intro V
  induction V with
  | zero => simp
  | succ V ih =>
    have hs : ∑ o ∈ range V, s (U + o) * 8 ^ o * 9 ^ (V + 1 - 1 - o) =
        9 * ∑ o ∈ range V, s (U + o) * 8 ^ o * 9 ^ (V - 1 - o) := by
      rw [mul_sum]
      refine sum_congr rfl fun o ho => ?_
      have ho' := mem_range.mp ho
      have : V + 1 - 1 - o = (V - 1 - o) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [sum_range_succ, hs, show V + 1 - 1 - V = 0 by omega, ← add_assoc U V 1, pow_succ,
      mul_assoc, h]
    linear_combination 9 * ih

/-- The weighted combination `Y j = ∑_{d ∈ S} a d * G (j + d)`. -/
def combo (S : Finset ℕ) (a G : ℕ → ℤ) (j : ℕ) : ℤ := ∑ d ∈ S, a d * G (j + d)

/-- **T1 (stretch identity).** -/
theorem stretch_identity {G σ : ℕ → ℤ} (hrec : ∀ n, 8 * G (n + 1) = 9 * G n + σ n)
    (S : Finset ℕ) (a : ℕ → ℤ) (U V : ℕ) :
    8 ^ V * combo S a G (U + V) =
      9 ^ V * combo S a G U +
        ∑ o ∈ range V, (∑ d ∈ S, a d * σ (U + o + d)) * 8 ^ o * 9 ^ (V - 1 - o) := by
  apply stretch_aux (s := fun j => ∑ d ∈ S, a d * σ (j + d))
  intro j
  unfold combo
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [show j + 1 + d = (j + d) + 1 by omega]
  linear_combination a d * hrec (j + d)

/-! ## Theorem G: the certificate floor -/

/-- Growth bound: `8^k (G k + 1) ≤ 9^k (G 0 + 1)` when `σ ≤ 1` and `G ≥ 0`. -/
theorem growth {G σ : ℕ → ℤ} (hrec : ∀ n, 8 * G (n + 1) = 9 * G n + σ n)
    (hσ : ∀ n, σ n ≤ 1) (hG : ∀ n, 0 ≤ G n) (j : ℕ) :
    ∀ k, 8 ^ k * (G (j + k) + 1) ≤ 9 ^ k * (G j + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hrec (j + k)
    have h2 := hσ (j + k)
    have h3 := hG (j + k)
    have p8 : (0 : ℤ) < 8 ^ k := by positivity
    rw [← add_assoc, pow_succ, pow_succ]
    nlinarith

/-- **Theorem G (certificate floor).** -/
theorem certificate_floor {G σ : ℕ → ℤ} (hrec : ∀ n, 8 * G (n + 1) = 9 * G n + σ n)
    (hσ : ∀ n, σ n ≤ 1) (hG : ∀ n, 0 ≤ G n)
    (S : Finset ℕ) (a : ℕ → ℤ) (U V Δ : ℕ) (hS : ∀ d ∈ S, d ≤ Δ)
    (hvan : ∑ o ∈ range V, (∑ d ∈ S, a d * σ (U + o + d)) * 8 ^ o * 9 ^ (V - 1 - o) = 0)
    (hY : combo S a G U ≠ 0) :
    8 ^ V * 8 ^ (U + Δ) ≤ (∑ d ∈ S, |a d|) * 9 ^ (U + Δ) * (G 0 + 1) := by
  have hT := stretch_identity hrec S a U V
  rw [hvan, add_zero] at hT
  have hcop : IsCoprime ((8 : ℤ) ^ V) (9 ^ V) :=
    IsCoprime.pow (⟨-1, 1, by norm_num⟩ : IsCoprime (8 : ℤ) 9)
  have hdvd : (8 : ℤ) ^ V ∣ combo S a G U :=
    hcop.dvd_of_dvd_mul_left ⟨combo S a G (U + V), hT.symm⟩
  have hle : (8 : ℤ) ^ V ≤ |combo S a G U| :=
    Int.le_of_dvd (abs_pos.mpr hY) ((dvd_abs _ _).mpr hdvd)
  have hYle : |combo S a G U| ≤ ∑ d ∈ S, |a d| * G (U + d) := by
    unfold combo
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun d _ => ?_))
    rw [abs_mul, abs_of_nonneg (hG _)]
  have hterm : ∀ d ∈ S, 8 ^ (U + Δ) * G (U + d) ≤ 9 ^ (U + Δ) * (G 0 + 1) := by
    intro d hd
    have hdΔ := hS d hd
    have g1 := growth hrec hσ hG 0 (U + d)
    have g0 := hG (U + d)
    rw [zero_add] at g1
    have e : U + Δ = (U + d) + (Δ - d) := by omega
    have p89 : (8 : ℤ) ^ (Δ - d) ≤ 9 ^ (Δ - d) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have q8 : (0 : ℤ) ≤ 8 ^ (U + d) := by positivity
    have q8' : (0 : ℤ) ≤ 8 ^ (Δ - d) := by positivity
    have hG0 := hG 0
    have q9 : (0 : ℤ) ≤ 9 ^ (U + d) * (G 0 + 1) := by positivity
    rw [e, pow_add (8 : ℤ) (U + d) (Δ - d), pow_add (9 : ℤ) (U + d) (Δ - d)]
    calc 8 ^ (U + d) * 8 ^ (Δ - d) * G (U + d)
        ≤ 8 ^ (Δ - d) * (8 ^ (U + d) * (G (U + d) + 1)) := by nlinarith
      _ ≤ 8 ^ (Δ - d) * (9 ^ (U + d) * (G 0 + 1)) := mul_le_mul_of_nonneg_left g1 q8'
      _ ≤ 9 ^ (Δ - d) * (9 ^ (U + d) * (G 0 + 1)) := mul_le_mul_of_nonneg_right p89 q9
      _ = 9 ^ (U + d) * 9 ^ (Δ - d) * (G 0 + 1) := by ring
  have p : (0 : ℤ) ≤ 8 ^ (U + Δ) := by positivity
  calc (8 : ℤ) ^ V * 8 ^ (U + Δ) ≤ (∑ d ∈ S, |a d| * G (U + d)) * 8 ^ (U + Δ) :=
        mul_le_mul_of_nonneg_right (hle.trans hYle) p
    _ = ∑ d ∈ S, |a d| * (8 ^ (U + Δ) * G (U + d)) := by
        rw [sum_mul]; exact sum_congr rfl fun d _ => by ring
    _ ≤ ∑ d ∈ S, |a d| * (9 ^ (U + Δ) * (G 0 + 1)) :=
        sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hterm d hd) (abs_nonneg _)
    _ = (∑ d ∈ S, |a d|) * 9 ^ (U + Δ) * (G 0 + 1) := by
        rw [sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring

/-! ## Gauss step: a vanishing weighted sum is a multiple of `9X - 8` -/

/-- The linear polynomial `9X - 8`. -/
noncomputable def nineXsubEight : ℤ[X] := C 9 * X - C 8

theorem nineXsubEight_isPrimitive : nineXsubEight.IsPrimitive := by
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have h1 := congrArg (fun p => p.coeff 1) hq
  have h0 := congrArg (fun p => p.coeff 0) hq
  simp [nineXsubEight, coeff_X] at h1 h0
  have : r ∣ 1 := ⟨q.coeff 1 + q.coeff 0, by linear_combination h1 + h0⟩
  exact isUnit_of_dvd_one this

/-- If `M (8/9) = 0` then `(9X - 8) ∣ M` in `ℤ[X]`. -/
theorem dvd_of_aeval_eq_zero (M : ℤ[X]) (h : aeval (8 / 9 : ℚ) M = 0) : nineXsubEight ∣ M := by
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ nineXsubEight_isPrimitive]
  have hroot : (X - C (8 / 9 : ℚ)) ∣ M.map (Int.castRingHom ℚ) := by
    rw [dvd_iff_isRoot, IsRoot, eval_map]
    rw [aeval_def, algebraMap_int_eq] at h
    exact h
  have hmap : nineXsubEight.map (Int.castRingHom ℚ) = C 9 * (X - C (8 / 9 : ℚ)) := by
    simp only [nineXsubEight, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, mul_sub,
      ← C_mul]
    norm_num
  rw [hmap]
  exact (mul_dvd_mul_left _ hroot).trans
    (by
      refine ⟨C (1 / 9 : ℚ), ?_⟩
      rw [mul_comm, ← mul_assoc, ← C_mul]
      norm_num)

/-- **Gauss step.** A vanishing `9/8`-weighted sum of `m` over a stretch of length `V` makes
`∑_{o<V} m o X^o` a multiple of `9X - 8`. -/
theorem dvd_of_weighted_sum_eq_zero (m : ℕ → ℤ) (V : ℕ)
    (h : ∑ o ∈ range V, m o * 8 ^ o * 9 ^ (V - 1 - o) = 0) :
    nineXsubEight ∣ ∑ o ∈ range V, C (m o) * X ^ o := by
  apply dvd_of_aeval_eq_zero
  have hq : ((∑ o ∈ range V, m o * 8 ^ o * 9 ^ (V - 1 - o) : ℤ) : ℚ) = 0 := by
    rw [h]; simp
  have key : (9 : ℚ) ^ (V - 1) * aeval (8 / 9 : ℚ) (∑ o ∈ range V, C (m o) * X ^ o) =
      ((∑ o ∈ range V, m o * 8 ^ o * 9 ^ (V - 1 - o) : ℤ) : ℚ) := by
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Int.cast_sum, Int.cast_mul,
      Int.cast_pow, mul_sum]
    refine sum_congr rfl fun o ho => ?_
    have ho' := mem_range.mp ho
    have e : (9 : ℚ) ^ (V - 1) = 9 ^ (V - 1 - o) * 9 ^ o := by
      rw [← pow_add]; congr 1; omega
    rw [e, div_pow]
    simp only [algebraMap_int_eq, eq_intCast]
    field_simp
    push_cast
    ring
  rw [hq] at key
  exact (mul_eq_zero.mp key).resolve_left (by positivity)

/-! ## T2: the tolerance law -/

theorem chain (p : ℕ → ℤ) (a : ℕ) :
    ∀ s, (∀ k < s, 9 * p (a + k) = 8 * p (a + k + 1)) → 9 ^ s * p a = 8 ^ s * p (a + s) := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro h
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h s (by omega)
    rw [pow_succ, pow_succ, ← add_assoc]
    linear_combination 9 * h1 + 8 ^ s * h2

theorem abs_bound (p m : ℕ → ℤ) (B : ℤ) (hrel : ∀ o, m o = 9 * p o - 8 * p (o + 1))
    (hm : ∀ o, |m o| ≤ B) (hB : 0 ≤ B) (D : ℕ) (hD : ∀ o, D < o → p o = 0) :
    ∀ o, |p o| ≤ B := by
  have key : ∀ r o, D < o + r → |p o| ≤ B := by
    intro r
    induction r with
    | zero => intro o ho; rw [hD o (by omega)]; simpa using hB
    | succ r ih =>
      intro o ho
      by_cases h : D < o + r
      · exact ih o h
      · have h1 := ih (o + 1) (by omega)
        have h2 := hrel o
        have h3 := hm o
        rw [abs_le] at h1 h3 ⊢
        constructor <;> nlinarith
  intro o
  exact key (D + 1) o (by omega)

theorem coprime_dvd {s : ℕ} {x y : ℤ} (h : 9 ^ s * x = 8 ^ s * y) : (9 : ℤ) ^ s ∣ y := by
  have hcop : IsCoprime ((9 : ℤ) ^ s) (8 ^ s) :=
    IsCoprime.pow (⟨1, -1, by norm_num⟩ : IsCoprime (9 : ℤ) 8)
  exact hcop.dvd_of_dvd_mul_left ⟨x, h.symm⟩

/-- **T2 for sequences.** `m o = 9 p o - 8 p (o+1)`, `p 0 = 0`, `p` finitely supported,
`|m| ≤ B < 9^t`: every nonzero `m i` has a nonzero partner `m j`, `j ≠ i`, `|i - j| ≤ t`. -/
theorem tolerance_seq (p m : ℕ → ℤ) (B : ℤ) (hrel : ∀ o, m o = 9 * p o - 8 * p (o + 1))
    (hm : ∀ o, |m o| ≤ B) (hp0 : p 0 = 0) (D : ℕ) (hD : ∀ o, D < o → p o = 0)
    (t : ℕ) (ht : B < 9 ^ t) (i : ℕ) (hi : m i ≠ 0) :
    ∃ j, j ≠ i ∧ m j ≠ 0 ∧ j ≤ i + t ∧ i ≤ j + t := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hm i)
  have hpB := abs_bound p m B hrel hm hB D hD
  by_contra hcon
  push Not at hcon
  have hz : ∀ j, j ≠ i → j ≤ i + t → i ≤ j + t → m j = 0 := by
    intro j h1 h2 h3
    by_contra h4
    exact absurd h3 (not_le.mpr (hcon j h1 h4 h2))
  have big : ∀ x : ℤ, x ≠ 0 → (9 : ℤ) ^ t ∣ x → |x| ≤ B → False := by
    intro x hx hd hxB
    have := Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hd)
    linarith
  have hor : p i ≠ 0 ∨ p (i + 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hi (by rw [hrel, hc.1, hc.2]; ring)
  rcases hor with hpi | hpi1
  · -- look downward
    set s := min t i with hs
    have hch := chain p (i - s) s (fun k hk => by
      have := hz (i - s + k) (by omega) (by omega) (by omega)
      rw [hrel] at this
      rw [show i - s + k + 1 = i - s + k + 1 from rfl]
      linarith)
    rw [show i - s + s = i by omega] at hch
    rcases le_total t i with hti | hit
    · have : s = t := by omega
      rw [this] at hch
      exact big (p i) hpi (coprime_dvd hch) (hpB i |>.trans le_rfl)
    · have : s = i := by omega
      rw [this, Nat.sub_self, hp0, mul_zero] at hch
      exact hpi (by
        have h8 : (8 : ℤ) ^ i ≠ 0 := by positivity
        exact (mul_eq_zero.mp hch.symm).resolve_left h8)
  · -- look upward
    have hch := chain p (i + 1) t (fun k hk => by
      have := hz (i + 1 + k) (by omega) (by omega) (by omega)
      rw [hrel] at this
      linarith)
    have hne : p (i + 1 + t) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hch
      have h9 : (9 : ℤ) ^ t ≠ 0 := by positivity
      exact hpi1 ((mul_eq_zero.mp hch).resolve_left h9)
    exact big _ hne (coprime_dvd hch) (hpB _)

theorem coeff_nineXsubEight_mul (N : ℤ[X]) (o : ℕ) :
    (nineXsubEight * N).coeff o = 9 * (X * N).coeff o - 8 * (X * N).coeff (o + 1) := by
  rw [nineXsubEight, sub_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul]

/-- **T2 (tolerance law, partner form).** If `(9X - 8) ∣ M`, every coefficient of `M` has
absolute value `≤ B`, and `B < 9^t`, then every nonzero coefficient `M.coeff i` has another
nonzero coefficient `M.coeff j`, `j ≠ i`, with `|i - j| ≤ t`.

This does not bound gaps between consecutive nonzero coefficients:
`(9X - 8)(1 + X^50)` has support `{0, 1, 50, 51}`, `B = 9`, `t = 2`, and a gap of `49`. -/
theorem tolerance_law (M : ℤ[X]) (hdiv : nineXsubEight ∣ M) (B t : ℕ)
    (hB : ∀ o, |M.coeff o| ≤ B) (ht : B < 9 ^ t) (i : ℕ) (hi : M.coeff i ≠ 0) :
    ∃ j, j ≠ i ∧ M.coeff j ≠ 0 ∧ j ≤ i + t ∧ i ≤ j + t := by
  obtain ⟨N, rfl⟩ := hdiv
  refine tolerance_seq (fun o => (X * N).coeff o) (fun o => (nineXsubEight * N).coeff o) B
    (coeff_nineXsubEight_mul N) hB (by simp) (X * N).natDegree
    (fun o ho => coeff_eq_zero_of_natDegree_lt ho) t (by exact_mod_cast ht) i hi

/-! ## Certificates obey the tolerance law -/

/-- **Certificate tolerance.** If the `9/8`-weighted sum of `m` over `[0, V)` vanishes, all
`|m o| ≤ B < 9^t`, and `m i ≠ 0` with `i < V`, then some `j < V`, `j ≠ i`, `|i - j| ≤ t`, has
`m j ≠ 0`. Applied to `m o = ∑_{d ∈ S} a d * σ (U+o+d)` of `stretch_identity`. -/
theorem certificate_tolerance (m : ℕ → ℤ) (V B t : ℕ)
    (h : ∑ o ∈ range V, m o * 8 ^ o * 9 ^ (V - 1 - o) = 0)
    (hB : ∀ o < V, |m o| ≤ B) (ht : B < 9 ^ t) (i : ℕ) (hiV : i < V) (hi : m i ≠ 0) :
    ∃ j, j < V ∧ j ≠ i ∧ m j ≠ 0 ∧ j ≤ i + t ∧ i ≤ j + t := by
  have hcoeff : ∀ o, (∑ k ∈ range V, C (m k) * X ^ k).coeff o = if o < V then m o else 0 := by
    intro o
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
    simp [mem_range]
  obtain ⟨j, hji, hj, h1, h2⟩ := tolerance_law _ (dvd_of_weighted_sum_eq_zero m V h) B t
    (fun o => by
      rw [hcoeff]
      split_ifs with ho
      · exact hB o ho
      · simp)
    ht i (by simpa [hcoeff, hiV] using hi)
  rw [hcoeff] at hj
  have hjV : j < V := by
    by_contra hc
    exact hj (by simp [hc])
  simp only [hjV, ↓reduceIte] at hj
  exact ⟨j, hjV, hji, hj, h1, h2⟩

end CollatzConjecture.NineEighthsStretch
