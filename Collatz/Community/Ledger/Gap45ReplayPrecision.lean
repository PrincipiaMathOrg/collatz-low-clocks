import Mathlib

/-!
# Gap45 direct replay precision

Exact versus modular replay for the Gap45 pair update.  The exact state
`(B, p)` updates by `((B - p) / 2, p / 3)` at odd `B` and by `(B / 2, p)`
at even `B`.  The modular copy, reduced modulo `2 ^ N`, updates by
`(((b - q) % 2 ^ N) / 2, (q * inv3) % 2 ^ N)` at odd `b` and by
`(b / 2, q)` at even `b`, where `3 * inv3 ≡ 1 [ZMOD 2 ^ N]`.

For `p₀ = 3 ^ e` with `N ≤ e` (in the delegated instance
`e = l - 46`, `l ≥ N + 46`, `B₀ = 3 ^ (l - 43) + 1`; here `B₀` is an
arbitrary integer, which is stronger), after `t ≤ N` steps the modular
copy agrees with the exact state in the first coordinate modulo
`2 ^ (N - t)` and in the second coordinate modulo `2 ^ N`.  Hence the
parity decisions agree for `t < N`, and `3 ∣ p` at every odd step
`t < N`.  Explicit hypotheses only; no census constants.
-/

namespace Gap45ReplayPrecision

/-- Exact Gap45 pair update over the integers. -/
def exactStep (s : ℤ × ℤ) : ℤ × ℤ :=
  if Odd s.1 then ((s.1 - s.2) / 2, s.2 / 3) else (s.1 / 2, s.2)

/-- Modular Gap45 pair update, with `inv3` an inverse of `3` modulo `2 ^ N`. -/
def modStep (N : ℕ) (inv3 : ℤ) (s : ℤ × ℤ) : ℤ × ℤ :=
  if Odd s.1 then (((s.1 - s.2) % (2 : ℤ) ^ N) / 2, (s.2 * inv3) % (2 : ℤ) ^ N)
  else (s.1 / 2, s.2)

/-- Exact state after `t` steps from `(B₀, 3 ^ e)`. -/
def exactState (B₀ : ℤ) (e t : ℕ) : ℤ × ℤ :=
  exactStep^[t] (B₀, (3 : ℤ) ^ e)

/-- Modular state after `t` steps from the reductions of `(B₀, 3 ^ e)`
modulo `2 ^ N`. -/
def modState (N : ℕ) (inv3 B₀ : ℤ) (e t : ℕ) : ℤ × ℤ :=
  (modStep N inv3)^[t] (B₀ % (2 : ℤ) ^ N, ((3 : ℤ) ^ e) % (2 : ℤ) ^ N)

/-- Weakening a congruence to a divisor of the modulus. -/
theorem modEq_of_dvd {d n a b : ℤ} (hd : d ∣ n) (h : a ≡ b [ZMOD n]) :
    a ≡ b [ZMOD d] :=
  Int.modEq_iff_dvd.mpr (dvd_trans hd (Int.modEq_iff_dvd.mp h))

/-- Congruence modulo a power of two at least `2` determines parity. -/
theorem odd_iff_of_modEq_pow {m : ℕ} {a b : ℤ}
    (h : a ≡ b [ZMOD (2 : ℤ) ^ (m + 1)]) : Odd a ↔ Odd b := by
  have h2 : a ≡ b [ZMOD 2] := by
    apply modEq_of_dvd _ h
    exact ⟨(2 : ℤ) ^ m, by rw [pow_succ]; ring⟩
  constructor <;> intro ho
  · obtain ⟨k, hk⟩ := ho
    refine ⟨k + (b - a) / 2, ?_⟩
    have hdvd : (2 : ℤ) ∣ b - a := Int.modEq_iff_dvd.mp h2
    have := Int.ediv_mul_cancel hdvd
    omega
  · obtain ⟨k, hk⟩ := ho
    refine ⟨k - (b - a) / 2, ?_⟩
    have hdvd : (2 : ℤ) ∣ b - a := Int.modEq_iff_dvd.mp h2
    have := Int.ediv_mul_cancel hdvd
    omega

/-- Halving even integers preserves congruence, losing one bit. -/
theorem half_modEq {m : ℕ} {x y : ℤ} (hx : Even x) (hy : Even y)
    (h : x ≡ y [ZMOD (2 : ℤ) ^ (m + 1)]) :
    x / 2 ≡ y / 2 [ZMOD (2 : ℤ) ^ m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have hx2 : x / 2 * 2 = x := Int.ediv_mul_cancel (even_iff_two_dvd.mp hx)
  have hy2 : y / 2 * 2 = y := Int.ediv_mul_cancel (even_iff_two_dvd.mp hy)
  have hpow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ]; ring
  have hc2 : y - x = 2 * ((2 : ℤ) ^ m * c) := by rw [hc, hpow]; ring
  omega

/-- One-step precision: congruent inputs give the same parity decision and
congruent outputs, with one bit lost in the first coordinate. -/
theorem step_congr {N m : ℕ} {B p b q inv3 : ℤ}
    (hB : b ≡ B [ZMOD (2 : ℤ) ^ (m + 1)])
    (hp : q ≡ p [ZMOD (2 : ℤ) ^ N])
    (hpodd : Odd p)
    (hdiv : Odd B → (3 : ℤ) ∣ p)
    (hinv : 3 * inv3 ≡ 1 [ZMOD (2 : ℤ) ^ N])
    (hm : m + 1 ≤ N) :
    (Odd b ↔ Odd B) ∧
    (modStep N inv3 (b, q)).1 ≡ (exactStep (B, p)).1 [ZMOD (2 : ℤ) ^ m] ∧
    (modStep N inv3 (b, q)).2 ≡ (exactStep (B, p)).2 [ZMOD (2 : ℤ) ^ N] ∧
    Odd (exactStep (B, p)).2 := by
  have hpar : Odd b ↔ Odd B := odd_iff_of_modEq_pow hB
  have hpow_dvd : (2 : ℤ) ^ (m + 1) ∣ (2 : ℤ) ^ N :=
    pow_dvd_pow 2 hm
  have hp' : q ≡ p [ZMOD (2 : ℤ) ^ (m + 1)] := modEq_of_dvd hpow_dvd hp
  have hN : 0 < N := by omega
  have hqodd : Odd q := by
    have hqp : q ≡ p [ZMOD (2 : ℤ) ^ ((N - 1) + 1)] := by
      simpa [Nat.sub_add_cancel hN] using hp
    exact (odd_iff_of_modEq_pow hqp).mpr hpodd
  refine ⟨hpar, ?_, ?_, ?_⟩
  · by_cases hodd : Odd B
    · have hbodd : Odd b := hpar.mpr hodd
      simp only [modStep, exactStep, if_pos hbodd, if_pos hodd]
      apply half_modEq
      · -- `(b - q) % 2 ^ N` is even
        have h1 : (b - q) % (2 : ℤ) ^ N ≡ b - q [ZMOD (2 : ℤ) ^ N] :=
          Int.mod_modEq _ _
        have h2 : (b - q) % (2 : ℤ) ^ N ≡ b - q [ZMOD 2] := by
          apply modEq_of_dvd _ h1
          exact ⟨(2 : ℤ) ^ (N - 1), by
            rw [← pow_succ', Nat.sub_add_cancel hN]⟩
        have heven : Even (b - q) := hbodd.sub_odd hqodd
        obtain ⟨k, hk⟩ := heven
        have hdvd : (2 : ℤ) ∣ (b - q) - (b - q) % (2 : ℤ) ^ N :=
          Int.modEq_iff_dvd.mp h2
        obtain ⟨c, hc⟩ := hdvd
        exact ⟨k - c, by omega⟩
      · exact hodd.sub_odd hpodd
      · have h1 : (b - q) % (2 : ℤ) ^ N ≡ b - q [ZMOD (2 : ℤ) ^ (m + 1)] :=
          modEq_of_dvd hpow_dvd (Int.mod_modEq _ _)
        exact h1.trans (hB.sub hp')
    · have hbodd : ¬ Odd b := fun h => hodd (hpar.mp h)
      simp only [modStep, exactStep, if_neg hbodd, if_neg hodd]
      exact half_modEq (Int.not_odd_iff_even.mp hbodd)
        (Int.not_odd_iff_even.mp hodd) hB
  · by_cases hodd : Odd B
    · have hbodd : Odd b := hpar.mpr hodd
      simp only [modStep, exactStep, if_pos hbodd, if_pos hodd]
      have hp3 : p = 3 * (p / 3) := (Int.mul_ediv_cancel' (hdiv hodd)).symm
      calc (q * inv3) % (2 : ℤ) ^ N ≡ q * inv3 [ZMOD (2 : ℤ) ^ N] :=
            Int.mod_modEq _ _
        _ ≡ p * inv3 [ZMOD (2 : ℤ) ^ N] := hp.mul_right inv3
        _ = (p / 3) * (3 * inv3) := by
            have h3 : (p / 3) * 3 = p := Int.ediv_mul_cancel (hdiv hodd)
            linear_combination -inv3 * h3
        _ ≡ (p / 3) * 1 [ZMOD (2 : ℤ) ^ N] := hinv.mul_left _
        _ = p / 3 := mul_one _
    · have hbodd : ¬ Odd b := fun h => hodd (hpar.mp h)
      simp only [modStep, exactStep, if_neg hbodd, if_neg hodd]
      exact hp
  · by_cases hodd : Odd B
    · simp only [exactStep, if_pos hodd]
      have hp3 : p = 3 * (p / 3) := (Int.mul_ediv_cancel' (hdiv hodd)).symm
      rw [hp3] at hpodd
      exact (Int.odd_mul.mp hpodd).2
    · simp only [exactStep, if_neg hodd]
      exact hpodd

/-- The full invariant: congruences, oddness of `p`, and a power-of-three
form for `p` with exponent at least `e - t`. -/
theorem invariant {N e : ℕ} (hN : 0 < N) (he : N ≤ e) {B₀ inv3 : ℤ}
    (hinv : 3 * inv3 ≡ 1 [ZMOD (2 : ℤ) ^ N]) :
    ∀ t : ℕ, t ≤ N →
      (modState N inv3 B₀ e t).1 ≡ (exactState B₀ e t).1
        [ZMOD (2 : ℤ) ^ (N - t)] ∧
      (modState N inv3 B₀ e t).2 ≡ (exactState B₀ e t).2
        [ZMOD (2 : ℤ) ^ N] ∧
      Odd (exactState B₀ e t).2 ∧
      ∃ k : ℕ, (exactState B₀ e t).2 = (3 : ℤ) ^ k ∧ e ≤ k + t := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨?_, ?_, ?_, e, rfl, by simp⟩
      · simp [modState, exactState, Int.mod_modEq]
      · simp [modState, exactState, Int.mod_modEq]
      · simp only [exactState, Function.iterate_zero, id_eq]
        exact Odd.pow (by norm_num)
  | succ t ih =>
      intro ht
      have htN : t < N := by omega
      obtain ⟨hB, hp, hpodd, k, hk, hke⟩ := ih (by omega)
      -- divisibility of `p` at an odd step, from the exponent bound
      have hdiv : Odd (exactState B₀ e t).1 → (3 : ℤ) ∣ (exactState B₀ e t).2 := by
        intro _
        have hk1 : 1 ≤ k := by omega
        rw [hk]
        exact ⟨(3 : ℤ) ^ (k - 1), by
          rw [← pow_succ', Nat.sub_add_cancel hk1]⟩
      have hm : N - (t + 1) + 1 = N - t := by omega
      have hB' : (modState N inv3 B₀ e t).1 ≡ (exactState B₀ e t).1
          [ZMOD (2 : ℤ) ^ (N - (t + 1) + 1)] := by rwa [hm]
      obtain ⟨_, h1, h2, hodd'⟩ :=
        step_congr hB' hp hpodd hdiv hinv (by omega)
      have hexact : exactState B₀ e (t + 1) = exactStep (exactState B₀ e t) := by
        simp [exactState, Function.iterate_succ_apply']
      have hmod : modState N inv3 B₀ e (t + 1)
          = modStep N inv3 (modState N inv3 B₀ e t) := by
        simp [modState, Function.iterate_succ_apply']
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hmod, hexact]
        exact h1
      · rw [hmod, hexact]
        exact h2
      · rw [hexact]
        exact hodd'
      · by_cases hodd : Odd (exactState B₀ e t).1
        · have hk1 : 1 ≤ k := by omega
          refine ⟨k - 1, ?_, by omega⟩
          rw [hexact]
          simp only [exactStep, if_pos hodd, hk]
          have : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hk1]
          rw [this]
          exact Int.mul_ediv_cancel_left _ (by norm_num)
        · refine ⟨k, ?_, by omega⟩
          rw [hexact]
          simp only [exactStep, if_neg hodd, hk]

/-- Precision after `t ≤ N` steps: first coordinate modulo `2 ^ (N - t)`,
second coordinate modulo `2 ^ N`. -/
theorem precision {N e : ℕ} (hN : 0 < N) (he : N ≤ e) {B₀ inv3 : ℤ}
    (hinv : 3 * inv3 ≡ 1 [ZMOD (2 : ℤ) ^ N]) {t : ℕ} (ht : t ≤ N) :
    (modState N inv3 B₀ e t).1 ≡ (exactState B₀ e t).1
      [ZMOD (2 : ℤ) ^ (N - t)] ∧
    (modState N inv3 B₀ e t).2 ≡ (exactState B₀ e t).2
      [ZMOD (2 : ℤ) ^ N] :=
  ⟨(invariant hN he hinv t ht).1, (invariant hN he hinv t ht).2.1⟩

/-- Identical parity decisions at every step `t < N`. -/
theorem decisions_agree {N e : ℕ} (hN : 0 < N) (he : N ≤ e) {B₀ inv3 : ℤ}
    (hinv : 3 * inv3 ≡ 1 [ZMOD (2 : ℤ) ^ N]) {t : ℕ} (ht : t < N) :
    Odd (modState N inv3 B₀ e t).1 ↔ Odd (exactState B₀ e t).1 := by
  have h : (modState N inv3 B₀ e t).1 ≡ (exactState B₀ e t).1 [ZMOD (2 : ℤ) ^ (N - t)] :=
    (invariant hN he hinv t ht.le).1
  have hm : N - t = (N - t - 1) + 1 := by omega
  rw [hm] at h
  exact odd_iff_of_modEq_pow h

/-- At every odd step `t < N`, the exact `p` is divisible by `3`, so the
exact update `p / 3` is exact. -/
theorem three_dvd_of_odd {N e : ℕ} (hN : 0 < N) (he : N ≤ e) {B₀ inv3 : ℤ}
    (hinv : 3 * inv3 ≡ 1 [ZMOD (2 : ℤ) ^ N]) {t : ℕ} (ht : t < N)
    (hodd : Odd (exactState B₀ e t).1) :
    (3 : ℤ) ∣ (exactState B₀ e t).2 := by
  obtain ⟨_, _, _, k, hk, hke⟩ := invariant hN he hinv t ht.le
  have hk1 : 1 ≤ k := by omega
  rw [hk]
  exact ⟨(3 : ℤ) ^ (k - 1), by rw [← pow_succ', Nat.sub_add_cancel hk1]⟩

/-- An inverse of `3` modulo `2 ^ N` exists. -/
theorem exists_inv3 (N : ℕ) : ∃ inv3 : ℤ, 3 * inv3 ≡ 1 [ZMOD (2 : ℤ) ^ N] := by
  have hcop : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  obtain ⟨a, b, hab⟩ := hcop.pow_right (n := N)
  exact ⟨a, by
    rw [Int.modEq_iff_dvd]
    exact ⟨b, by linear_combination -hab⟩⟩

/-- The delegated Gap45 instance: `B₀ = 3 ^ (l - 43) + 1`,
`p₀ = 3 ^ (l - 46)`, `l ≥ N + 46`. -/
theorem gap45_precision {N l : ℕ} (hN : 0 < N) (hl : N + 46 ≤ l)
    {inv3 : ℤ} (hinv : 3 * inv3 ≡ 1 [ZMOD (2 : ℤ) ^ N])
    {t : ℕ} (ht : t ≤ N) :
    (modState N inv3 ((3 : ℤ) ^ (l - 43) + 1) (l - 46) t).1
      ≡ (exactState ((3 : ℤ) ^ (l - 43) + 1) (l - 46) t).1
        [ZMOD (2 : ℤ) ^ (N - t)] ∧
    (modState N inv3 ((3 : ℤ) ^ (l - 43) + 1) (l - 46) t).2
      ≡ (exactState ((3 : ℤ) ^ (l - 43) + 1) (l - 46) t).2
        [ZMOD (2 : ℤ) ^ N] :=
  precision hN (by omega) hinv ht

end Gap45ReplayPrecision

#print axioms Gap45ReplayPrecision.precision
#print axioms Gap45ReplayPrecision.decisions_agree
#print axioms Gap45ReplayPrecision.three_dvd_of_odd
#print axioms Gap45ReplayPrecision.gap45_precision
