import Mathlib

/-!
# Lockstep stay law (even-stay.md, Lemma 1 and the 2-adic valuation of 3^J − 1)

* `padicValInt_three_pow_sub_one_even`: v₂(3^J − 1) = v₂(J) + 2 for even J ≠ 0;
  `padicValInt_three_pow_sub_one_odd`: v₂(3^J − 1) = 1 for odd J.
* `two_mul_T_sub`: when x, y have the same parity b, 2·(T y − T x) = 3^b·(y − x).
* `agree_iff`: the parities of Tˢx and Tˢy agree for all s < k iff 2^k ∣ y − x.
* `hold_exact`: so for y ≠ x they agree for exactly v₂(y − x) steps.
* `diff_iterate`: during a hold, 2^s·(Tˢy − Tˢx) = 3^{#odd steps}·(y − x).
* `pair_*`: the lockstep pair x′ = 3^J x + q, D = (3^J − 1)x + q.
-/

namespace CollatzConjecture.LockstepStay

/-- The Collatz/Terras map on ℤ: `x/2` for even `x`, `(3x+1)/2` for odd `x`. -/
def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The multiplier `3^b` of one step, `b = x mod 2`. -/
def mult (x : ℤ) : ℤ := if x % 2 = 0 then 1 else 3

/-- The parities of the two orbits agree for the first `k` steps. -/
def Agree (k : ℕ) (x y : ℤ) : Prop := ∀ s < k, T^[s] x % 2 = T^[s] y % 2

/-- Number of odd steps among the first `s` steps of the orbit of `x`. -/
def oddCount : ℕ → ℤ → ℕ
  | 0, _ => 0
  | s + 1, x => (if x % 2 = 0 then 0 else 1) + oddCount s (T x)

/-! ## (a) the valuation of 3^J − 1 -/

theorem three_pow_sub_one_cast (J : ℕ) : ((3 : ℤ) ^ J - 1) = ((3 ^ J - 1 : ℕ) : ℤ) := by
  have : 1 ≤ 3 ^ J := Nat.one_le_pow _ _ (by norm_num)
  push_cast [this]; ring

theorem padicValInt_three_pow_sub_one_even {J : ℕ} (hJ : J ≠ 0) (he : Even J) :
    padicValInt 2 ((3 : ℤ) ^ J - 1) = multiplicity 2 J + 2 := by
  have h := Nat.multiplicity_pow_two_sub_one (x := 3) (n := J) (by norm_num) (by norm_num) hJ he
  have h4 : multiplicity 2 (3 + 1) = 2 := by
    rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num]
    exact multiplicity_pow_self_of_prime Nat.prime_two.prime 2
  have h2 : multiplicity 2 (3 - 1) = 1 := by
    rw [show (3 - 1 : ℕ) = 2 ^ 1 by norm_num]
    exact multiplicity_pow_self_of_prime Nat.prime_two.prime 1
  rw [h4, h2] at h
  rw [three_pow_sub_one_cast, padicValInt, Int.natAbs_natCast]
  omega

theorem padicValInt_three_pow_sub_one_odd {J : ℕ} (ho : Odd J) :
    padicValInt 2 ((3 : ℤ) ^ J - 1) = 1 := by
  obtain ⟨m, rfl⟩ := ho
  have hmod : (3 : ℤ) ^ (2 * m + 1) - 1 ≡ 2 [ZMOD 4] := by
    have h9 : (9 : ℤ) ≡ 1 [ZMOD 4] := by decide
    have := (h9.pow m).mul_right 3
    rw [pow_succ, pow_mul]; norm_num at this ⊢
    exact this.sub_right 1
  have hne : (3 : ℤ) ^ (2 * m + 1) - 1 ≠ 0 := by
    intro h; rw [h] at hmod; exact absurd hmod (by decide)
  have h1 : (2 : ℤ) ^ 1 ∣ (3 : ℤ) ^ (2 * m + 1) - 1 := by
    have := (Int.ModEq.dvd hmod.symm); rw [pow_one]
    have h2 : (2 : ℤ) ∣ 4 := by norm_num
    obtain ⟨c, hc⟩ := h2.trans this
    exact ⟨c + 1, by linarith⟩
  have h2 : ¬ (2 : ℤ) ^ 2 ∣ (3 : ℤ) ^ (2 * m + 1) - 1 := by
    intro h
    have hm := hmod
    unfold Int.ModEq at hm
    norm_num at h
    omega
  have := (padicValInt_dvd_iff (p := 2) 1 ((3 : ℤ) ^ (2 * m + 1) - 1)).1 (by exact_mod_cast h1)
  rcases this with h0 | this
  · exact absurd h0 hne
  have h3 : ¬ (2 ≤ padicValInt 2 ((3 : ℤ) ^ (2 * m + 1) - 1)) := by
    intro h; exact h2 (by exact_mod_cast (padicValInt_dvd_iff (p := 2) 2 _).2 (Or.inr h))
  omega

/-- For even `J ≠ 0`: `2^n ∣ 3^J − 1 ↔ n ≤ v₂(J) + 2`. -/
theorem two_pow_dvd_three_pow_sub_one_iff {J : ℕ} (hJ : J ≠ 0) (he : Even J) (n : ℕ) :
    (2 : ℤ) ^ n ∣ 3 ^ J - 1 ↔ n ≤ multiplicity 2 J + 2 := by
  have hne : (3 : ℤ) ^ J - 1 ≠ 0 := by
    have : (1 : ℤ) < 3 ^ J := one_lt_pow₀ (by norm_num) hJ
    linarith
  rw [← padicValInt_three_pow_sub_one_even hJ he,
    show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, padicValInt_dvd_iff]
  simp [hne]

/-! ## (b) one lockstep step -/

theorem sameParity_iff (x y : ℤ) : x % 2 = y % 2 ↔ (2 : ℤ) ∣ y - x :=
  ⟨fun h => Int.ModEq.dvd h, fun h => Int.modEq_of_dvd h⟩

theorem two_mul_T (x : ℤ) : 2 * T x = mult x * x + (if x % 2 = 0 then 0 else 1) := by
  unfold T mult
  split_ifs with h
  · omega
  · omega

/-- **Lockstep step.** If `x` and `y` have the same parity, then
`2·(T y − T x) = 3^b·(y − x)` with `3^b = mult x`. -/
theorem two_mul_T_sub {x y : ℤ} (h : x % 2 = y % 2) :
    2 * (T y - T x) = mult x * (y - x) := by
  have hx := two_mul_T x; have hy := two_mul_T y
  unfold mult at *; rw [h] at hx ⊢; split_ifs at hx hy ⊢ <;> linarith

theorem mult_eq_three_pow (x : ℤ) : mult x = 3 ^ (if x % 2 = 0 then 0 else 1) := by
  unfold mult; split_ifs <;> norm_num

/-! ## (c) the hold length is the 2-adic valuation of the difference -/

theorem agree_succ (k : ℕ) (x y : ℤ) :
    Agree (k + 1) x y ↔ x % 2 = y % 2 ∧ Agree k (T x) (T y) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun s hs => ?_⟩
    have := h (s + 1) (by omega)
    simpa only [Function.iterate_succ_apply] using this
  · rintro ⟨h0, h⟩ s hs
    rcases s with _ | s
    · simpa using h0
    · simpa only [Function.iterate_succ_apply] using h s (by omega)

theorem isCoprime_two_pow_mult (k : ℕ) (x : ℤ) : IsCoprime ((2 : ℤ) ^ k) (mult x) := by
  apply IsCoprime.pow_left
  unfold mult; split_ifs
  · exact isCoprime_one_right
  · exact Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)

/-- **Agreement = 2-adic congruence.** The parities of the orbits of `x` and `y`
agree for the first `k` steps iff `x ≡ y (mod 2^k)`. -/
theorem agree_iff (k : ℕ) (x y : ℤ) : Agree k x y ↔ (2 : ℤ) ^ k ∣ y - x := by
  induction k generalizing x y with
  | zero => simp [Agree]
  | succ k ih =>
    rw [agree_succ, ih]
    constructor
    · rintro ⟨h0, hk⟩
      have hst := two_mul_T_sub h0
      have : (2 : ℤ) ^ (k + 1) ∣ mult x * (y - x) := by
        rw [← hst, pow_succ, mul_comm]; exact mul_dvd_mul_left 2 hk
      exact (isCoprime_two_pow_mult (k + 1) x).dvd_of_dvd_mul_left this
    · intro hk
      have h2 : (2 : ℤ) ∣ y - x := (dvd_pow_self 2 (by omega)).trans hk
      have h0 := (sameParity_iff x y).2 h2
      refine ⟨h0, ?_⟩
      have hst := two_mul_T_sub h0
      have : (2 : ℤ) ^ k * 2 ∣ 2 * (T y - T x) := by
        rw [hst, ← pow_succ]; exact dvd_mul_of_dvd_right hk _
      rw [mul_comm] at this
      exact (mul_dvd_mul_iff_left (by norm_num)).1 this

/-- For `y ≠ x`, agreement for `k` steps iff `k ≤ v₂(y − x)`. -/
theorem agree_iff_le {x y : ℤ} (h : y ≠ x) (k : ℕ) :
    Agree k x y ↔ k ≤ padicValInt 2 (y - x) := by
  rw [agree_iff, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, padicValInt_dvd_iff]
  simp [sub_ne_zero.2 h]

/-- **Exact hold.** For `y ≠ x` the parities agree for exactly `v₂(y − x)` steps:
they agree at every step `s < v₂(y − x)` and differ at step `v₂(y − x)`. -/
theorem hold_exact {x y : ℤ} (h : y ≠ x) :
    Agree (padicValInt 2 (y - x)) x y ∧
      T^[padicValInt 2 (y - x)] x % 2 ≠ T^[padicValInt 2 (y - x)] y % 2 := by
  refine ⟨(agree_iff_le h _).2 le_rfl, fun he => ?_⟩
  have : Agree (padicValInt 2 (y - x) + 1) x y := by
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · exact (agree_iff_le h _).2 le_rfl s hs
    · exact he
  have := (agree_iff_le h _).1 this
  omega

/-- If the orbits never split, `x = y`. -/
theorem eq_of_agree_all {x y : ℤ} (h : ∀ k, Agree k x y) : y = x := by
  by_contra hne
  have := (agree_iff_le hne _).1 (h (padicValInt 2 (y - x) + 1))
  omega

/-- **Difference during a hold.** While the parities agree,
`2^s·(Tˢy − Tˢx) = 3^{(number of odd steps)}·(y − x)`. -/
theorem diff_iterate (s : ℕ) {x y : ℤ} (h : Agree s x y) :
    2 ^ s * (T^[s] y - T^[s] x) = 3 ^ oddCount s x * (y - x) := by
  induction s generalizing x y with
  | zero => simp [oddCount]
  | succ s ih =>
    rw [agree_succ] at h
    have hs := ih h.2
    have hst := two_mul_T_sub h.1
    simp only [Function.iterate_succ_apply, oddCount, pow_succ, pow_add]
    rw [mult_eq_three_pow] at hst
    calc 2 ^ s * 2 * (T^[s] (T y) - T^[s] (T x))
        = 2 * (2 ^ s * (T^[s] (T y) - T^[s] (T x))) := by ring
      _ = 2 * (3 ^ oddCount s (T x) * (T y - T x)) := by rw [hs]
      _ = 3 ^ oddCount s (T x) * (2 * (T y - T x)) := by ring
      _ = _ := by rw [hst]; ring

/-! ## the lockstep pair x′ = 3^J·x + q -/

theorem pair_diff (J : ℕ) (x q : ℤ) : (3 ^ J * x + q) - x = (3 ^ J - 1) * x + q := by ring

/-- **Exact stay law (Lemma 1 of even-stay.md).** For `x′ = 3^J x + q ≠ x`, the
parities of the two orbits agree for exactly `v₂((3^J − 1)x + q)` steps. -/
theorem pair_hold_exact (J : ℕ) {x q : ℤ} (h : (3 ^ J - 1) * x + q ≠ 0) :
    Agree (padicValInt 2 ((3 ^ J - 1) * x + q)) x (3 ^ J * x + q) ∧
      T^[padicValInt 2 ((3 ^ J - 1) * x + q)] x % 2 ≠
        T^[padicValInt 2 ((3 ^ J - 1) * x + q)] (3 ^ J * x + q) % 2 := by
  have hne : 3 ^ J * x + q ≠ x := by
    intro he; apply h; rw [← pair_diff, he, sub_self]
  simpa only [pair_diff] using hold_exact hne

/-- **Deterministic phase.** If `2^w ∥ q` and `2^{w+1} ∣ 3^J − 1`, the hold is exactly `w`
(whatever `x` is). -/
theorem pair_hold_of_lt (J w : ℕ) (x q : ℤ) (hq : (2 : ℤ) ^ w ∣ q) (hq' : ¬ (2 : ℤ) ^ (w + 1) ∣ q)
    (hJ : (2 : ℤ) ^ (w + 1) ∣ 3 ^ J - 1) :
    padicValInt 2 ((3 ^ J - 1) * x + q) = w := by
  have hD1 : (2 : ℤ) ^ w ∣ (3 ^ J - 1) * x + q :=
    dvd_add (((pow_dvd_pow 2 (by omega)).trans hJ).mul_right x) hq
  have hD2 : ¬ (2 : ℤ) ^ (w + 1) ∣ (3 ^ J - 1) * x + q := by
    intro hd; apply hq'
    have := dvd_sub hd (hJ.mul_right x); simpa using this
  have hne : (3 ^ J - 1) * x + q ≠ 0 := by rintro h0; exact hD2 (h0 ▸ dvd_zero _)
  have e2 : ((2 : ℤ)) = ((2 : ℕ) : ℤ) := by norm_num
  rw [e2, padicValInt_dvd_iff] at hD1 hD2
  simp only [hne, false_or, not_le] at hD1 hD2
  omega

/-- **Random phase starts.** If `2^v ∣ q` and `2^v ∣ 3^J − 1`, the hold is at least `v`. -/
theorem pair_agree_of_dvd (J v : ℕ) (x q : ℤ) (hq : (2 : ℤ) ^ v ∣ q)
    (hJ : (2 : ℤ) ^ v ∣ 3 ^ J - 1) : Agree v x (3 ^ J * x + q) := by
  rw [agree_iff, pair_diff]; exact dvd_add (hJ.mul_right x) hq

/-- During a pair hold, the difference evolves as `D ↦ 3^b·D/2`. -/
theorem pair_diff_iterate (J s : ℕ) {x q : ℤ} (h : Agree s x (3 ^ J * x + q)) :
    2 ^ s * (T^[s] (3 ^ J * x + q) - T^[s] x) = 3 ^ oddCount s x * ((3 ^ J - 1) * x + q) := by
  rw [diff_iterate s h, pair_diff]

end CollatzConjecture.LockstepStay

open CollatzConjecture.LockstepStay in
#print axioms hold_exact
open CollatzConjecture.LockstepStay in
#print axioms pair_hold_exact
open CollatzConjecture.LockstepStay in
#print axioms padicValInt_three_pow_sub_one_even
open CollatzConjecture.LockstepStay in
#print axioms padicValInt_three_pow_sub_one_odd
open CollatzConjecture.LockstepStay in
#print axioms pair_hold_of_lt
open CollatzConjecture.LockstepStay in
#print axioms pair_diff_iterate
open CollatzConjecture.LockstepStay in
#print axioms two_pow_dvd_three_pow_sub_one_iff
open CollatzConjecture.LockstepStay in
#print axioms eq_of_agree_all
open CollatzConjecture.LockstepStay in
#print axioms pair_agree_of_dvd
