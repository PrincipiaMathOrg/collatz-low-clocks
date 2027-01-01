import Mathlib

/- Tower extension/truncation nesting + maximal distinctness core
(lean-6bcbe9050281, source n-3c899fbbab). Prep draft by lean-a,
NOT taken/submitted until 34f0/7a68 resolve. Abstract sums with
explicit hypotheses; census counts (8677820) are paper/exact, not
claimed here. -/

namespace TowerNesting

/-- S_B sum: sum_{e<alpha} 2^e (2/3)^(t e) in Q. -/
def towerS (alpha : ℕ) (t : ℕ → ℕ) : ℚ :=
  ∑ e ∈ Finset.range alpha, (2 : ℚ) ^ e * (2 / 3) ^ (t e)

/-- LHS sum: sum_{j<K} (2^j/4) (2/3)^(tau (j+1)) in Q. -/
def lhsSum (K : ℕ) (tau : ℕ → ℕ) : ℚ :=
  ∑ j ∈ Finset.range K, ((2 : ℚ) ^ j / 4) * (2 / 3) ^ (tau (j + 1))

/-- Extend a sequence at index n with value u, constant tail. -/
def ext (f : ℕ → ℕ) (n u : ℕ) : ℕ → ℕ :=
  fun e => if e < n then f e else u

theorem ext_of_lt {f : ℕ → ℕ} {n u e : ℕ} (h : e < n) :
    ext f n u e = f e := if_pos h

theorem ext_self (f : ℕ → ℕ) (n u : ℕ) : ext f n u n = u :=
  if_neg (lt_irrefl n)

theorem ext_monotone {f : ℕ → ℕ} {n u : ℕ} (hf : Monotone f)
    (hu : ∀ e < n, f e ≤ u) : Monotone (ext f n u) := by
  intro a b hab
  by_cases hb : b < n
  · rw [ext_of_lt (lt_of_le_of_lt hab hb), ext_of_lt hb]
    exact hf hab
  · have hbu : ext f n u b = u := if_neg hb
    rw [hbu]
    by_cases ha : a < n
    · rw [ext_of_lt ha]; exact hu a ha
    · have hau : ext f n u a = u := if_neg ha
      rw [hau]

/-- Increment identity: S_B increment at alpha equals
3^15 times the LHS increment at K = alpha - 13. -/
theorem increment_eq {alpha u : ℕ} (halpha : 13 ≤ alpha) :
    (2 : ℚ) ^ alpha * (2 / 3) ^ u
      = 3 ^ 15 * (((2 : ℚ) ^ (alpha - 13) / 4) * (2 / 3) ^ (u + 15)) := by
  have h1 : alpha = (alpha - 13) + 13 := by omega
  rw [div_pow, div_pow, pow_add (2 : ℚ) u 15]
  conv_lhs => rw [h1, pow_add]
  field_simp
  ring

theorem towerS_extend (alpha : ℕ) (t : ℕ → ℕ) (u : ℕ) :
    towerS (alpha + 1) (ext t alpha u)
      = towerS alpha t + (2 : ℚ) ^ alpha * (2 / 3) ^ u := by
  unfold towerS
  rw [Finset.sum_range_succ, ext_self]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [ext_of_lt (Finset.mem_range.mp he)]

theorem lhsSum_extend (K : ℕ) (tau : ℕ → ℕ) (v : ℕ) :
    lhsSum (K + 1) (ext tau (K + 1) v)
      = lhsSum K tau + ((2 : ℚ) ^ K / 4) * (2 / 3) ^ v := by
  unfold lhsSum
  rw [Finset.sum_range_succ]
  have hlast : ext tau (K + 1) v (K + 1) = v := ext_self tau (K + 1) v
  rw [hlast]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjK : j < K := Finset.mem_range.mp hj
  rw [ext_of_lt (by omega : j + 1 < K + 1)]

/-- Extension preserves the tau equation S_B = 6 + 3^15 (LHS - 1)
when K = alpha - 13 and the new tau value is u + 15. -/
theorem extension_preserves {alpha K u : ℕ} (halpha : 13 ≤ alpha)
    (hK : K = alpha - 13) (t tau : ℕ → ℕ)
    (h : towerS alpha t = 6 + 3 ^ 15 * (lhsSum K tau - 1)) :
    towerS (alpha + 1) (ext t alpha u)
      = 6 + 3 ^ 15 * (lhsSum (K + 1) (ext tau (K + 1) (u + 15)) - 1) := by
  rw [towerS_extend, lhsSum_extend, h, hK, increment_eq halpha]
  ring

/-- Truncation criterion: the increments match iff the last tau
value is exactly u + 15, where u is the last t value. -/
theorem increment_eq_iff {alpha u v : ℕ} (halpha : 13 ≤ alpha) :
    (2 : ℚ) ^ alpha * (2 / 3) ^ u
        = 3 ^ 15 * (((2 : ℚ) ^ (alpha - 13) / 4) * (2 / 3) ^ v)
      ↔ v = u + 15 := by
  constructor
  · intro h
    have hC : (3 : ℚ) ^ 15 * ((2 : ℚ) ^ (alpha - 13) / 4) ≠ 0 := by
      positivity
    have hpow : (2 / 3 : ℚ) ^ v = (2 / 3) ^ (u + 15) := by
      apply mul_left_cancel₀ hC
      have he := h.symm.trans (increment_eq halpha)
      calc (3 : ℚ) ^ 15 * ((2 : ℚ) ^ (alpha - 13) / 4) * (2 / 3) ^ v
          = 3 ^ 15 * (((2 : ℚ) ^ (alpha - 13) / 4) * (2 / 3) ^ v) := by ring
        _ = 3 ^ 15 * (((2 : ℚ) ^ (alpha - 13) / 4) * (2 / 3) ^ (u + 15)) := he
        _ = (3 : ℚ) ^ 15 * ((2 : ℚ) ^ (alpha - 13) / 4) * (2 / 3) ^ (u + 15) := by
            ring
    have key : ∀ {v w : ℕ}, v < w → (2 / 3 : ℚ) ^ w < (2 / 3) ^ v := by
      intro v w hvw
      obtain ⟨d, rfl⟩ : ∃ d, w = v + (d + 1) := ⟨w - v - 1, by omega⟩
      rw [pow_add]
      have h1 : (2 / 3 : ℚ) ^ (d + 1) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hpos : (0 : ℚ) < (2 / 3) ^ v := by positivity
      calc (2 / 3 : ℚ) ^ v * (2 / 3) ^ (d + 1)
          < (2 / 3) ^ v * 1 := mul_lt_mul_of_pos_left h1 hpos
        _ = (2 / 3) ^ v := mul_one _
    rcases lt_trichotomy v (u + 15) with hlt | heq | hgt
    · have hlt' := key hlt
      rw [hpow] at hlt'
      exact absurd hlt' (lt_irrefl _)
    · exact heq
    · have hgt' := key hgt
      rw [hpow] at hgt'
      exact absurd hgt' (lt_irrefl _)
  · intro h
    rw [h]
    exact increment_eq halpha

/-- v2(3^(2^k) - 1) = k + 2 for k >= 1, odd-cofactor form
(same lemma as TowerDecoder.three_pow_two_pow, reproved here so
this file is standalone). -/
theorem three_pow_two_pow (k : ℕ) (hk : 1 ≤ k) :
    ∃ u : ℕ, Odd u ∧ 3 ^ (2 ^ k) = 1 + 2 ^ (k + 2) * u := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1, ⟨0, rfl⟩, by norm_num⟩
  | succ k hk ih =>
    obtain ⟨u, hu, h3⟩ := ih
    refine ⟨u + 2 ^ (k + 1) * u ^ 2, ?_, ?_⟩
    · exact hu.add_even ⟨2 ^ k * u ^ 2, by ring⟩
    · have hpow : (3 : ℕ) ^ (2 ^ (k + 1)) = (3 ^ (2 ^ k)) ^ 2 := by
        rw [← pow_mul]; congr 1
      rw [hpow, h3]
      have h2 : (2 : ℕ) ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
        rw [pow_succ]; ring
      rw [h2]
      ring

/-- Order of 3 modulo 2^(n+2) is exactly 2^n, n >= 1.
Maximal case n = 36: ord_{2^38}(3) = 2^36. -/
theorem orderOf_three_zmod (n : ℕ) (hn : 2 ≤ n) :
    orderOf (3 : ZMod (2 ^ (n + 2))) = 2 ^ n := by
  obtain ⟨u, hu, htop⟩ := three_pow_two_pow n (by omega)
  have hpow_top : (3 : ZMod (2 ^ (n + 2))) ^ (2 ^ n) = 1 := by
    have hcast : (3 : ZMod (2 ^ (n + 2))) ^ (2 ^ n)
        = 1 + (2 : ZMod (2 ^ (n + 2))) ^ (n + 2)
            * (u : ZMod (2 ^ (n + 2))) := by
      show ((3 : ℕ) : ZMod (2 ^ (n + 2))) ^ (2 ^ n)
          = 1 + ((2 : ℕ) : ZMod (2 ^ (n + 2))) ^ (n + 2)
              * (u : ZMod (2 ^ (n + 2)))
      rw [← Nat.cast_pow, htop]
      push_cast
      ring
    have h2z : (2 : ZMod (2 ^ (n + 2))) ^ (n + 2) = 0 := by
      show ((2 : ℕ) : ZMod (2 ^ (n + 2))) ^ (n + 2) = 0
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self (2 ^ (n + 2))
    simpa [h2z] using hcast
  have hpow_pred : (3 : ZMod (2 ^ (n + 2))) ^ (2 ^ (n - 1)) ≠ 1 := by
    obtain ⟨v, hv, hprev⟩ := three_pow_two_pow (n - 1) (by omega)
    intro hcon
    have hcast : (3 : ZMod (2 ^ (n + 2))) ^ (2 ^ (n - 1))
        = 1 + (2 : ZMod (2 ^ (n + 2))) ^ (n + 1)
            * (v : ZMod (2 ^ (n + 2))) := by
      show ((3 : ℕ) : ZMod (2 ^ (n + 2))) ^ (2 ^ (n - 1))
          = 1 + ((2 : ℕ) : ZMod (2 ^ (n + 2))) ^ (n + 1)
              * (v : ZMod (2 ^ (n + 2)))
      rw [← Nat.cast_pow, hprev]
      have hexp : n - 1 + 2 = n + 1 := by omega
      rw [hexp]
      push_cast
      ring
    rw [hcon] at hcast
    have hzero : (2 : ZMod (2 ^ (n + 2))) ^ (n + 1)
        * (v : ZMod (2 ^ (n + 2))) = 0 :=
      add_eq_left.mp hcast.symm
    have hzero' : ((2 ^ (n + 1) * v : ℕ) : ZMod (2 ^ (n + 2))) = 0 := by
      rw [Nat.cast_mul, Nat.cast_pow]
      show ((2 : ℕ) : ZMod (2 ^ (n + 2))) ^ (n + 1)
          * (v : ZMod (2 ^ (n + 2))) = 0
      exact hzero
    have hmodeq : 2 ^ (n + 1) * v ≡ 0 [MOD 2 ^ (n + 2)] :=
      (ZMod.natCast_eq_natCast_iff (2 ^ (n + 1) * v) 0 (2 ^ (n + 2))).mp (by
        simpa using hzero')
    obtain ⟨w, hw⟩ := Nat.modEq_zero_iff_dvd.mp hmodeq
    have hv2 : v = 2 * w := by
      apply Nat.mul_left_cancel (n := 2 ^ (n + 1)) (by positivity)
      calc 2 ^ (n + 1) * v = 2 ^ (n + 2) * w := hw
        _ = 2 ^ (n + 1) * (2 * w) := by
          rw [pow_succ]; ring
    exact Nat.not_odd_iff_even.mpr ⟨w, by rw [hv2]; ring⟩ hv
  have hdvd : orderOf (3 : ZMod (2 ^ (n + 2))) ∣ 2 ^ n :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow_top
  obtain ⟨j, hj, horder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hj_eq : j = n := by
    by_contra hne
    have hj_le : j ≤ n - 1 := by omega
    apply hpow_pred
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [horder]
    exact pow_dvd_pow 2 hj_le
  rw [horder, hj_eq]

/-- Discrete log injectivity at maximal level: m, m' < 2^36 with
3^m = 3^m' in ZMod (2^38) give m = m'. -/
theorem discrete_log_injective {m m' : ℕ}
    (hm : m < 2 ^ 36) (hm' : m' < 2 ^ 36)
    (h : (3 : ZMod (2 ^ 38)) ^ m = (3 : ZMod (2 ^ 38)) ^ m') :
    m = m' := by
  have horder : orderOf (3 : ZMod (2 ^ 38)) = 2 ^ 36 :=
    orderOf_three_zmod 36 (by norm_num)
  have hmodeq : m ≡ m' [MOD 2 ^ 36] := by
    set u : (ZMod (2 ^ 38))ˣ :=
      ZMod.unitOfCoprime 3 (Nat.Coprime.pow_right 38 (by decide)) with hu_def
    have hu : (u : ZMod (2 ^ 38)) = 3 := ZMod.coe_unitOfCoprime 3 _
    have h' : u ^ m = u ^ m' := by
      apply Units.val_injective
      push_cast [hu]
      exact h
    have h1 := (pow_eq_pow_iff_modEq).mp h'
    have hord_u : orderOf u = 2 ^ 36 := by
      rw [← orderOf_units, hu]
      exact horder
    rw [hord_u] at h1
    exact h1
  exact Nat.ModEq.eq_of_lt_of_lt hmodeq hm hm'

/-- Affine R-map injectivity: x |-> (x + 7) / c is injective
for a unit u (in the application u represents
c = 9 * (A0 + 1) in ZMod (2^38), A0 even, a unit). -/
theorem affine_injective {N : ℕ} (u : (ZMod N)ˣ) :
    Function.Injective (fun x : ZMod N => (x + 7) * (↑u⁻¹ : ZMod N)) := by
  intro x y h
  have h2 := congrArg (· * (u : ZMod N)) h
  simp only [mul_assoc, Units.inv_mul, mul_one] at h2
  exact add_right_cancel h2

end TowerNesting
