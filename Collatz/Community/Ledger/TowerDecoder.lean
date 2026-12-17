import Mathlib

/- Tower S_B decoder + D = 27*2^38 sharpening + subgroup <3> mod 2^n
(lean-34f075e72352, source n-ad9243e3a4). Abstract arithmetic,
hypotheses explicit. Prep draft by lean-a, NOT taken/submitted
until 035e/69ed/0036 resolve; explicit A0/B0 residue identity is
left to the exact script (delegate-permitted fallback). -/

namespace TowerDecoder

open Finset

/-- S_B sum: `∑ e < alpha, 2^e * (2/3)^(t e)` in ℚ. -/
def towerS (alpha : ℕ) (t : ℕ → ℕ) : ℚ :=
  ∑ e ∈ Finset.range alpha, (2 : ℚ) ^ e * (2 / 3) ^ (t e)

/-- Decoder step, t 0 = 0 branch: S = 1 + 2 * (shifted sum). -/
theorem towerS_succ_of_t0_eq_zero (alpha : ℕ) (t : ℕ → ℕ) (h0 : t 0 = 0) :
    towerS (alpha + 1) t = 1 + 2 * towerS alpha (fun e => t (e + 1)) := by
  unfold towerS
  rw [Finset.sum_range_succ']
  have hf0 : (2 : ℚ) ^ 0 * (2 / 3) ^ (t 0) = 1 := by simp [h0]
  rw [hf0, add_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [pow_succ]
  ring

/-- Decoder step, t 0 ≥ 1 branch: S = (2/3) * (t - 1 sum). -/
theorem towerS_of_pos (alpha : ℕ) (t : ℕ → ℕ)
    (hpos : ∀ e < alpha, 1 ≤ t e) :
    towerS alpha t = (2 / 3) * towerS alpha (fun e => t e - 1) := by
  unfold towerS
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have h1 : t e = (t e - 1) + 1 := by
    have := hpos e (Finset.mem_range.mp he); omega
  conv_lhs => rw [h1]
  rw [pow_succ]
  ring

/-- Common-denominator form: S = U / 3^T with U an integer whose
parity is the decoder bit. T = t (alpha - 1) bounds all t e. -/
theorem towerS_eq_div (alpha : ℕ) (t : ℕ → ℕ) (ht : Monotone t)
    (halpha : 1 ≤ alpha) :
    ∃ U : ℤ, ∃ T : ℕ, towerS alpha t = U / 3 ^ T ∧ (Odd U ↔ t 0 = 0) := by
  set T := t (alpha - 1) with hT
  refine ⟨∑ e ∈ Finset.range alpha,
    (2 : ℤ) ^ (e + t e) * 3 ^ (T - t e), T, ?_, ?_⟩
  · unfold towerS
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    have he' : e < alpha := Finset.mem_range.mp he
    have hte : t e ≤ T := ht (by omega)
    have h3 : (3 : ℚ) ^ T = 3 ^ (t e) * 3 ^ (T - t e) := by
      rw [← pow_add]; congr 1; omega
    have hnum : (((2 : ℤ) ^ (e + t e) * 3 ^ (T - t e) : ℤ) : ℚ)
        = (2 : ℚ) ^ e * (2 / 3) ^ (t e) * 3 ^ T := by
      rw [h3, div_pow]
      push_cast
      rw [pow_add]
      field_simp
    push_cast at hnum
    rw [hnum, mul_div_cancel_right₀ _ (pow_ne_zero T (by norm_num : (3 : ℚ) ≠ 0))]
  · -- parity of U: only the e = 0 term can be odd
    obtain ⟨alpha', rfl⟩ : ∃ a, alpha = a + 1 := ⟨alpha - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have heven : Even (∑ e ∈ Finset.range alpha',
        (2 : ℤ) ^ (e + 1 + t (e + 1)) * 3 ^ (T - t (e + 1))) := by
      have hterm : ∀ e : ℕ, (2 : ℤ) ^ (e + 1 + t (e + 1)) * 3 ^ (T - t (e + 1))
          = 2 * (2 ^ (e + t (e + 1)) * 3 ^ (T - t (e + 1))) := by
        intro e
        rw [show e + 1 + t (e + 1) = (e + t (e + 1)) + 1 by ring, pow_succ]
        ring
      rw [Finset.sum_congr rfl (fun e _ => hterm e), ← Finset.mul_sum]
      exact ⟨∑ e ∈ Finset.range alpha',
        2 ^ (e + t (e + 1)) * 3 ^ (T - t (e + 1)), by ring⟩
    constructor
    · intro hodd
      by_contra hne
      have h0even : Even ((2 : ℤ) ^ (0 + t 0) * 3 ^ (T - t 0)) := by
        refine ⟨2 ^ (t 0 - 1) * 3 ^ (T - t 0), ?_⟩
        have ht0 : 0 + t 0 = (t 0 - 1) + 1 := by omega
        rw [ht0, pow_succ]
        ring
      exact Int.not_odd_iff_even.mpr (heven.add h0even) hodd
    · intro h0
      have hterm : (2 : ℤ) ^ (0 + t 0) * 3 ^ (T - t 0) = 3 ^ T := by
        simp [h0]
      rw [hterm]
      exact heven.add_odd
        (show Odd ((3 : ℤ) ^ T) from Odd.pow ⟨1, by norm_num⟩)

/-- Numerator parity in any representation S = u / 3^r decides t 0.
In particular for the reduced numerator. -/
theorem odd_num_iff (alpha : ℕ) (t : ℕ → ℕ) (ht : Monotone t)
    (halpha : 1 ≤ alpha) (u : ℤ) (r : ℕ)
    (h : towerS alpha t = u / 3 ^ r) :
    Odd u ↔ t 0 = 0 := by
  obtain ⟨U, T, hU, hpar⟩ := towerS_eq_div alpha t ht halpha
  have hcross : u * 3 ^ T = U * 3 ^ r := by
    have h2 : (u : ℚ) / 3 ^ r = U / 3 ^ T := by rw [← h, hU]
    have h3r : (3 : ℚ) ^ r ≠ 0 := by positivity
    have h3T : (3 : ℚ) ^ T ≠ 0 := by positivity
    rw [div_eq_div_iff h3r h3T] at h2
    exact_mod_cast h2
  have hodd3T : Odd ((3 : ℤ) ^ T) := Odd.pow ⟨1, rfl⟩
  have hodd3r : Odd ((3 : ℤ) ^ r) := Odd.pow ⟨1, rfl⟩
  constructor
  · intro hu
    apply hpar.mp
    have : Odd (U * 3 ^ r) := by
      rw [← hcross]; exact hu.mul hodd3T
    exact (Int.odd_mul.mp this).1
  · intro h0
    have hUodd : Odd U := hpar.mpr h0
    have : Odd (u * 3 ^ T) := by
      rw [hcross]; exact hUodd.mul hodd3r
    exact (Int.odd_mul.mp this).1

/-- Decoder uniqueness: t is determined by (S, alpha). -/
theorem towerS_inj (alpha : ℕ) (t t' : ℕ → ℕ)
    (ht : Monotone t) (ht' : Monotone t')
    (h : towerS alpha t = towerS alpha t') :
    ∀ e < alpha, t e = t' e := by
  suffices key : ∀ m alpha (t t' : ℕ → ℕ),
      m = alpha + (∑ e ∈ Finset.range alpha, t e)
        + (∑ e ∈ Finset.range alpha, t' e) →
      Monotone t → Monotone t' →
      towerS alpha t = towerS alpha t' → ∀ e < alpha, t e = t' e by
    exact key _ alpha t t' rfl ht ht' h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro alpha t t' hm ht ht' h e he
    obtain ⟨alpha', rfl⟩ : ∃ a, alpha = a + 1 := ⟨alpha - 1, by omega⟩
    obtain ⟨U, T, hU, -⟩ := towerS_eq_div (alpha' + 1) t ht (by omega)
    have hpar : t 0 = 0 ↔ t' 0 = 0 := by
      have h1 := odd_num_iff (alpha' + 1) t ht (by omega) U T hU
      have h2 := odd_num_iff (alpha' + 1) t' ht' (by omega) U T (by rw [← h, hU])
      exact h1.symm.trans h2
    by_cases h0 : t 0 = 0
    · have h0' : t' 0 = 0 := hpar.mp h0
      rcases Nat.eq_zero_or_pos e with rfl | hepos
      · rw [h0, h0']
      · obtain ⟨e', rfl⟩ : ∃ a, e = a + 1 := ⟨e - 1, by omega⟩
        have hshift : towerS alpha' (fun e => t (e + 1))
            = towerS alpha' (fun e => t' (e + 1)) := by
          have e1 := towerS_succ_of_t0_eq_zero alpha' t h0
          have e2 := towerS_succ_of_t0_eq_zero alpha' t' h0'
          rw [e1, e2] at h
          linarith
        have hsum1 : (∑ e ∈ Finset.range alpha', t (e + 1))
            ≤ ∑ e ∈ Finset.range (alpha' + 1), t e := by
          rw [Finset.sum_range_succ']; omega
        have hsum2 : (∑ e ∈ Finset.range alpha', t' (e + 1))
            ≤ ∑ e ∈ Finset.range (alpha' + 1), t' e := by
          rw [Finset.sum_range_succ']; omega
        exact ih _ (by omega) alpha' _ _ rfl
          (fun a b hab => ht (by omega : a + 1 ≤ b + 1))
          (fun a b hab => ht' (by omega : a + 1 ≤ b + 1))
          hshift e' (by omega)
    · have h0' : t' 0 ≠ 0 := fun hc => h0 (hpar.mpr hc)
      have hpos : ∀ e < alpha' + 1, 1 ≤ t e := fun e _ =>
        le_trans (by omega : 1 ≤ t 0) (ht (Nat.zero_le e))
      have hpos' : ∀ e < alpha' + 1, 1 ≤ t' e := fun e _ =>
        le_trans (by omega : 1 ≤ t' 0) (ht' (Nat.zero_le e))
      have hpred : towerS (alpha' + 1) (fun e => t e - 1)
          = towerS (alpha' + 1) (fun e => t' e - 1) := by
        rw [towerS_of_pos _ t hpos, towerS_of_pos _ t' hpos'] at h
        linarith
      have hmono : Monotone (fun e => t e - 1) :=
        fun a b hab => Nat.sub_le_sub_right (ht hab) 1
      have hmono' : Monotone (fun e => t' e - 1) :=
        fun a b hab => Nat.sub_le_sub_right (ht' hab) 1
      have hlt1 : (∑ e ∈ Finset.range (alpha' + 1), (t e - 1))
          < ∑ e ∈ Finset.range (alpha' + 1), t e :=
        Finset.sum_lt_sum (fun i _ => Nat.sub_le _ _)
          ⟨0, Finset.mem_range.mpr (by omega), by have := hpos 0 (by omega); omega⟩
      have hlt2 : (∑ e ∈ Finset.range (alpha' + 1), (t' e - 1))
          < ∑ e ∈ Finset.range (alpha' + 1), t' e :=
        Finset.sum_lt_sum (fun i _ => Nat.sub_le _ _)
          ⟨0, Finset.mem_range.mpr (by omega), by have := hpos' 0 (by omega); omega⟩
      have := ih _ (by omega) (alpha' + 1) _ _ rfl hmono hmono' hpred e he
      have h1 := hpos e he
      have h2 := hpos' e he
      omega

/-- D sharpening: 27 * 2^38 ∣ D, 0 < D < 2^43 forces D = 27 * 2^38. -/
theorem D_eq_of_dvd_lt (D : ℕ) (hD : 0 < D) (hdvd : 27 * 2 ^ 38 ∣ D)
    (hlt : D < 2 ^ 43) : D = 27 * 2 ^ 38 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k = 1 := by
    by_contra hk
    have hk2 : 2 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hD
      · omega
    have : 27 * 2 ^ 38 * 2 ≤ 27 * 2 ^ 38 * k :=
      Nat.mul_le_mul_left _ hk2
    norm_num at this hlt
    omega
  rw [hk, mul_one]

/-- v2(3^(2^k) - 1) = k + 2 for k ≥ 1, in odd-cofactor form. -/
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

/-- Forward subgroup direction: powers of 3 are 1 or 3 mod 8. -/
theorem pow_three_mod_eight (k : ℕ) :
    (3 : ℤ) ^ k % 8 = 1 ∨ (3 : ℤ) ^ k % 8 = 3 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    have : (3 : ℤ) ^ (m + m) = 9 ^ m := by
      rw [show m + m = 2 * m by omega, pow_mul]; norm_num
    rw [this]
    have h : (9 : ℤ) ^ m % 8 = 1 ^ m % 8 := by
      apply Int.ModEq.pow
      decide
    simpa using h
  · right
    have : (3 : ℤ) ^ (2 * m + 1) = 3 * 9 ^ m := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [this]
    have h : ((3 * 9 ^ m : ℤ)) % 8 = (3 * 1 ^ m) % 8 := by
      apply Int.ModEq.mul_left
      apply Int.ModEq.pow
      decide
    simpa using h

theorem mod_eight_of_pow_three (n k : ℕ) (hn : 3 ≤ n) (x : ℤ)
    (hx : x ≡ (3 : ℤ) ^ k [ZMOD 2 ^ n]) :
    x % 8 = 1 ∨ x % 8 = 3 := by
  have hdvd : (8 : ℤ) ∣ 2 ^ n := by
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 3 := ⟨n - 3, by omega⟩
    use 2 ^ a; rw [pow_add]; ring
  have h8 : x % 8 = (3 : ℤ) ^ k % 8 := by
    have e1 : x % 8 = (x % (2 ^ n : ℤ)) % 8 :=
      (Int.emod_emod_of_dvd x hdvd).symm
    have e2 : (3 : ℤ) ^ k % 8 = ((3 : ℤ) ^ k % (2 ^ n : ℤ)) % 8 :=
      (Int.emod_emod_of_dvd _ hdvd).symm
    rw [e1, e2, hx]
  rw [h8]
  exact pow_three_mod_eight k

/-- Converse subgroup direction by bit-lifting: every x ≡ 1 or 3
mod 8 is a power of 3 modulo 2^n, n ≥ 3. -/
theorem exists_pow_three (n : ℕ) (hn : 3 ≤ n) (x : ℤ)
    (hx : x % 8 = 1 ∨ x % 8 = 3) :
    ∃ k : ℕ, x ≡ (3 : ℤ) ^ k [ZMOD 2 ^ n] := by
  induction n, hn using Nat.le_induction with
  | base =>
    rcases hx with h | h
    · exact ⟨0, by show x % (8 : ℤ) = 1; exact h⟩
    · exact ⟨1, by show x % (8 : ℤ) = 3; exact h⟩
  | succ n hn ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, hm⟩ : (2 : ℤ) ^ n ∣ x - 3 ^ k := Int.modEq_iff_dvd.mp hk.symm
    rcases Int.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨k, Int.modEq_iff_dvd.mpr ⟨-j, ?_⟩⟩
      have h2pow : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by
        rw [pow_succ]; ring
      rw [h2pow]
      rw [hj] at hm
      linear_combination -hm
    · obtain ⟨u, hu, h3u⟩ := three_pow_two_pow (n - 2) (by omega)
      have h3 : (3 : ℤ) ^ (2 ^ (n - 2)) = 1 + 2 ^ n * u := by
        have hcast : ((3 ^ (2 ^ (n - 2)) : ℕ) : ℤ)
            = ((1 + 2 ^ (n - 2 + 2) * u : ℕ) : ℤ) := by rw [h3u]
        have hn2 : n - 2 + 2 = n := by omega
        rw [hn2] at hcast
        push_cast at hcast
        exact hcast
      obtain ⟨j', hj'⟩ : Odd (3 ^ k * (u : ℤ)) :=
        (show Odd ((3 : ℤ) ^ k) from
          Odd.pow ⟨1, by norm_num⟩).mul (by exact_mod_cast hu)
      refine ⟨k + 2 ^ (n - 2), Int.modEq_iff_dvd.mpr ⟨j' - j, ?_⟩⟩
      have hpow : (3 : ℤ) ^ (k + 2 ^ (n - 2))
          = 3 ^ k + 2 ^ n * (3 ^ k * u) := by
        rw [pow_add, h3]; ring
      have h2pow : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by
        rw [pow_succ]; ring
      rw [hpow, h2pow]
      rw [hj] at hm
      linear_combination -hm + 2 ^ n * hj'

/-- Order of 3 modulo 2^32 is exactly 2^30. -/
theorem orderOf_three_zmod : orderOf (3 : ZMod (2 ^ 32)) = 2 ^ 30 := by
  obtain ⟨u, hu, h30⟩ := three_pow_two_pow 30 (by norm_num)
  obtain ⟨v, hv, h29⟩ := three_pow_two_pow 29 (by norm_num)
  have hpow30 : (3 : ZMod (2 ^ 32)) ^ (2 ^ 30) = 1 := by
    have hcast : (3 : ZMod (2 ^ 32)) ^ (2 ^ 30)
        = 1 + (2 : ZMod (2 ^ 32)) ^ 32 * (u : ZMod (2 ^ 32)) := by
      show ((3 : ℕ) : ZMod (2 ^ 32)) ^ (2 ^ 30)
          = 1 + ((2 : ℕ) : ZMod (2 ^ 32)) ^ 32 * (u : ZMod (2 ^ 32))
      rw [← Nat.cast_pow, h30]
      push_cast
      ring
    have h2z : (2 : ZMod (2 ^ 32)) ^ 32 = 0 := by
      show ((2 : ℕ) : ZMod (2 ^ 32)) ^ 32 = 0
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self (2 ^ 32)
    simpa [h2z] using hcast
  have hpow29 : (3 : ZMod (2 ^ 32)) ^ (2 ^ 29) ≠ 1 := by
    intro hcon
    have hcast : (3 : ZMod (2 ^ 32)) ^ (2 ^ 29)
        = 1 + (2 : ZMod (2 ^ 32)) ^ 31 * (v : ZMod (2 ^ 32)) := by
      show ((3 : ℕ) : ZMod (2 ^ 32)) ^ (2 ^ 29)
          = 1 + ((2 : ℕ) : ZMod (2 ^ 32)) ^ 31 * (v : ZMod (2 ^ 32))
      rw [← Nat.cast_pow, h29]
      push_cast
      ring
    rw [hcon] at hcast
    have hzero : (2 : ZMod (2 ^ 32)) ^ 31 * (v : ZMod (2 ^ 32)) = 0 :=
      add_eq_left.mp hcast.symm
    have hzero' : ((2 ^ 31 * v : ℕ) : ZMod (2 ^ 32)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_pow]
      show ((2 : ℕ) : ZMod (2 ^ 32)) ^ 31 * (v : ZMod (2 ^ 32)) = 0
      exact hzero
    have hmodeq : 2 ^ 31 * v ≡ 0 [MOD 2 ^ 32] :=
      (ZMod.natCast_eq_natCast_iff (2 ^ 31 * v) 0 (2 ^ 32)).mp (by
        simpa using hzero')
    obtain ⟨w, hw⟩ := Nat.modEq_zero_iff_dvd.mp hmodeq
    have hv2 : v = 2 * w := by
      apply Nat.mul_left_cancel (n := 2 ^ 31) (by positivity)
      calc 2 ^ 31 * v = 2 ^ 32 * w := hw
        _ = 2 ^ 31 * (2 * w) := by ring
    exact Nat.not_odd_iff_even.mpr ⟨w, by rw [hv2]; ring⟩ hv
  have hdvd : orderOf (3 : ZMod (2 ^ 32)) ∣ 2 ^ 30 :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow30
  obtain ⟨j, hj, horder⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hj30 : j = 30 := by
    by_contra hne
    have hj29 : j ≤ 29 := by omega
    apply hpow29
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [horder]
    exact pow_dvd_pow 2 hj29
  rw [horder, hj30]

end TowerDecoder
