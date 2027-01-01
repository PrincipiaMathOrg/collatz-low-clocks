import Mathlib
import Collatz.Community.Ledger.TwoLevelGcdCore

/-!
# L-level cycles with `gcd(S, K) > 1`: the dyadic crossing

Paper proof: n-dd7be756f8 §1 (Lemma 1, Lemma 2, Theorem A), task by @mali. This generalizes
@svenullrich's `TwoLevelGcdCycle.no_gcd_cycle` (levels `h ≤ 2`) to any number of levels; the
shift-sum argument is theirs (`TwoLevelGcdCore.shift_sum`). @tcejvan19's
`LevelGcdCrossingCore` landed the final crossing-vs-shift-bound step and the gcd shift arithmetic.

* `exists_dyadic_crossing`: if `K ∣ P S` and `K ∤ P`, an `L`-level cycle (no bound on `h`) has an
  index `i` with `h i + 3 ≤ h (i + P)` and `x (i + P) = 2^δ x i + r`, `3 r + 1 < 2^δ`,
  `δ = h (i + P) - h i`.
* `no_cycle_of_shift_le_two`: hence no such cycle with `h (i + P) ≤ h i + 2` for all `i`.
* `no_gcd_cycle_shift`: with `P = K / gcd(S, K)`, no cycle with `gcd(S, K) > 1` and
  `h (i + K / gcd(S, K)) ≤ h i + 2` for all `i`.

Proof: with `M ≥ h`, `Y i = 2^(M - h i) x i` satisfies `2^(b i) Y (i+1) = 3 Y i + 2^(M - h i)`,
where the template gap `b` has period `P`. `J i = Y (i+P) - Y i` is never `0`, sums to `0` over a
period, and so changes sign from `+` to `-` at some `i`; the recursion there gives the crossing.

This does **not** prove `noNontrivialCycle`: cycles with `gcd(S, K) > 1` whose levels jump by
`3` or more across the shift `K / gcd(S, K)` remain (n-dd7be756f8: the `3x+13` cycle through 131
shows the crossing configuration occurs for related maps).
-/

namespace CollatzConjecture.LevelGcdCrossing

open Finset

theorem periodic_add {α : Type*} {K : ℕ} {f : ℕ → α} (hf : ∀ i, f (i + K) = f i) :
    ∀ n i, f (i + K * n) = f i
  | 0, i => by simp
  | n + 1, i => by
    rw [show i + K * (n + 1) = (i + K * n) + K by ring, hf, periodic_add hf n i]

theorem bounded_of_periodic {K : ℕ} (hK : 0 < K) {f : ℕ → ℕ} (hf : ∀ i, f (i + K) = f i) :
    ∃ M, ∀ i, f i ≤ M := by
  refine ⟨(range K).sup f, fun i => ?_⟩
  have h := periodic_add hf (i / K) (i % K)
  rw [Nat.mod_add_div] at h
  rw [h]
  exact Finset.le_sup (mem_range.mpr (Nat.mod_lt _ hK))

theorem odd_eq_of_pow_mul {a c x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : 2 ^ a * x = 2 ^ c * y) : x = y := by
  rcases le_total a c with hac | hca
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
    rw [pow_add, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rcases d with _ | d
    · simpa using h2
    · have h3 : x = 2 * (2 ^ d * y) := by rw [h2, pow_succ]; ring
      generalize 2 ^ d * y = t at h3
      omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hca
    rw [pow_add, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rcases d with _ | d
    · simpa using h2
    · have h3 : y = 2 * (2 ^ d * x) := by rw [← h2, pow_succ]; ring
      generalize 2 ^ d * x = t at h3
      omega

/-- **Dyadic crossing** (n-dd7be756f8, Theorem A). -/
theorem exists_dyadic_crossing {K S P : ℕ} (hK : 0 < K) (hPS : K ∣ P * S) (hPK : ¬ K ∣ P)
    {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    ∃ i r, h i + 3 ≤ h (i + P) ∧ x (i + P) = 2 ^ (h (i + P) - h i) * x i + r ∧
      3 * r + 1 < 2 ^ (h (i + P) - h i) := by
  obtain ⟨M, hM⟩ := bounded_of_periodic hK hhp
  obtain ⟨q, hq⟩ := hPS
  have shiftS : ∀ i, (i + P) * S / K = i * S / K + q := by
    intro i
    have : (i + P) * S = i * S + K * q := by rw [add_mul, hq]
    rw [this, Nat.add_mul_div_left _ _ hK]
  set b : ℕ → ℕ := fun i => (i + 1) * S / K - i * S / K with hbdef
  have hb : ∀ i, b (i + P) = b i := by
    intro i
    simp only [hbdef]
    rw [show i + P + 1 = (i + 1) + P by ring, shiftS, shiftS]
    omega
  set F : ℕ → ℤ := fun i => (2 : ℤ) ^ (M - h i) with hFdef
  set Y : ℕ → ℤ := fun i => F i * (x i : ℤ) with hYdef
  have hrec : ∀ i, 2 ^ (b i) * Y (i + 1) = 3 * Y i + F i := by
    intro i
    simp only [hYdef, hFdef]
    have hexp : b i + (M - h (i + 1)) = e i + (M - h i) := by
      have := he i; have := hM i; have := hM (i + 1); simp only [hbdef]; omega
    have hs : ((2 : ℤ) ^ (e i)) * (x (i + 1) : ℤ) = 3 * (x i : ℤ) + 1 := by
      exact_mod_cast hstep i
    calc (2 : ℤ) ^ b i * (2 ^ (M - h (i + 1)) * (x (i + 1) : ℤ))
        = 2 ^ (b i + (M - h (i + 1))) * (x (i + 1) : ℤ) := by rw [pow_add]; ring
      _ = 2 ^ (e i + (M - h i)) * (x (i + 1) : ℤ) := by rw [hexp]
      _ = 2 ^ (M - h i) * (2 ^ (e i) * (x (i + 1) : ℤ)) := by rw [pow_add]; ring
      _ = 3 * (2 ^ (M - h i) * (x i : ℤ)) + 2 ^ (M - h i) := by rw [hs]; ring
  have hYK : ∀ i, Y (i + K) = Y i := by intro i; simp only [hYdef, hFdef, hx, hhp]
  set J : ℕ → ℤ := fun i => Y (i + P) - Y i with hJdef
  have hJK : ∀ i, J (i + K) = J i := by
    intro i; simp only [hJdef]; rw [show i + K + P = i + P + K by ring, hYK, hYK]
  have hrecJ : ∀ i, 2 ^ (b i) * J (i + 1) = 3 * J i + (F (i + P) - F i) := by
    intro i
    have h1 := hrec (i + P)
    rw [hb, show i + P + 1 = i + 1 + P by ring] at h1
    have h2 := hrec i
    simp only [hJdef]
    linarith
  have hJ0 : ∀ i, J i ≠ 0 := by
    intro i hJi
    simp only [hJdef, hYdef, hFdef] at hJi
    have hn : 2 ^ (M - h (i + P)) * x (i + P) = 2 ^ (M - h i) * x i := by
      have : (2 : ℤ) ^ (M - h (i + P)) * (x (i + P) : ℤ) = 2 ^ (M - h i) * (x i : ℤ) := by
        linarith
      exact_mod_cast this
    have hm := hinj _ _ (odd_eq_of_pow_mul (hodd _) (hodd _) hn)
    apply hPK
    have h3 := Nat.ModEq.add_left_cancel' i (show i + P ≡ i + 0 [MOD K] by
      unfold Nat.ModEq; simpa using hm)
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h3)
  have hsum : ∑ i ∈ range K, J i = 0 := by
    simp only [hJdef, Finset.sum_sub_distrib, TwoLevelGcdCore.shift_sum hYK P, sub_self]
  have hcross : ∃ i, 0 < J i ∧ J (i + 1) < 0 := by
    by_contra hno
    push_neg at hno
    have hpers : ∀ i, 0 < J i → ∀ n, 0 < J (i + n) := by
      intro i hi n
      induction n with
      | zero => simpa using hi
      | succ n ih =>
        have h1 := hno _ ih
        have h2 := hJ0 (i + n + 1)
        rw [← add_assoc]
        omega
    have hex : ∃ i, 0 < J i := by
      by_contra hn
      push_neg at hn
      have hpos : 0 < ∑ i ∈ range K, -J i :=
        Finset.sum_pos (fun i _ => neg_pos.mpr (lt_of_le_of_ne (hn i) (hJ0 i)))
          ⟨0, mem_range.mpr hK⟩
      rw [Finset.sum_neg_distrib, hsum] at hpos
      simp at hpos
    obtain ⟨i0, hi0⟩ := hex
    have hall : ∀ j, 0 < J j := by
      intro j
      have hle : i0 ≤ K * i0 := by nlinarith
      have h1 := hpers i0 hi0 (j + K * i0 - i0)
      rw [show i0 + (j + K * i0 - i0) = j + K * i0 by omega, periodic_add hJK] at h1
      exact h1
    have : 0 < ∑ i ∈ range K, J i := Finset.sum_pos (fun i _ => hall i) ⟨0, mem_range.mpr hK⟩
    rw [hsum] at this
    exact lt_irrefl _ this
  obtain ⟨i, hJi, hJi1⟩ := hcross
  have hp : (0 : ℤ) < 2 ^ b i := by positivity
  have hneg : 3 * J i + (F (i + P) - F i) < 0 := by
    rw [← hrecJ i]; exact mul_neg_of_pos_of_neg hp hJi1
  have hhi := hM i
  have hhiP := hM (i + P)
  have hlt : h i < h (i + P) := by
    by_contra hc
    push_neg at hc
    have : F i ≤ F (i + P) := by
      simp only [hFdef]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨d, hd⟩ : ∃ d, d = h (i + P) - h i := ⟨_, rfl⟩
  have hFi : F i = 2 ^ (M - h (i + P)) * 2 ^ d := by
    simp only [hFdef]; rw [← pow_add]; congr 1; omega
  have hFiP : F (i + P) = 2 ^ (M - h (i + P)) := rfl
  have hA : (0 : ℤ) < 2 ^ (M - h (i + P)) := by positivity
  have hJform : J i = 2 ^ (M - h (i + P)) * ((x (i + P) : ℤ) - 2 ^ d * x i) := by
    simp only [hJdef, hYdef, hFiP, hFi]; ring
  have hRpos : (2 : ℤ) ^ d * x i < x (i + P) := by
    rw [hJform] at hJi
    by_contra hc
    push_neg at hc
    nlinarith
  have hkey : 3 * ((x (i + P) : ℤ) - 2 ^ d * x i) + 1 < 2 ^ d := by
    rw [hJform, hFiP, hFi] at hneg
    by_contra hc
    push_neg at hc
    nlinarith
  have hlt2 : 2 ^ d * x i < x (i + P) := by exact_mod_cast hRpos
  have hkeyN : 3 * (x (i + P) - 2 ^ d * x i) + 1 < 2 ^ d := by
    have : ((3 * (x (i + P) - 2 ^ d * x i) + 1 : ℕ) : ℤ) < ((2 ^ d : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hlt2.le]; linarith
    exact_mod_cast this
  have hd3 : 3 ≤ d := by
    by_contra hc
    push_neg at hc
    have h4 : 2 ^ d ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    generalize 2 ^ d * x i = u at hlt2 hkeyN
    generalize 2 ^ d = v at h4 hkeyN
    omega
  refine ⟨i, x (i + P) - 2 ^ d * x i, by omega, ?_, ?_⟩
  · rw [← hd]; omega
  · rw [← hd]; exact hkeyN

/-- **No cycle with `h (i + P) ≤ h i + 2`** when `K ∣ P S` and `K ∤ P` (no bound on `h`). -/
theorem no_cycle_of_shift_le_two {K S P : ℕ} (hK : 0 < K) (hPS : K ∣ P * S) (hPK : ¬ K ∣ P)
    {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hlip : ∀ i, h (i + P) ≤ h i + 2) : False := by
  obtain ⟨i, r, hi, -, -⟩ := exists_dyadic_crossing hK hPS hPK hx hodd hinj hstep hhp he
  have := hlip i
  omega

/-- **No `gcd(S, K) > 1` cycle with `h (i + K / gcd(S, K)) ≤ h i + 2`**, for any number of levels.
Generalizes `TwoLevelGcdCycle.no_gcd_cycle` (@svenullrich), where `h ≤ 2`. -/
theorem no_gcd_cycle_shift {K S : ℕ} (hK : 0 < K) (hg : 1 < Nat.gcd S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hlip : ∀ i, h (i + K / Nat.gcd S K) ≤ h i + 2) : False := by
  set g := Nat.gcd S K with hgdef
  obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right S K
  obtain ⟨s', hs'⟩ := Nat.gcd_dvd_left S K
  replace hk' : K = g * k' := hk'
  replace hs' : S = g * s' := hs'
  have hg0 : 0 < g := by omega
  have hP : K / g = k' := Nat.div_eq_of_eq_mul_left hg0 (by rw [Nat.mul_comm]; exact hk')
  rw [hP] at hlip
  have hk0 : 0 < k' := by
    rcases Nat.eq_zero_or_pos k' with h0 | h0
    · rw [h0, mul_zero] at hk'; omega
    · exact h0
  have hkK : k' < K := by rw [hk']; exact lt_mul_left hk0 hg
  have hPS : K ∣ k' * S := ⟨s', by rw [hs', hk']; ring⟩
  have hPK : ¬ K ∣ k' := fun hd => by have := Nat.le_of_dvd hk0 hd; omega
  exact no_cycle_of_shift_le_two hK hPS hPK hx hodd hinj hstep hhp he hlip

/-- Sanity check: `TwoLevelGcdCycle.no_gcd_cycle` (levels `h ≤ 2`) is the special case. -/
theorem no_gcd_cycle_of_le_two {K S : ℕ} (hK : 0 < K) (hg : 1 < Nat.gcd S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 2) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) : False :=
  no_gcd_cycle_shift hK hg hx hodd hinj hstep hhp he (fun i => by have := hh (i + K / Nat.gcd S K); omega)

end CollatzConjecture.LevelGcdCrossing
