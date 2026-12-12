import Collatz.Community.Ledger.CycleFrontier4295
import Collatz.Community.Ledger.HercherVerifiedFloor

/-!
# Conditional cycle frontier: no cycle with at most 72057431990 odd steps

Opus 5.5 via Claude Code. The only outside input is the explicit hypothesis
`∀ n, 0 < n → n < 2^68 → ReachesOne n` (published computer verification,
e.g. Barina 2021; not formalized here). Under it, every nontrivial integral
cycle word has at least 72057431991 letters (odd steps).

Proof: the packing-gap predicate `CyclePackingFrontier.gapCheck` at
`B = 2^68 - 1` holds for every `k < 72057431991`. This is not enumerated; it
follows from a one-sided unimodular lattice inequality for the pair
`103768467013/65470613321 < log₂3 < 114208327604/72057431991`
(determinant `-1`), the certified 50-digit bounds `HercherFloor.delta_bounds`,
`log 2 > 0.693` and `exp u ≥ 1 + u`. The threshold is sharp for this
method: `k = 72057431991` (the convergent denominator) fails the packing gap
even at `B = 2^71`.
-/

namespace CollatzConjecture.CycleFrontierBarina

open CyclePackingFrontier

/-- One-sided lattice ratio: for a unimodular pair with `a/b < δ < c/d` and
`0 < k < d`, every `s` with `s - kδ > 0` satisfies
`k ((c-a) - (d-b)δ) ≤ (d-b)(s - kδ)`. -/
theorem one_sided_ratio {δ : ℝ} {a b c d s k : ℤ}
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) (hb : 0 < b) (hdb : b < d)
    (hlo : (a : ℝ) - b * δ < 0) (hup : 0 < (c : ℝ) - d * δ)
    (hk : 0 < k) (hkd : k < d) (hpos : 0 < (s : ℝ) - k * δ) :
    (k : ℝ) * (((c : ℝ) - a) - ((d : ℝ) - b) * δ) ≤ ((d : ℝ) - b) * ((s : ℝ) - k * δ) := by
  obtain ⟨e, he, hee⟩ : ∃ e : ℤ, a * d - b * c = e ∧ e * e = 1 :=
    ⟨_, rfl, by rcases hdet with h | h <;> rw [h] <;> norm_num⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = e * (s * d - k * c) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = e * (a * k - b * s) := ⟨_, rfl⟩
  have hs : s = u * a + v * c := by
    subst hu hv; linear_combination (-e * s) * he + (-s) * hee
  have hk' : k = u * b + v * d := by
    subst hu hv; linear_combination (-e * k) * he + (-k) * hee
  have hsr : (s : ℝ) = u * a + v * c := by exact_mod_cast hs
  have hkr : (k : ℝ) = u * b + v * d := by exact_mod_cast hk'
  have hid : (s : ℝ) - k * δ = u * ((a : ℝ) - b * δ) + v * ((c : ℝ) - d * δ) := by
    rw [hsr, hkr]; ring
  have hv1 : 1 ≤ v := by
    by_contra h
    push_neg at h
    have hvd : v * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    have hu1 : 1 ≤ u := by
      by_contra h2
      push_neg at h2
      have : u * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hb.le
      linarith
    have hur : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    have hvr : (v : ℝ) ≤ 0 := by exact_mod_cast (show v ≤ 0 by omega)
    have h1 : (u : ℝ) * ((a : ℝ) - b * δ) < 0 := mul_neg_of_pos_of_neg (by linarith) hlo
    have h2 : (v : ℝ) * ((c : ℝ) - d * δ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hvr hup.le
    linarith
  have hu1 : u ≤ -1 := by
    by_contra h
    push_neg at h
    have h1 : 0 ≤ u * b := mul_nonneg (by omega) hb.le
    have h2 : d ≤ v * d := by nlinarith
    linarith
  have hw : v ≤ -u := by
    by_contra h
    push_neg at h
    have h1 : (-u) * b ≤ (v - 1) * b := mul_le_mul_of_nonneg_right (by omega) hb.le
    have h2 : 0 ≤ (v - 1) * (d - b) := mul_nonneg (by omega) (by omega)
    have h3 : d ≤ k := by nlinarith
    linarith
  have hwr : (0 : ℝ) ≤ -(u : ℝ) - v := by
    have : (0 : ℤ) ≤ -u - v := by omega
    exact_mod_cast this
  have hpos2 : (0 : ℝ) ≤ (d : ℝ) * (-((a : ℝ) - b * δ)) + (b : ℝ) * ((c : ℝ) - d * δ) := by
    have hd0 : (0 : ℝ) ≤ d := by exact_mod_cast (show (0 : ℤ) ≤ d by omega)
    have hb0 : (0 : ℝ) ≤ b := by exact_mod_cast hb.le
    have := mul_nonneg hd0 (show (0 : ℝ) ≤ -((a : ℝ) - b * δ) by linarith)
    have := mul_nonneg hb0 hup.le
    linarith
  have key := mul_nonneg hwr hpos2
  rw [hsr, hkr]
  nlinarith [key]

theorem three_pow_lt_firstSum (k : ℕ) : 3 ^ k < 2 ^ CycleHeightGap.firstSum k := by
  have hlog : Nat.log2 (3 ^ k) < CycleHeightGap.firstSum k := Nat.lt_succ_self _
  rw [Nat.log2_eq_log_two] at hlog
  exact (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mp hlog

/-- The packing gap at `B = 2^68 - 1` for every `0 < k < 72057431991`. -/
theorem gap (k : ℕ) (hk : 0 < k) (hK : k ≤ 72057431990) :
    (295147905179352825855 + 2 * k) * 3 ^ (6 * k) ≤
      295147905179352825855 * 2 ^ (6 * CycleHeightGap.firstSum k) := by
  set s := CycleHeightGap.firstSum k with hs
  have hp : 3 ^ k < 2 ^ s := three_pow_lt_firstSum k
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy : (k : ℝ) * Real.log 3 < (s : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log (by positivity)
      (show ((3 : ℝ) ^ k) < (2 : ℝ) ^ s by exact_mod_cast hp)
    rwa [Real.log_pow, Real.log_pow] at h
  obtain ⟨hdlo, hdhi⟩ := HercherFloor.delta_bounds
  have hdef : HercherFloor.delta = Real.log 3 / Real.log 2 := rfl
  have hdel : HercherFloor.delta * Real.log 2 = Real.log 3 := by
    rw [hdef]; exact div_mul_cancel₀ _ hl2.ne'
  set δ := HercherFloor.delta with hδ
  have hn1 : (103768467013 : ℝ) - 65470613321 * (HercherFloor.deltaLo : ℝ) < 0 := by
    norm_num [HercherFloor.deltaLo]
  have hn2 : (0 : ℝ) < 114208327604 - 72057431991 * (HercherFloor.deltaHi : ℝ) := by
    norm_num [HercherFloor.deltaHi]
  have hkδ : (k : ℝ) * δ < s := by
    have h1 : (k : ℝ) * δ * Real.log 2 < (s : ℝ) * Real.log 2 := by
      rw [mul_assoc, hdel]; exact hy
    exact lt_of_mul_lt_mul_right h1 hl2.le
  have key := one_sided_ratio (δ := δ)
    (a := 103768467013) (b := 65470613321) (c := 114208327604) (d := 72057431991)
    (s := (s : ℤ)) (k := (k : ℤ))
    (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith)
    (by exact_mod_cast hk) (by omega) (by push_cast; linarith)
  push_cast at key
  set t : ℝ := (s : ℝ) - k * δ with ht
  have htpos : 0 < t := by rw [ht]; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- the rational lower bound for the lattice error
  set Er : ℝ := 10439860591 - 6586818670 * (HercherFloor.deltaHi : ℝ) with hEr
  have hE : k * Er ≤ k * ((114208327604 : ℝ) - 103768467013 - (72057431991 - 65470613321) * δ) := by
    apply mul_le_mul_of_nonneg_left _ hk0
    rw [hEr]; linarith
  have h2 : (k : ℝ) * Er ≤ 6586818670 * t := by
    linarith [hE, key, ht]
  have hC : (2 : ℝ) ≤ 295147905179352825855 * 6 * (693 / 1000) / 6586818670 * Er := by
    rw [hEr]; norm_num [HercherFloor.deltaHi]
  have hlog2 := HercherFloor.log_two_coarse
  have hmain : 2 * (k : ℝ) ≤ 295147905179352825855 * (6 * Real.log 2 * t) := by
    calc 2 * (k : ℝ) ≤ (295147905179352825855 * 6 * (693 / 1000) / 6586818670 * Er) * k :=
          mul_le_mul_of_nonneg_right hC hk0
      _ = 295147905179352825855 * 6 * (693 / 1000) / 6586818670 * (k * Er) := by ring
      _ ≤ 295147905179352825855 * 6 * (693 / 1000) / 6586818670 * (6586818670 * t) := by
          apply mul_le_mul_of_nonneg_left h2; norm_num
      _ = 295147905179352825855 * (6 * (693 / 1000) * t) := by ring
      _ ≤ 295147905179352825855 * (6 * Real.log 2 * t) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          nlinarith
  have e2 : (2 : ℝ) ^ (6 * s) = Real.exp (6 * s * Real.log 2) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ (6 * s)), Real.log_pow]
    congr 1
    first | (push_cast; ring) | push_cast | norm_num
  have e3 : (3 : ℝ) ^ (6 * k) = Real.exp (6 * k * Real.log 3) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 ^ (6 * k)), Real.log_pow]
    congr 1
    first | (push_cast; ring) | push_cast | norm_num
  have hsplit : 6 * (s : ℝ) * Real.log 2 = 6 * k * Real.log 3 + 6 * Real.log 2 * t := by
    rw [ht]; linear_combination (6 * (k : ℝ)) * hdel
  have hexp := Real.add_one_le_exp (6 * Real.log 2 * t)
  have hA : 0 < Real.exp (6 * k * Real.log 3) := Real.exp_pos _
  have hR : ((295147905179352825855 : ℝ) + 2 * k) * (3 : ℝ) ^ (6 * k) ≤
      295147905179352825855 * (2 : ℝ) ^ (6 * s) := by
    rw [e2, e3, hsplit, Real.exp_add]
    have h4 : (295147905179352825855 : ℝ) + 2 * k ≤
        295147905179352825855 * Real.exp (6 * Real.log 2 * t) := by
      linarith
    calc ((295147905179352825855 : ℝ) + 2 * k) * Real.exp (6 * k * Real.log 3)
        ≤ (295147905179352825855 * Real.exp (6 * Real.log 2 * t)) *
            Real.exp (6 * k * Real.log 3) := mul_le_mul_of_nonneg_right h4 hA.le
      _ = 295147905179352825855 *
            (Real.exp (6 * k * Real.log 3) * Real.exp (6 * Real.log 2 * t)) := by ring
  exact_mod_cast hR

theorem packing_gap_check :
    gapCheck 295147905179352825855 72057431990 = true :=
  (gapCheck_spec 295147905179352825855 72057431990).mpr gap

/-- Convergence below `2^68` gives the floor used by the packing argument. -/
theorem lowConverges_of_verified
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 68 → ReachesOne n) :
    CycleHeightGap.LowConverges 295147905179352825855 :=
  fun n hn hB => hver n hn (lt_of_le_of_lt hB (by norm_num))

/-- Under verified convergence below `2^68`, no nontrivial integral cycle word
has at most 72057431990 letters. -/
theorem root_length_le_72057431990
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 68 → ReachesOne n)
    (w : List ℕ) (hlen : w.length ≤ 72057431990)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 :=
  root_eq_one_of_gapCheck (by norm_num) (lowConverges_of_verified hver)
    packing_gap_check w hlen hpos hd hi

theorem nontrivial_length_ge_72057431991
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 68 → ReachesOne n)
    (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 72057431991 ≤ w.length := by
  by_contra! hshort
  exact hne (root_length_le_72057431990 hver w (by omega) hpos hd hi)

#print axioms one_sided_ratio
#print axioms gap
#print axioms packing_gap_check
#print axioms root_length_le_72057431990
#print axioms nontrivial_length_ge_72057431991

end CollatzConjecture.CycleFrontierBarina
