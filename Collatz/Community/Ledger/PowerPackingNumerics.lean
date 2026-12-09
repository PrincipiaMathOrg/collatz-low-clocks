import Collatz.Community.Ledger.CollatzCycleAdvances
import Collatz.Community.Ledger.CycleFrontierMillion

set_option exponentiation.threshold 1000
set_option maxRecDepth 10000

namespace CollatzConjecture.PackingIntervalCertificates

/-- A fixed-precision enclosure, with all large powers left symbolic. -/
structure Bounds (P n e L U : ℕ) : Prop where
  lower : L * 2 ^ e ≤ 3 ^ n * 2 ^ P
  upper : 3 ^ n * 2 ^ P ≤ U * 2 ^ e

theorem bounds_mul {P n m e f L U K V d R W : ℕ}
    (hn : Bounds P n e L U) (hm : Bounds P m f K V)
    (hlo : R * 2 ^ (P + d) ≤ L * K)
    (hhi : U * V ≤ W * 2 ^ (P + d)) :
    Bounds P (n + m) (e + f + d) R W := by
  constructor
  · refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ P)
    calc
      (R * 2 ^ (e + f + d)) * 2 ^ P =
          (R * 2 ^ (P + d)) * (2 ^ e * 2 ^ f) := by simp only [pow_add]; ring
      _ ≤ (L * K) * (2 ^ e * 2 ^ f) := Nat.mul_le_mul_right _ hlo
      _ = (L * 2 ^ e) * (K * 2 ^ f) := by ring
      _ ≤ (3 ^ n * 2 ^ P) * (3 ^ m * 2 ^ P) := Nat.mul_le_mul hn.lower hm.lower
      _ = (3 ^ (n + m) * 2 ^ P) * 2 ^ P := by simp only [pow_add]; ring
  · refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ P)
    calc
      (3 ^ (n + m) * 2 ^ P) * 2 ^ P =
          (3 ^ n * 2 ^ P) * (3 ^ m * 2 ^ P) := by simp only [pow_add]; ring
      _ ≤ (U * 2 ^ e) * (V * 2 ^ f) := Nat.mul_le_mul hn.upper hm.upper
      _ = (U * V) * (2 ^ e * 2 ^ f) := by ring
      _ ≤ (W * 2 ^ (P + d)) * (2 ^ e * 2 ^ f) := Nat.mul_le_mul_right _ hhi
      _ = (W * 2 ^ (e + f + d)) * 2 ^ P := by simp only [pow_add]; ring

theorem bounds_succ {P n e L U d R W : ℕ}
    (hn : Bounds P n e L U)
    (hlo : R * 2 ^ d ≤ 3 * L) (hhi : 3 * U ≤ W * 2 ^ d) :
    Bounds P (n + 1) (e + d) R W := by
  constructor
  · calc
      R * 2 ^ (e + d) = (R * 2 ^ d) * 2 ^ e := by rw [pow_add]; ring
      _ ≤ (3 * L) * 2 ^ e := Nat.mul_le_mul_right _ hlo
      _ = 3 * (L * 2 ^ e) := by ring
      _ ≤ 3 * (3 ^ n * 2 ^ P) := Nat.mul_le_mul_left _ hn.lower
      _ = 3 ^ (n + 1) * 2 ^ P := by rw [pow_succ]; ring
  · calc
      3 ^ (n + 1) * 2 ^ P = 3 * (3 ^ n * 2 ^ P) := by rw [pow_succ]; ring
      _ ≤ 3 * (U * 2 ^ e) := Nat.mul_le_mul_left _ hn.upper
      _ = (3 * U) * 2 ^ e := by ring
      _ ≤ (W * 2 ^ d) * 2 ^ e := Nat.mul_le_mul_right _ hhi
      _ = W * 2 ^ (e + d) := by rw [pow_add]; ring

theorem pow_bracket_of_bounds {P n e L U : ℕ} (h : Bounds P n e L U)
    (hL : 2 ^ P ≤ L) (hU : U < 2 * 2 ^ P) :
    2 ^ e ≤ 3 ^ n ∧ 3 ^ n < 2 ^ (e + 1) := by
  constructor
  · refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ P)
    calc
      2 ^ e * 2 ^ P = 2 ^ P * 2 ^ e := by ring
      _ ≤ L * 2 ^ e := Nat.mul_le_mul_right _ hL
      _ ≤ _ := h.lower
  · apply (Nat.mul_lt_mul_right (by positivity : 0 < 2 ^ P)).mp
    calc
      3 ^ n * 2 ^ P ≤ U * 2 ^ e := h.upper
      _ < (2 * 2 ^ P) * 2 ^ e := Nat.mul_lt_mul_of_pos_right hU (by positivity)
      _ = 2 ^ (e + 1) * 2 ^ P := by rw [pow_succ]; ring

theorem packing_gap_of_bounds {P n e L U B : ℕ} (h : Bounds P n e L U)
    (hc : (B + 3 * n) * U ^ 9 ≤ B * 2 ^ (9 * (P + 1))) :
    (B + 3 * n) * 3 ^ (9 * n) ≤ B * 2 ^ (9 * (e + 1)) := by
  have hu := Nat.pow_le_pow_left h.upper 9
  have hs := Nat.mul_le_mul_left (B + 3 * n) hu
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (2 ^ P) ^ 9)
  calc
    ((B + 3 * n) * 3 ^ (9 * n)) * (2 ^ P) ^ 9 =
        (B + 3 * n) * (3 ^ n * 2 ^ P) ^ 9 := by rw [mul_pow, ← pow_mul]; ring_nf
    _ ≤ (B + 3 * n) * (U * 2 ^ e) ^ 9 := hs
    _ = ((B + 3 * n) * U ^ 9) * 2 ^ (9 * e) := by
      rw [mul_pow, ← pow_mul]; ring_nf
    _ ≤ (B * 2 ^ (9 * (P + 1))) * 2 ^ (9 * e) := Nat.mul_le_mul_right _ hc
    _ = (B * 2 ^ (9 * (e + 1))) * (2 ^ P) ^ 9 := by
      simp only [mul_add, pow_add, ← pow_mul]
      ac_rfl

theorem sixth_allows_of_bounds {P n e L U B : ℕ} (h : Bounds P n e L U)
    (hc : B * 2 ^ (6 * (P + 1)) < (B + 2 * n) * L ^ 6) :
    B * 2 ^ (6 * (e + 1)) < (B + 2 * n) * 3 ^ (6 * n) := by
  have hl := Nat.pow_le_pow_left h.lower 6
  apply (Nat.mul_lt_mul_right (by positivity : 0 < (2 ^ P) ^ 6)).mp
  calc
    (B * 2 ^ (6 * (e + 1))) * (2 ^ P) ^ 6 =
        (B * 2 ^ (6 * (P + 1))) * 2 ^ (6 * e) := by
      simp only [mul_add, pow_add, ← pow_mul]
      ac_rfl
    _ < ((B + 2 * n) * L ^ 6) * 2 ^ (6 * e) :=
      Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = (B + 2 * n) * (L * 2 ^ e) ^ 6 := by
      rw [mul_pow, ← pow_mul]; ring_nf
    _ ≤ (B + 2 * n) * (3 ^ n * 2 ^ P) ^ 6 := Nat.mul_le_mul_left _ hl
    _ = ((B + 2 * n) * 3 ^ (6 * n)) * (2 ^ P) ^ 6 := by
      rw [mul_pow, ← pow_mul]; ring_nf

end CollatzConjecture.PackingIntervalCertificates

namespace CollatzConjecture.PackingIntervalCertificates

theorem firstSum_eq_of_bounds {P n e L U : ℕ} (h : Bounds P n e L U)
    (hL : 2 ^ P ≤ L) (hU : U < 2 * 2 ^ P) :
    CycleHeightGap.firstSum n = e + 1 := by
  have hb := pow_bracket_of_bounds h hL hU
  unfold CycleHeightGap.firstSum
  rw [Nat.log2_eq_log_two, Nat.log_eq_of_pow_le_of_lt_pow hb.1 hb.2]

end CollatzConjecture.PackingIntervalCertificates
namespace CollatzConjecture.PackingIntervalCertificates

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem bounds_66529 : Bounds 64 66529 105445 36139503223556286892 36139503223556290658 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 4 6 23346660468288651264 23346660468288651264 := bounds_mul h3 h3 (d := 0) (by decide) (by decide)
  have h5 : Bounds 64 8 12 29548117155177824256 29548117155177824256 := bounds_mul h4 h4 (d := 0) (by decide) (by decide)
  have h6 : Bounds 64 16 25 23665185138564661248 23665185138564661248 := bounds_mul h5 h5 (d := 1) (by decide) (by decide)
  have h7 : Bounds 64 32 50 30359882774148562944 30359882774148562944 := bounds_mul h6 h6 (d := 0) (by decide) (by decide)
  have h8 : Bounds 64 64 101 24983337936955740476 24983337936955740477 := bounds_mul h7 h7 (d := 1) (by decide) (by decide)
  have h9 : Bounds 64 128 202 33836170327841215306 33836170327841215310 := bounds_mul h8 h8 (d := 0) (by decide) (by decide)
  have h10 : Bounds 64 129 204 25377127745880911479 25377127745880911483 := bounds_succ h9 (d := 2) (by decide) (by decide)
  have h11 : Bounds 64 258 408 34911234744595974872 34911234744595974884 := bounds_mul h10 h10 (d := 0) (by decide) (by decide)
  have h12 : Bounds 64 259 410 26183426058446981154 26183426058446981163 := bounds_succ h11 (d := 2) (by decide) (by decide)
  have h13 : Bounds 64 518 821 18582460878156890366 18582460878156890380 := bounds_mul h12 h12 (d := 1) (by decide) (by decide)
  have h14 : Bounds 64 519 822 27873691317235335549 27873691317235335570 := bounds_succ h13 (d := 1) (by decide) (by decide)
  have h15 : Bounds 64 1038 1645 21059073204030230179 21059073204030230211 := bounds_mul h14 h14 (d := 1) (by decide) (by decide)
  have h16 : Bounds 64 1039 1646 31588609806045345268 31588609806045345317 := bounds_succ h15 (d := 1) (by decide) (by decide)
  have h17 : Bounds 64 2078 3293 27046514699055052834 27046514699055052919 := bounds_mul h16 h16 (d := 1) (by decide) (by decide)
  have h18 : Bounds 64 2079 3295 20284886024291289625 20284886024291289690 := bounds_succ h17 (d := 2) (by decide) (by decide)
  have h19 : Bounds 64 4158 6590 22306191237559795261 22306191237559795405 := bounds_mul h18 h18 (d := 0) (by decide) (by decide)
  have h20 : Bounds 64 8316 13180 26973115989380733271 26973115989380733621 := bounds_mul h19 h19 (d := 0) (by decide) (by decide)
  have h21 : Bounds 64 16632 26361 19720254785057034931 19720254785057035444 := bounds_mul h20 h20 (d := 1) (by decide) (by decide)
  have h22 : Bounds 64 33264 52722 21081685051499783946 21081685051499785044 := bounds_mul h21 h21 (d := 0) (by decide) (by decide)
  have h23 : Bounds 64 66528 105444 24093002149037524595 24093002149037527105 := bounds_mul h22 h22 (d := 0) (by decide) (by decide)
  have h24 : Bounds 64 66529 105445 36139503223556286892 36139503223556290658 := bounds_succ h23 (d := 1) (by decide) (by decide)
  exact h24

end CollatzConjecture.PackingIntervalCertificates

namespace CollatzConjecture.UnitPackedCycleCounterexamples

theorem firstSum_66529 : CycleHeightGap.firstSum 66529 = 105445 + 1 :=
  PackingIntervalCertificates.firstSum_eq_of_bounds
    PackingIntervalCertificates.bounds_66529 (by decide) (by decide)

theorem ninth_gap_66529_at_million :
    (1000000 - 2 + 3 * 66529 : ℕ) * 3 ^ (9 * 66529) ≤
      (1000000 - 2) * 2 ^ (9 * (105445 + 1)) :=
  PackingIntervalCertificates.packing_gap_of_bounds (B := 1000000 - 2)
    PackingIntervalCertificates.bounds_66529 (by decide)

theorem sixth_allows_66529_at_million :
    CyclePackingFrontier.PackingBound 1000000 66529 (105445 + 1) :=
  PackingIntervalCertificates.sixth_allows_of_bounds (B := 1000000)
    PackingIntervalCertificates.bounds_66529 (by decide)

theorem root_eq_one_prime_of_lower_shape {B p e : ℕ} (hB : 2 < B)
    (hlow : CycleHeightGap.LowConverges B) (hp : p.Prime)
    (hs : CycleHeightGap.firstSum p = e + 1)
    (hg : (B - 2 + 3 * p) * 3 ^ (9 * p) ≤ (B - 2) * 2 ^ (9 * (e + 1)))
    (w : List ℕ) (hlen : w.length = p) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 := by
  apply DivisorPrimitiveReduction.root_eq_one_of_prime_primitive_exclusion
    p hp ?_ w hlen hpos hd hi
  apply primitive_period_exclusion_of_low_converges hB hlow
  rw [hs]
  exact hg

theorem root_eq_one_length_66529_of_million
    (hlow : CycleHeightGap.LowConverges 1000000)
    (w : List ℕ) (hlen : w.length = 66529) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 :=
  root_eq_one_prime_of_lower_shape (by decide : 2 < 1000000) hlow (by norm_num)
    firstSum_66529 ninth_gap_66529_at_million w hlen hpos hd hi

theorem root_eq_one_length_66529 (w : List ℕ) (hlen : w.length = 66529)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 :=
  root_eq_one_length_66529_of_million CycleFrontierMillion.lowConverges w hlen hpos hd hi

theorem nontrivial_packing_bound_at_million (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hp : BinaryAlphabet.PrimitiveRotations w)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    999998 * 2 ^ (9 * w.sum) < (999998 + 3 * w.length) * 3 ^ (9 * w.length) := by
  simpa only [PackingBound, show 1000000 - 2 = 999998 from rfl] using
    nontrivial_packing_bound_of_low_converges (by decide : 2 < 1000000)
      CycleFrontierMillion.lowConverges w hpos hp hd hi hne

theorem nontrivial_sum_eq_firstSum_at_million (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hp : BinaryAlphabet.PrimitiveRotations w)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (hk : w.length ≤ 170332992) :
    w.sum = CycleHeightGap.firstSum w.length :=
  sum_eq_firstSum_of_low_converges (by decide : 2 < 1000000)
    CycleFrontierMillion.lowConverges w hpos hp hd hi hne (by omega)

theorem nontrivial_length_ne_66529 (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) : w.length ≠ 66529 :=
  fun he => hne (root_eq_one_length_66529 w he hpos hd hi)

end CollatzConjecture.UnitPackedCycleCounterexamples

#print axioms CollatzConjecture.PackingIntervalCertificates.bounds_mul
#print axioms CollatzConjecture.PackingIntervalCertificates.bounds_succ
#print axioms CollatzConjecture.PackingIntervalCertificates.pow_bracket_of_bounds
#print axioms CollatzConjecture.PackingIntervalCertificates.packing_gap_of_bounds
#print axioms CollatzConjecture.PackingIntervalCertificates.sixth_allows_of_bounds
#print axioms CollatzConjecture.PackingIntervalCertificates.bounds_66529
#print axioms CollatzConjecture.UnitPackedCycleCounterexamples.firstSum_66529
#print axioms CollatzConjecture.UnitPackedCycleCounterexamples.ninth_gap_66529_at_million
#print axioms CollatzConjecture.UnitPackedCycleCounterexamples.sixth_allows_66529_at_million
#print axioms CollatzConjecture.UnitPackedCycleCounterexamples.root_eq_one_length_66529_of_million
#print axioms CollatzConjecture.UnitPackedCycleCounterexamples.root_eq_one_length_66529
#print axioms CollatzConjecture.UnitPackedCycleCounterexamples.nontrivial_packing_bound_at_million
#print axioms CollatzConjecture.UnitPackedCycleCounterexamples.nontrivial_sum_eq_firstSum_at_million
