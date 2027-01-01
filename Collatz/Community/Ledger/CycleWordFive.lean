import Collatz.Ledger.CycleRealization

/-!
# Integral cycle words of length five

Extends `cycleRoot_triple_den_one` and `cycleRoot_four_den_one` (Collatz/Ledger/CycleRealization):
a positive word `[a,b,c,d,e]` with positive cycle denominator and integral root has root `1`.
Consequently the open step of the Cycle Arithmetic route
(`cycleRoot_eq_one_of_integral_long_word`, words of length `≥ 5`) reduces to words of
length `≥ 6`, and `NoNontrivialCycle` follows from that case alone.
-/

namespace CollatzConjecture.CycleWordFive

set_option maxHeartbeats 8000000 in
theorem cycleRoot_five_den_one (a b c d e : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd' : 0 < d) (he : 0 < e) (hd : 0 < cycleDenominator [a, b, c, d, e])
    (hi : (cycleRoot [a, b, c, d, e]).den = 1) : cycleRoot [a, b, c, d, e] = 1 := by
  by_contra hroot
  have hsize := (cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot).2
  have hpow : (3 : ℕ) ^ 5 < 2 ^ (a + b + c + d + e) := by
    have hpow' : (3 : ℤ) ^ 5 < 2 ^ (a + b + c + d + e) := by
      simpa [cycleDenominator, Nat.add_assoc] using (sub_pos.mp hd)
    exact_mod_cast hpow'
  have hs : a + b + c + d + e < 10 := by simpa [Nat.add_assoc] using hsize
  have hl : 7 < a + b + c + d + e := by
    by_contra! hn
    have hh : (2 : ℕ) ^ (a + b + c + d + e) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hn
    norm_num at hpow hh
    omega
  have hdvd := (cycleRoot_den_eq_one_iff_dvd [a, b, c, d, e] hd).mp hi
  have ha' : a ≤ 5 := by omega
  have hb' : b ≤ 6 - a := by omega
  have hc' : c ≤ 7 - a - b := by omega
  have hd'' : d ≤ 8 - a - b - c := by omega
  have he' : e ≤ 9 - a - b - c - d := by omega
  clear hpow hsize
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    interval_cases e <;>
    first | omega | norm_num [cycleDenominatorNat, wordNumerator] at hdvd

/-- The Cycle Arithmetic route's open step is needed only for words of length at least six. -/
theorem integralCycleWordExclusion_of_words_ge_six
    (hlong : ∀ w : List ℕ, 6 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply integralCycleWordExclusion_of_long_words_in_range
  intro w hlen ha hlo hhi hd hi
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, w⟩⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · exact cycleRoot_five_den_one a b c d e (ha a (by simp)) (ha b (by simp)) (ha c (by simp))
      (ha d (by simp)) (ha e (by simp)) hd hi
  · exact hlong _ (by simp) ha hlo hhi hd hi

theorem noNontrivialCycle_of_words_ge_six
    (hlong : ∀ w : List ℕ, 6 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    NoNontrivialCycle :=
  noNontrivialCycle_of_integralCycleWordExclusion (integralCycleWordExclusion_of_words_ge_six hlong)

end CollatzConjecture.CycleWordFive
