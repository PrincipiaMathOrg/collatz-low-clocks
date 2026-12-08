import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.PairedSourceOne

open Function

theorem five_step_pair (k : ℕ) :
    shortcutStep^[5] (23 + 32 * k) = 20 + 27 * k ∧
    shortcutStep^[5] (9 * (23 + 32 * k) + 1) = 20 + 27 * k := by
  have hL := shortcutIterate_add_pow 5 23 k
  rw [show (2 : ℕ) ^ 5 = 32 by decide, show shortcutStep^[5] 23 = 20 by decide,
    show shortcutSlope 5 23 = 27 by decide] at hL
  have hR := shortcutIterate_add_pow 5 208 (9 * k)
  rw [show (2 : ℕ) ^ 5 = 32 by decide, show shortcutStep^[5] 208 = 20 by decide,
    show shortcutSlope 5 208 = 3 by decide] at hR
  have h : 9 * (23 + 32 * k) + 1 = 208 + 32 * (9 * k) := by omega
  rw [h, hR]
  exact ⟨hL, by omega⟩

private theorem halve (e x : ℕ) : shortcutStep^[e] (2 ^ e * x) = x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [iterate_succ_apply, pow_succ, show 2 ^ e * 2 * x = 2 * (2 ^ e * x) by ring]
    have h (t : ℕ) : shortcutStep (2 * t) = t := by
      have he : Even (2 * t) := ⟨t, by omega⟩
      rw [shortcutStep, ite_eq_left he]
      omega
    rw [h, ih]

def offset : ℕ → ℕ
  | 0 => 0
  | m + 1 => 262144 * offset m + 194180

def source (m : ℕ) : ℕ := 23 + 32 * offset m

private theorem landing (m : ℕ) : 20 + 27 * offset m = 2 ^ (18 * m) * 20 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [offset, show 18 * (m + 1) = 18 * m + 18 by omega, pow_add]
    calc
      20 + 27 * (262144 * offset m + 194180) = 262144 * (20 + 27 * offset m) := by ring
      _ = 2 ^ (18 * m) * 2 ^ 18 * 20 := by rw [ih]; ring

theorem source_strictMono : StrictMono source := by
  apply strictMono_nat_of_lt_succ
  intro m
  unfold source
  rw [offset]
  omega

theorem source_hits (m : ℕ) :
    Odd (source m) ∧ shortcutStep^[11 + 18 * m] (source m) = 1 ∧
    shortcutStep^[6 + 18 * m] (9 * source m + 1) = 10 := by
  obtain ⟨hL, hR⟩ := five_step_pair (offset m)
  change shortcutStep^[5] (source m) = _ at hL
  change shortcutStep^[5] (9 * source m + 1) = _ at hR
  have hL' : shortcutStep^[18 * m + 5] (source m) = 20 := by
    rw [iterate_add_apply, hL, landing, halve]
  have hR' : shortcutStep^[18 * m + 5] (9 * source m + 1) = 20 := by
    rw [iterate_add_apply, hR, landing, halve]
  refine ⟨⟨11 + 16 * offset m, by unfold source; omega⟩, ?_, ?_⟩
  · rw [show 11 + 18 * m = 6 + (18 * m + 5) by omega, iterate_add_apply, hL']
    decide
  · rw [show 6 + 18 * m = 1 + (18 * m + 5) by omega, iterate_add_apply, hR']
    decide

#print axioms five_step_pair
#print axioms source_strictMono
#print axioms source_hits

end CollatzConjecture.PairedSourceOne
