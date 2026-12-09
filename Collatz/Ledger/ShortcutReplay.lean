import Collatz.Ledger.ShortcutBlockTransport
import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.ShortcutMatching

/-! # Exact replay of a shortcut prefix at a smaller start -/

namespace CollatzConjecture

open Function

/-- A positive smaller start can replay the parity prefix and keep the extra residue
modulus `D` precisely when its endpoint displacement is a multiple of the scaled slope.
The input clock bound is explicit. Taking `D = 3` preserves the residue modulo three. -/
theorem exists_smallerShortcutReplay_iff {k n y D : ℕ} (hD : 0 < D) (hy : 0 < y)
    (hyx : y < shortcutStep^[k] n) :
    (2 ^ k * D < n ∧
      ∃ m, 0 < m ∧ m < n ∧ Nat.ModEq (2 ^ k * D) m n ∧ shortcutStep^[k] m = y) ↔
      (shortcutSlope k n * D) ∣ (shortcutStep^[k] n - y) := by
  let B := 2 ^ k * D
  constructor
  · rintro ⟨_, m, _, hmn, hmod, hmy⟩
    change m % B = n % B at hmod
    have hq : m / B ≤ n / B := Nat.div_le_div_right hmn.le
    let u := n / B - m / B
    have hrepr : m + B * u = n := by
      calc
        m + B * u = (m % B + B * (m / B)) + B * u := by rw [Nat.mod_add_div]
        _ = m % B + B * (m / B + u) := by rw [Nat.mul_add, Nat.add_assoc]
        _ = n := by rw [hmod, show m / B + u = n / B by dsimp [u]; omega, Nat.mod_add_div]
    have hrepr' : m + 2 ^ k * (D * u) = n := by
      rw [← Nat.mul_assoc]
      exact hrepr
    have hT := shortcutIterate_add_pow k m (D * u)
    have hs := shortcutSlope_add_pow k m (D * u)
    rw [hrepr'] at hT hs
    rw [hmy, ← hs, ← Nat.mul_assoc] at hT
    exact ⟨u, by omega⟩
  · rintro ⟨u, hu⟩
    have hup : 0 < u := by
      by_contra! hz
      have hzero : u = 0 := by omega
      simp [hzero] at hu
      omega
    have hcap : shortcutSlope k n * (D * u) ≤ shortcutStep^[k] n := by
      rw [← Nat.mul_assoc, ← hu]
      exact Nat.sub_le _ _
    have hb : 2 ^ k * (D * u) ≤ n := by
      by_contra! hn
      exact (not_lt_of_ge hcap) ((shortcutIterate_lt_slope_mul_iff k n (D * u)).2 hn)
    let m := n - 2 ^ k * (D * u)
    have hrepr : m + B * u = n := by
      rw [show B * u = 2 ^ k * (D * u) by dsimp [B]; rw [Nat.mul_assoc]]
      exact Nat.sub_add_cancel hb
    have hmT := (shortcutIterate_sub_pow_block k n (D * u) hcap).2
    change shortcutStep^[k] m = _ at hmT
    rw [← Nat.mul_assoc, ← hu] at hmT
    have hmy : shortcutStep^[k] m = y := by omega
    have hm : 0 < m := by
      by_contra! hz
      have hmzero : m = 0 := by omega
      have hzT : shortcutStep^[k] 0 = 0 := by
        apply (show IsFixedPt shortcutStep 0 by decide).iterate
      rw [hmzero, hzT] at hmy
      omega
    have hBu : 0 < B * u := Nat.mul_pos (by dsimp [B]; positivity) hup
    have hBule : B ≤ B * u := by simpa using Nat.mul_le_mul_left B hup
    refine ⟨?_, m, hm, by omega, ?_, hmy⟩
    · change B < n
      omega
    change m % B = n % B
    rw [← hrepr, Nat.add_mod]
    simp

/-- An odd endpoint displacement divisible by three times the slope in fact
uses twice that block, since both endpoints are odd and the slope is odd. -/
theorem exists_smallerShortcutReplay_oddEndpoint {k n y : ℕ} (hy : 0 < y)
    (hyx : y < shortcutStep^[k] n) (hodd : Odd (shortcutStep^[k] n)) (hay : Odd y)
    (hdiv : (shortcutSlope k n * 3) ∣ (shortcutStep^[k] n - y)) :
    2 ^ k * 6 < n ∧
      ∃ m, 0 < m ∧ m < n ∧ Nat.ModEq (2 ^ k * 6) m n ∧ shortcutStep^[k] m = y := by
  have hOddSlope : (shortcutSlope k n * 3) % 2 = 1 := by
    apply Nat.odd_iff.mp
    rw [shortcutSlope_eq_three_pow]
    have hthree : Odd (3 : ℕ) := by decide
    exact hthree.pow.mul hthree
  have hEven : (shortcutStep^[k] n - y) % 2 = 0 := by
    have hx₂ := Nat.odd_iff.mp hodd
    have hy₂ := Nat.odd_iff.mp hay
    omega
  obtain ⟨u, hu⟩ := hdiv
  have hu₂ : u % 2 = 0 := by
    rw [hu, Nat.mul_mod, hOddSlope] at hEven
    simpa using hEven
  obtain ⟨v, hv⟩ := Nat.even_iff.mpr hu₂
  have hd : (shortcutSlope k n * 6) ∣ (shortcutStep^[k] n - y) := by
    use v
    rw [hu, hv]
    ring
  exact (exists_smallerShortcutReplay_iff (D := 6) (by decide) hy hyx).2 hd

/-- Once a smaller endpoint shares the original tail, the replay provides a
smaller positive start whose ordinary Collatz orbit meets the original one. -/
theorem meetsSmaller_of_shortcutReplay {k n y : ℕ} (hy : 0 < y) (hyx : y < shortcutStep^[k] n)
    (hdiv : shortcutSlope k n ∣ (shortcutStep^[k] n - y))
    (htail : sameShortcutTail (shortcutStep^[k] n) y) : MeetsSmaller n := by
  obtain ⟨_, m, hm, hmn, _, hmy⟩ := (exists_smallerShortcutReplay_iff (D := 1) (by decide) hy hyx).2
    (by simpa using hdiv)
  obtain ⟨i, j, he⟩ := htail
  obtain ⟨p, hp⟩ := exists_collatzIterate_eq_shortcutIterate (i + k) n
  obtain ⟨q, hq⟩ := exists_collatzIterate_eq_shortcutIterate (j + k) m
  refine ⟨m, p, q, hm, hmn, ?_⟩
  rw [hp, hq, iterate_add_apply, iterate_add_apply, hmy, he]

end CollatzConjecture
