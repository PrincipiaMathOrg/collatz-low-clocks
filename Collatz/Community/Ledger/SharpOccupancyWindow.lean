import Collatz.Community.Ledger.TriplingFullHorizonProgression
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.FullHorizonOccupancy

open Function

/-- Slope credit at the end of a word pays for C arbitrary subsequent steps. -/
theorem live_of_residue_credit {r d n C : ℕ} (hn : 0 < n)
    (hr : n ≡ r [MOD 2^d]) (hsize : n < 2^(d+C))
    (hpre : ∀ i ≤ d, 2^i ≤ shortcutSlope i r)
    (hend : 2^(d+C) ≤ shortcutSlope d r) : Live n := by
  refine ⟨hn, ?_⟩
  intro i hi
  by_cases h : i ≤ d
  · exact prefix_no_drop (hr.of_dvd (pow_dvd_pow 2 h)) (hpre i h)
  have hlen := (Nat.log2_lt (Nat.ne_of_gt hn)).2 hsize
  have hcredit : 2^C * n ≤ shortcutStep^[d] n := by
    have bound : 2^d * (2^C * n) ≤ 2^d * shortcutStep^[d] n := by
      rw [← Nat.mul_assoc, ← pow_add, affine_identity_of_modEq hr]
      exact (Nat.mul_le_mul_right n hend).trans (Nat.le_add_right _ _)
    exact Nat.le_of_mul_le_mul_left bound (by positivity)
  let z := shortcutStep^[d] n
  let j := i-d
  have hj : j ≤ C := by dsimp [j]; omega
  have hlow : z ≤ 2^j * shortcutStep^[j] z := by
    calc
      z = 1*z := (one_mul _).symm
      _ ≤ shortcutSlope j z * z := Nat.mul_le_mul_right _ (shortcutSlope_pos j z)
      _ ≤ _ := shortcutSlope_mul_le_shortcutIterate j z
  have hscaled := hcredit.trans (hlow.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)))
  have hfinal : n ≤ shortcutStep^[j] z := Nat.le_of_mul_le_mul_left hscaled (by positivity)
  rw [show i = j+d by dsimp [j]; omega, iterate_add_apply]
  exact hfinal

/-- Distinct length-d residues with funded final slope give distinct live
numbers in one bounded CRT window in the requested progression. -/
theorem live_window_embedding (d h v N C : ℕ) (hv : 0 < v) (hd : h ≤ d)
    (hc : Nat.Coprime (2^d) v) (hc' : Nat.Coprime (2^h) v) (hC : 2*v ≤ 2^C)
    (S : Finset ℕ) (hrange : ∀ r ∈ S, r < 2^d)
    (hclass : ∀ r ∈ S, r ≡ N [MOD 2^h])
    (hpre : ∀ r ∈ S, ∀ i ≤ d, 2^i ≤ shortcutSlope i r)
    (hfund : ∀ r ∈ S, 2^(d+C) ≤ shortcutSlope d r) :
    ∃ f : ℕ → ℕ, Set.InjOn f (↑S : Set ℕ) ∧ ∀ r ∈ S,
      2^d*v ≤ f r ∧ f r < 2*(2^d*v) ∧ f r ≡ N [MOD 2^h*v] ∧
      f r ≡ r [MOD 2^d] ∧ Live (f r) := by
  let f := fun r => (Nat.chineseRemainder hc r N).val + 2^d*v
  have ha (r) : f r ≡ r [MOD 2^d] := by
    change ((_ + 2^d*v) % 2^d) = _
    simpa [Nat.add_mod, Nat.ModEq] using (Nat.chineseRemainder hc r N).property.1
  have hb (r) : f r ≡ N [MOD v] := by
    change ((_ + 2^d*v) % v) = _
    simpa [Nat.add_mod, Nat.ModEq] using (Nat.chineseRemainder hc r N).property.2
  refine ⟨f, ?_, ?_⟩
  · intro r hr s hs heq
    have H := (ha r).symm.trans (show f r ≡ s [MOD 2^d] by rw [heq]; exact ha s)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (hrange r hr), Nat.mod_eq_of_lt (hrange s hs)] using H
  · intro r hr
    have hlt := Nat.chineseRemainder_lt_mul hc r N (by positivity) (by omega)
    have hl : 2^d*v ≤ f r := by dsimp [f]; omega
    have hu : f r < 2*(2^d*v) := by dsimp [f]; omega
    have H := ((ha r).of_dvd (pow_dvd_pow 2 hd)).trans (hclass r hr)
    refine ⟨hl, hu, (Nat.modEq_and_modEq_iff_modEq_mul hc').mp ⟨H, hb r⟩, ha r,
      live_of_residue_credit (lt_of_lt_of_le (by positivity) hl) (ha r) ?_ (hpre r hr) (hfund r hr)⟩
    rw [pow_add]
    calc
      f r < 2*(2^d*v) := hu
      _ = 2^d*(2*v) := by ring
      _ ≤ 2^d*2^C := Nat.mul_le_mul_left _ hC

end CollatzConjecture.FullHorizonOccupancy
#print axioms CollatzConjecture.FullHorizonOccupancy.live_window_embedding
