import Mathlib
import Collatz.Community.Ledger.StoppedWordFSpacing

/-!
# Mod-32 refinement of the stopped-word `F` multiplicity (lean-a7bfb8628a6f)

`F s e = ∑_{r<s} 3^{s-1-r} 2^{e_r}` (`StoppedWordFSize.F`), `Stopped` as in
`StoppedWordFSpacing`.

* `triples`: a stopped word with `s ≥ 4` has `(e 2, e 3, e 4)` in
  `{(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(3,4,5),(3,4,6)}`.
* `F_mod32`: for `s = t + 5`, `F s e ≡ 3^t (135 + 9·2^{e 2} + 3·2^{e 3} + 2^{e 4}) (mod 32)`.
* `F_mod32_mem`: hence `F s e ≡ 3^t c (mod 32)` with `c ∈ {19, 3, 27, 31}`
  (19 for (2,3,4), 3 for (2,3,5|6), 27 for (2,4,5|6), 31 for (3,4,5|6)).
  (The set `{25,9,1,5}` in the part's goal is a different normalization; what matters is
  that there are four classes.)
* `card_le_fibers`, `multiplicity_mod32`: the `F`-values of stopped words in one residue
  class mod `3^s` number at most `4·(⌊(U - L)/(32·3^s)⌋ + 1)` with
  `U = ⌊3^{s-1}(6s+3)/7⌋`, `L = 3^s - 2^s` (n-287a625db6, Thm 1(d), Nat form).
-/

namespace StoppedWordFMod32

open Finset StoppedWordFSize StoppedWordFSpacing

theorem exp_le {a k : ℕ} (h : 2 ^ a < 2 ^ (k + 1)) : a ≤ k := by
  by_contra hc
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k + 1 ≤ a by omega)
  exact absurd h (not_lt.mpr this)

theorem triples {s : ℕ} {e : ℕ → ℕ} (h : Stopped s e) (hs : 4 ≤ s) :
    (e 2 = 2 ∧ e 3 = 3 ∧ e 4 = 4) ∨ (e 2 = 2 ∧ e 3 = 3 ∧ e 4 = 5) ∨
    (e 2 = 2 ∧ e 3 = 3 ∧ e 4 = 6) ∨ (e 2 = 2 ∧ e 3 = 4 ∧ e 4 = 5) ∨
    (e 2 = 2 ∧ e 3 = 4 ∧ e 4 = 6) ∨ (e 2 = 3 ∧ e 3 = 4 ∧ e 4 = 5) ∨
    (e 2 = 3 ∧ e 3 = 4 ∧ e 4 = 6) := by
  have g2 := stopped_ge h 2 (by omega)
  have i2 : e 2 + 1 ≤ e 3 := h.2.1 2 (by omega)
  have i3 : e 3 + 1 ≤ e 4 := h.2.1 3 (by omega)
  have b2 : e 2 ≤ 3 := exp_le (lt_of_le_of_lt (h.2.2 2 (by omega)) (by norm_num))
  have b3 : e 3 ≤ 4 := exp_le (lt_of_le_of_lt (h.2.2 3 (by omega)) (by norm_num))
  have b4 : e 4 ≤ 6 := exp_le (lt_of_le_of_lt (h.2.2 4 (by omega)) (by norm_num))
  omega

theorem F_split (t : ℕ) (e : ℕ → ℕ) :
    F (t + 5) e = 3 ^ t * (81 * 2 ^ e 0 + 27 * 2 ^ e 1 + 9 * 2 ^ e 2 + 3 * 2 ^ e 3 + 2 ^ e 4)
      + ∑ r ∈ range t, 3 ^ (t + 5 - 1 - (5 + r)) * 2 ^ e (5 + r) := by
  unfold F
  rw [show t + 5 = 5 + t by omega, Finset.sum_range_add]
  congr 1
  rw [show (∑ x ∈ range 5, 3 ^ (5 + t - 1 - x) * 2 ^ e x)
      = ∑ x ∈ range 5, 3 ^ t * (3 ^ (4 - x) * 2 ^ e x) from Finset.sum_congr rfl (fun r hr => by
        have := Finset.mem_range.mp hr
        show 3 ^ (5 + t - 1 - r) * 2 ^ e r = 3 ^ t * (3 ^ (4 - r) * 2 ^ e r)
        rw [show 5 + t - 1 - r = t + (4 - r) by omega, pow_add, mul_assoc])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

theorem F_mod32 {t : ℕ} {e : ℕ → ℕ} (h : Stopped (t + 5) e) :
    F (t + 5) e % 32 = 3 ^ t * (135 + 9 * 2 ^ e 2 + 3 * 2 ^ e 3 + 2 ^ e 4) % 32 := by
  rw [F_split]
  have hdvd : 32 ∣ ∑ r ∈ range t, 3 ^ (t + 5 - 1 - (5 + r)) * 2 ^ e (5 + r) := by
    apply Finset.dvd_sum
    intro r hr
    have hr' := Finset.mem_range.mp hr
    apply Dvd.dvd.mul_left
    have h5 := stopped_ge h (5 + r) (by omega)
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, h.1, stopped_one h (by omega), Nat.add_mul_mod_self_left]
  congr 1

theorem F_mod32_mem {t : ℕ} {e : ℕ → ℕ} (h : Stopped (t + 5) e) :
    ∃ c ∈ ({19, 3, 27, 31} : Finset ℕ), F (t + 5) e % 32 = 3 ^ t * c % 32 := by
  rw [F_mod32 h]
  rcases triples h (by omega) with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ |
      ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
  · exact ⟨19, by simp, by rw [h2, h3, h4]; simp only [Nat.mul_mod (3 ^ t)]; norm_num⟩
  · exact ⟨3, by simp, by rw [h2, h3, h4]; simp only [Nat.mul_mod (3 ^ t)]; norm_num⟩
  · exact ⟨3, by simp, by rw [h2, h3, h4]; simp only [Nat.mul_mod (3 ^ t)]; norm_num⟩
  · exact ⟨27, by simp, by rw [h2, h3, h4]; simp only [Nat.mul_mod (3 ^ t)]; norm_num⟩
  · exact ⟨27, by simp, by rw [h2, h3, h4]; simp only [Nat.mul_mod (3 ^ t)]; norm_num⟩
  · exact ⟨31, by simp, by rw [h2, h3, h4]; simp only [Nat.mul_mod (3 ^ t)]; norm_num⟩
  · exact ⟨31, by simp, by rw [h2, h3, h4]; simp only [Nat.mul_mod (3 ^ t)]; norm_num⟩

/-- Points of `S ⊆ [L, U]`, pairwise congruent mod `N`, whose residues mod `M` (coprime to `N`)
lie in `V`, number at most `|V|·(⌊(U - L)/(M N)⌋ + 1)`. -/
theorem card_le_fibers (S V : Finset ℕ) (L U M N : ℕ) (hcop : Nat.Coprime M N)
    (hb : ∀ x ∈ S, L ≤ x ∧ x ≤ U ∧ x % M ∈ V) (hc : ∀ x ∈ S, ∀ y ∈ S, x % N = y % N) :
    S.card ≤ V.card * ((U - L) / (M * N) + 1) := by
  have hcard : S.card ≤ (V ×ˢ range ((U - L) / (M * N) + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x % M, (x - L) / (M * N)))
    · intro a ha
      obtain ⟨h1, h2, h3⟩ := hb a ha
      simp only [Finset.mem_coe, Finset.coe_product, Set.mem_prod,
        Finset.mem_range]
      refine ⟨h3, ?_⟩
      have : (a - L) / (M * N) ≤ (U - L) / (M * N) := Nat.div_le_div_right (by omega)
      omega
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      have hx' := (hb x hx).1
      have hy' := (hb y hy).1
      have hD : x ≡ y [MOD M * N] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hxy.1, hc x hx y hy⟩
      have hmod : (x - L) % (M * N) = (y - L) % (M * N) := by
        have h1 : (x - L) + L ≡ (y - L) + L [MOD M * N] := by
          rw [Nat.sub_add_cancel hx', Nat.sub_add_cancel hy']
          exact hD
        exact Nat.ModEq.add_right_cancel' L h1
      have : x - L = y - L := by
        rw [← Nat.div_add_mod (x - L) (M * N), ← Nat.div_add_mod (y - L) (M * N), hxy.2, hmod]
      omega
  rw [Finset.card_product, Finset.card_range] at hcard
  exact hcard

/-- Mod-32 multiplicity bound: for `s = t + 5`, the `F`-values of stopped words in one residue
class mod `3^s` number at most `4·(⌊(U - L)/(32·3^s)⌋ + 1)`, `U = ⌊3^{s-1}(6s+3)/7⌋`,
`L = 3^s - 2^s`. -/
theorem multiplicity_mod32 {t : ℕ} (W : Finset (ℕ → ℕ)) (hst : ∀ e ∈ W, Stopped (t + 5) e)
    (c : ℕ) (hc : ∀ e ∈ W, F (t + 5) e % 3 ^ (t + 5) = c) :
    (W.image (F (t + 5))).card ≤
      4 * ((3 ^ (t + 4) * (6 * (t + 5) + 3) / 7 - (3 ^ (t + 5) - 2 ^ (t + 5))) / (32 * 3 ^ (t + 5)) + 1) := by
  have hV : (({19, 3, 27, 31} : Finset ℕ).image (fun c => 3 ^ t * c % 32)).card ≤ 4 :=
    Finset.card_image_le.trans (by decide)
  refine le_trans (card_le_fibers (W.image (F (t + 5)))
    (({19, 3, 27, 31} : Finset ℕ).image (fun c => 3 ^ t * c % 32))
    (3 ^ (t + 5) - 2 ^ (t + 5)) (3 ^ (t + 4) * (6 * (t + 5) + 3) / 7) 32 (3 ^ (t + 5))
    (Nat.Coprime.pow_right _ (by norm_num)) ?_ ?_) (Nat.mul_le_mul_right _ hV)
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have hst' := hst e he
    have hge := F_ge (t + 5) e (fun r hr => stopped_ge hst' r hr.le)
    have hup := F_upper (t + 5) e hst'.1 hst'.2.1 hst'.2.2
    rw [show t + 5 - 1 = t + 4 by omega] at hup
    obtain ⟨c', hc', hm⟩ := F_mod32_mem hst'
    refine ⟨by omega, (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith), ?_⟩
    rw [hm]
    exact Finset.mem_image.mpr ⟨c', hc', rfl⟩
  · intro x hx y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hy
    exact (hc e he).trans (hc e' he').symm

end StoppedWordFMod32
