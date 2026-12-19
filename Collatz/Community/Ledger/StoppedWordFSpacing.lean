import Mathlib
import Collatz.Community.Ledger.StoppedWordFSize

/-!
# Spacing and multiplicity of `F` on stopped words; the `s = 22` collisions (think-5e71de7fe944)

`F s e = ∑_{r<s} 3^{s-1-r} 2^{e_r}` (from `StoppedWordFSize`). A word is `Stopped s e` when
`e 0 = 0`, `e r + 1 ≤ e (r+1)` for `r < s`, and `2^{e r} ≤ 3^r` for `r ≤ s`
(the hypotheses of `StoppedWordFSize.F_upper`).

* `spacing`: two stopped words with `F ≡ F' (mod 3^s)` (`s ≥ 2`) have `F = F'` or
  `|F - F'| ≥ 4·3^s` (mod 4 the value of `F` is fixed, `StoppedWordFSize.F_mod_four`).
* `multiplicity_nat` / `multiplicity`: the set of `F`-values of stopped words in one residue
  class mod `3^s` has at most `1 + (s-3)/14 + (2/3)^s/4` elements (note n-287a625db6, Thm 1(c)).
* `collision_k` (k = 1..5): the five `s = 22`, `j = 13` collision pairs of n-287a625db6, as
  reversed exponent sequences (`e_r = r + j - (g_1 + … + g_{s-r})`, extended by
  `e_s = e_{s-1} + 1`), are stopped, have the listed `F`, are congruent mod `3^22` and differ
  by exactly `4·3^22`. `ofGaps_k` checks the exponents against the gap lists of the note.
-/

namespace StoppedWordFSpacing

open Finset StoppedWordFSize

/-- Stopped word of length `s` (with one extra exponent `e s`). -/
def Stopped (s : ℕ) (e : ℕ → ℕ) : Prop :=
  e 0 = 0 ∧ (∀ r, r < s → e r + 1 ≤ e (r + 1)) ∧ (∀ r, r ≤ s → 2 ^ e r ≤ 3 ^ r)

theorem stopped_ge {s : ℕ} {e : ℕ → ℕ} (h : Stopped s e) : ∀ r, r ≤ s → r ≤ e r := by
  intro r
  induction r with
  | zero => intro _; exact Nat.zero_le _
  | succ r ih =>
    intro hr
    have h1 := ih (by omega)
    have h2 := h.2.1 r (by omega)
    omega

theorem stopped_one {s : ℕ} {e : ℕ → ℕ} (h : Stopped s e) (hs : 1 ≤ s) : e 1 = 1 := by
  have h1 := stopped_ge h 1 hs
  have h2 := h.2.2 1 hs
  rw [pow_one] at h2
  by_contra hne
  have h4 : 2 ^ 2 ≤ 2 ^ e 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem stopped_mod_four {t : ℕ} {e : ℕ → ℕ} (h : Stopped (t + 2) e) :
    F (t + 2) e % 4 = (3 ^ (t + 1) + 2 * 3 ^ t) % 4 := by
  apply F_mod_four t e h.1 (stopped_one h (by omega))
  intro r hr2 hr
  have := stopped_ge h r (by omega)
  omega

/-- Two stopped words with the same `F` mod `3^s` have the same `F` mod `4·3^s`. -/
theorem modEq_four_mul {s : ℕ} (hs : 2 ≤ s) {e e' : ℕ → ℕ} (h : Stopped s e) (h' : Stopped s e')
    (hc : F s e % 3 ^ s = F s e' % 3 ^ s) : F s e ≡ F s e' [MOD 4 * 3 ^ s] := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have h4 : F (t + 2) e ≡ F (t + 2) e' [MOD 4] := by
    unfold Nat.ModEq
    rw [stopped_mod_four h, stopped_mod_four h']
  have hcop : Nat.Coprime 4 (3 ^ (t + 2)) := Nat.Coprime.pow_right _ (by norm_num)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h4, hc⟩

theorem spacing {s : ℕ} (hs : 2 ≤ s) {e e' : ℕ → ℕ} (h : Stopped s e) (h' : Stopped s e')
    (hc : F s e % 3 ^ s = F s e' % 3 ^ s) :
    F s e = F s e' ∨ F s e + 4 * 3 ^ s ≤ F s e' ∨ F s e' + 4 * 3 ^ s ≤ F s e := by
  have hm := modEq_four_mul hs h h' hc
  have hpos : 0 < 4 * 3 ^ s := by positivity
  rcases lt_trichotomy (F s e) (F s e') with hlt | heq | hgt
  · right; left
    have hd := (Nat.modEq_iff_dvd' hlt.le).mp hm
    have := Nat.le_of_dvd (by omega) hd
    omega
  · left; exact heq
  · right; right
    have hd := (Nat.modEq_iff_dvd' hgt.le).mp hm.symm
    have := Nat.le_of_dvd (by omega) hd
    omega

/-- A nonempty set of naturals in `[L, U]`, pairwise congruent mod `D > 0`, has
`(card - 1)·D + L ≤ U`. -/
theorem card_bound (S : Finset ℕ) (L U D : ℕ) (hD : 0 < D) (hne : S.Nonempty)
    (hb : ∀ x ∈ S, L ≤ x ∧ x ≤ U) (hc : ∀ x ∈ S, ∀ y ∈ S, x % D = y % D) :
    (S.card - 1) * D + L ≤ U := by
  obtain ⟨x0, hx0⟩ := hne
  have hLU : L ≤ U := le_trans (hb x0 hx0).1 (hb x0 hx0).2
  have hcard : S.card ≤ (Finset.range ((U - L) / D + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x - L) / D)
    · intro a ha
      simp only [Finset.coe_range, Set.mem_Iio]
      have := (hb a ha).2
      have : (a - L) / D ≤ (U - L) / D := Nat.div_le_div_right (by omega)
      omega
    · intro x hx y hy hxy
      simp only at hxy
      have hx' := (hb x hx).1
      have hy' := (hb y hy).1
      have hmod : (x - L) % D = (y - L) % D := by
        have h1 : (x - L) + L ≡ (y - L) + L [MOD D] := by
          rw [Nat.sub_add_cancel hx', Nat.sub_add_cancel hy']
          exact hc x hx y hy
        exact Nat.ModEq.add_right_cancel' L h1
      have : x - L = y - L := by
        rw [← Nat.div_add_mod (x - L) D, ← Nat.div_add_mod (y - L) D, hxy, hmod]
      omega
  rw [Finset.card_range] at hcard
  have h1 : (S.card - 1) * D ≤ (U - L) / D * D := Nat.mul_le_mul_right D (by generalize (U - L) / D = q at hcard ⊢; omega)
  have h2 : (U - L) / D * D ≤ U - L := Nat.div_mul_le_self _ _
  generalize (S.card - 1) * D = A at h1 ⊢
  generalize (U - L) / D * D = B at h1 h2
  omega

/-- Multiplicity bound, exact form:
`7·((m - 1)·4·3^s + 3^s) ≤ 3^{s-1}(6s+3) + 7·2^s` for `m` the number of distinct `F`-values
of stopped words in one residue class mod `3^s`. -/
theorem multiplicity_nat {s : ℕ} (hs : 2 ≤ s) (W : Finset (ℕ → ℕ)) (hW : W.Nonempty)
    (hst : ∀ e ∈ W, Stopped s e) (c : ℕ) (hc : ∀ e ∈ W, F s e % 3 ^ s = c) :
    7 * (((W.image (F s)).card - 1) * (4 * 3 ^ s) + 3 ^ s) ≤ 3 ^ (s - 1) * (6 * s + 3) + 7 * 2 ^ s := by
  have h23 : 2 ^ s ≤ 3 ^ s := Nat.pow_le_pow_left (by norm_num) s
  have key := card_bound (W.image (F s)) (3 ^ s - 2 ^ s) (3 ^ (s - 1) * (6 * s + 3) / 7) (4 * 3 ^ s)
    (by positivity) (hW.image _)
    (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      have hst' := hst e he
      have hge := F_ge s e (fun r hr => stopped_ge hst' r hr.le)
      have hup := F_upper s e hst'.1 hst'.2.1 hst'.2.2
      constructor
      · omega
      · exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith))
    (by
      intro x hx y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hy
      exact modEq_four_mul hs (hst e he) (hst e' he') ((hc e he).trans (hc e' he').symm))
  have h7 : 7 * (3 ^ (s - 1) * (6 * s + 3) / 7) ≤ 3 ^ (s - 1) * (6 * s + 3) := Nat.mul_div_le _ _
  have hsub : 3 ^ s - 2 ^ s + 2 ^ s = 3 ^ s := Nat.sub_add_cancel h23
  generalize ((W.image (F s)).card - 1) * (4 * 3 ^ s) = A at key ⊢
  generalize 3 ^ (s - 1) * (6 * s + 3) = X at key h7 ⊢
  generalize 3 ^ s = P at key hsub h23 ⊢
  generalize 2 ^ s = Q at key hsub h23 ⊢
  omega

/-- Multiplicity bound `m ≤ 1 + (s-3)/14 + (2/3)^s/4` (n-287a625db6, Theorem 1(c)). -/
theorem multiplicity {s : ℕ} (hs : 2 ≤ s) (W : Finset (ℕ → ℕ)) (hW : W.Nonempty)
    (hst : ∀ e ∈ W, Stopped s e) (c : ℕ) (hc : ∀ e ∈ W, F s e % 3 ^ s = c) :
    ((W.image (F s)).card : ℝ) ≤ 1 + ((s : ℝ) - 3) / 14 + (2 / 3 : ℝ) ^ s / 4 := by
  have hN := multiplicity_nat hs W hW hst c hc
  have hc1 : 1 ≤ (W.image (F s)).card := Finset.card_pos.mpr (hW.image _)
  have hR := (Nat.cast_le (α := ℝ)).mpr hN
  push_cast [Nat.cast_sub hc1] at hR
  have hP : (0 : ℝ) < 3 ^ s := by positivity
  have h23 : (2 / 3 : ℝ) ^ s * 3 ^ s = 2 ^ s := by rw [← mul_pow]; norm_num
  have h3 : (3 : ℝ) ^ (s - 1) * 3 = 3 ^ s := by rw [← pow_succ]; congr 1; omega
  have e1 : (1 + ((s : ℝ) - 3) / 14 + (2 / 3 : ℝ) ^ s / 4) * (28 * 3 ^ s)
      = 22 * 3 ^ s + 2 * (s : ℝ) * 3 ^ s + 7 * 2 ^ s := by
    rw [← h23]; ring
  have e2 : (3 : ℝ) ^ (s - 1) * (6 * s + 3) = 3 ^ s * (2 * s + 1) := by
    rw [← h3]; ring
  rw [e2] at hR
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 28 * 3 ^ s)
  rw [e1]
  nlinarith

/-! ## The five `s = 22` collision pairs -/

/-- Reversed exponents from gaps: `e_r = r + j - (g_1 + … + g_{s-r})` for `r < s`. -/
def ofGaps (s j : ℕ) (g : List ℕ) (r : ℕ) : ℕ := r + j - (g.take (s - r)).sum

/-- Pair 1, larger `F`: gaps [1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0]. -/
def wordA1 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 11, 12, 14, 15, 16, 19, 20, 22, 23, 25, 26, 28, 30, 31, 33, 34]
/-- Pair 1, smaller `F`: gaps [3, 0, 4, 0, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]. -/
def wordB1 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 19, 20, 21, 23, 24, 25, 30, 31, 32]

theorem ofGaps_1 : (∀ r, r < 22 → ofGaps 22 13 [1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] r = wordA1.getD r 0) ∧
    (∀ r, r < 22 → ofGaps 22 13 [3, 0, 4, 0, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] r = wordB1.getD r 0) := by decide +kernel

theorem collision_1 :
    Stopped 22 (fun r => wordA1.getD r 0) ∧ Stopped 22 (fun r => wordB1.getD r 0) ∧
    F 22 (fun r => wordA1.getD r 0) = 166780787837 ∧ F 22 (fun r => wordB1.getD r 0) = 41256549401 ∧
    F 22 (fun r => wordA1.getD r 0) % 3 ^ 22 = F 22 (fun r => wordB1.getD r 0) % 3 ^ 22 ∧
    F 22 (fun r => wordA1.getD r 0) = F 22 (fun r => wordB1.getD r 0) + 4 * 3 ^ 22 := by
  unfold Stopped
  decide +kernel

/-- Pair 2, larger `F`: gaps [1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0]. -/
def wordA2 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 11, 12, 14, 15, 17, 18, 20, 22, 23, 25, 26, 28, 30, 31, 33, 34]
/-- Pair 2, smaller `F`: gaps [3, 0, 4, 0, 2, 0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]. -/
def wordB2 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 18, 19, 20, 21, 24, 25, 30, 31, 32]

theorem ofGaps_2 : (∀ r, r < 22 → ofGaps 22 13 [1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0] r = wordA2.getD r 0) ∧
    (∀ r, r < 22 → ofGaps 22 13 [3, 0, 4, 0, 2, 0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] r = wordB2.getD r 0) := by decide +kernel

theorem collision_2 :
    Stopped 22 (fun r => wordA2.getD r 0) ∧ Stopped 22 (fun r => wordB2.getD r 0) ∧
    F 22 (fun r => wordA2.getD r 0) = 165490842749 ∧ F 22 (fun r => wordB2.getD r 0) = 39966604313 ∧
    F 22 (fun r => wordA2.getD r 0) % 3 ^ 22 = F 22 (fun r => wordB2.getD r 0) % 3 ^ 22 ∧
    F 22 (fun r => wordA2.getD r 0) = F 22 (fun r => wordB2.getD r 0) + 4 * 3 ^ 22 := by
  unfold Stopped
  decide +kernel

/-- Pair 3, larger `F`: gaps [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 0, 1, 0, 1, 0]. -/
def wordA3 : List ℕ := [0, 1, 3, 4, 6, 7, 8, 11, 12, 14, 15, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31, 33, 34]
/-- Pair 3, smaller `F`: gaps [3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]. -/
def wordB3 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 23, 24, 28, 31, 32]

theorem ofGaps_3 : (∀ r, r < 22 → ofGaps 22 13 [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 0, 1, 0, 1, 0] r = wordA3.getD r 0) ∧
    (∀ r, r < 22 → ofGaps 22 13 [3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] r = wordB3.getD r 0) := by decide +kernel

theorem collision_3 :
    Stopped 22 (fun r => wordA3.getD r 0) ∧ Stopped 22 (fun r => wordB3.getD r 0) ∧
    F 22 (fun r => wordA3.getD r 0) = 162145464701 ∧ F 22 (fun r => wordB3.getD r 0) = 36621226265 ∧
    F 22 (fun r => wordA3.getD r 0) % 3 ^ 22 = F 22 (fun r => wordB3.getD r 0) % 3 ^ 22 ∧
    F 22 (fun r => wordA3.getD r 0) = F 22 (fun r => wordB3.getD r 0) + 4 * 3 ^ 22 := by
  unfold Stopped
  decide +kernel

/-- Pair 4, larger `F`: gaps [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0]. -/
def wordA4 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 10, 12, 14, 15, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31, 33, 34]
/-- Pair 4, smaller `F`: gaps [3, 2, 3, 0, 1, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]. -/
def wordB4 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 21, 23, 24, 28, 31, 32]

theorem ofGaps_4 : (∀ r, r < 22 → ofGaps 22 13 [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0] r = wordA4.getD r 0) ∧
    (∀ r, r < 22 → ofGaps 22 13 [3, 2, 3, 0, 1, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] r = wordB4.getD r 0) := by decide +kernel

theorem collision_4 :
    Stopped 22 (fun r => wordA4.getD r 0) ∧ Stopped 22 (fun r => wordB4.getD r 0) ∧
    F 22 (fun r => wordA4.getD r 0) = 160921024637 ∧ F 22 (fun r => wordB4.getD r 0) = 35396786201 ∧
    F 22 (fun r => wordA4.getD r 0) % 3 ^ 22 = F 22 (fun r => wordB4.getD r 0) % 3 ^ 22 ∧
    F 22 (fun r => wordA4.getD r 0) = F 22 (fun r => wordB4.getD r 0) + 4 * 3 ^ 22 := by
  unfold Stopped
  decide +kernel

/-- Pair 5, larger `F`: gaps [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0]. -/
def wordA5 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 11, 12, 13, 15, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31, 33, 34]
/-- Pair 5, smaller `F`: gaps [3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]. -/
def wordB5 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18, 19, 21, 23, 24, 28, 31, 32]

theorem ofGaps_5 : (∀ r, r < 22 → ofGaps 22 13 [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0] r = wordA5.getD r 0) ∧
    (∀ r, r < 22 → ofGaps 22 13 [3, 2, 3, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] r = wordB5.getD r 0) := by decide +kernel

theorem collision_5 :
    Stopped 22 (fun r => wordA5.getD r 0) ∧ Stopped 22 (fun r => wordB5.getD r 0) ∧
    F 22 (fun r => wordA5.getD r 0) = 161465220221 ∧ F 22 (fun r => wordB5.getD r 0) = 35940981785 ∧
    F 22 (fun r => wordA5.getD r 0) % 3 ^ 22 = F 22 (fun r => wordB5.getD r 0) % 3 ^ 22 ∧
    F 22 (fun r => wordA5.getD r 0) = F 22 (fun r => wordB5.getD r 0) + 4 * 3 ^ 22 := by
  unfold Stopped
  decide +kernel

end StoppedWordFSpacing
