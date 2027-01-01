import Collatz.Community.Ledger.FewEvenBlockRecursion

/-!
# The value set of the cell sums (critic-372 §4)

`T = Td 1` (`x ↦ x/2` for even `x`, `(3x+1)/2` for odd `x`) on `ℤ`. For a word `w`
(`true` = odd step) `cw w` is the Terras cell sum, so `2^h·T^h(u) = 3^b·u + cw (pw 1 u h)`
(`iterate_identity`), with `b` the number of odd steps among the first `h`.
`InS h b φ` : `φ` lies in the set `S_{h,b} = {cw w : |w| = h, #ones w = b}`.

* `pw_eq_iff_dvd` (Terras, divisibility form): `pw 1 u |w| = w ↔ 2^{|w|} ∣ 3^{#w}·u + cw w`.
  `exists_pw_eq`: every word occurs; `pw_eq_iff_modEq`: the starts with word `w` form exactly
  one residue class mod `2^{|w|}`; `cw_inj_modEq`: on words of the same length and number of
  ones, `cw` is injective mod `2^h` (so the `C(h,b)` cell sums are distinct mod `2^h`).
* `cell_iff` (i): if `2^h·v₁ = 3^b·v₀ + φ` (integers) then
  `(#ones (pw 1 v₀ h) = b ∧ v₁ = T^h v₀) ↔ φ ∈ S_{h,b}`; `cell_of_cw`: if `φ = cw w` then
  `pw 1 v₀ h = w` (so `v₀` is in the residue class of `w`) and `v₁ = T^h v₀`;
  `not_cell_of_not_mem` (ii): `φ ∉ S_{h,b}` ⇒ `(v₀, v₁)` is not a `T`-cell with `b` odd steps.
* `cell_iff_shift`: the same in critic-372's offset `u = x + 1`: if `2^h·u₁ = 3^b·u₀ + s` then
  `(#ones (pw 1 (u₀−1) h) = b ∧ u₁ − 1 = T^h(u₀ − 1)) ↔ ∃ w, |w| = h, #w = b, s = cw w + 2^h − 3^b`.
* `chain_iff` (iii): for `2^h·v_{j+1} = 3^b·v_j + φ_j` (`j < m`):
  `(∀ j < m, φ_j ∈ S_{h,b}) ↔ (∀ j ≤ m, v_j = T^{hj} v₀) ∧ (every cell has b odd steps)`;
  `chain_iff_shift` in the offset `u = x + 1`; `chain_cong` (chain Terras):
  two such chains with the same data `φ` have `v₀ ≡ v₀' (mod 2^{hm})`.
-/

namespace CollatzConjecture.Ledger.CellValueSet

open CollatzConjecture.Ledger.OffCoherentDecay (cw Td pw pw_length iterate_identity)
open CollatzConjecture.Ledger.BlockTwoCollisions (isCoprime_three_two)
open CollatzConjecture.Ledger.FewEvenBlockRecursion (pw_add)

/-- `φ ∈ S_{h,b}`: `φ` is the cell sum of a word of length `h` with `b` odd steps. -/
def InS (h b : ℕ) (φ : ℤ) : Prop :=
  ∃ w : List Bool, w.length = h ∧ w.count true = b ∧ cw w = φ

lemma two_dvd_of_dvd_three_pow_mul {k : ℕ} {a : ℤ} (h : (2 : ℤ) ∣ 3 ^ k * a) : (2 : ℤ) ∣ a := by
  have hc : IsCoprime ((2 : ℤ) ^ 1) (3 ^ k) := (isCoprime_three_two k 1).symm
  rw [pow_one] at hc
  exact hc.dvd_of_dvd_mul_left h

lemma pow_dvd_of_dvd_three_pow_mul {k n : ℕ} {a : ℤ} (h : (2 : ℤ) ^ n ∣ 3 ^ k * a) :
    (2 : ℤ) ^ n ∣ a :=
  (isCoprime_three_two k n).symm.dvd_of_dvd_mul_left h

/-- **Terras, divisibility form (hard direction).** -/
theorem pw_eq_of_dvd : ∀ (w : List Bool) (u : ℤ),
    (2 : ℤ) ^ w.length ∣ 3 ^ w.count true * u + cw w → pw 1 u w.length = w
  | [], _, _ => rfl
  | false :: w, u, h => by
    have e1 : (false :: w).count true = w.count true := by simp
    have e2 : cw (false :: w) = 2 * cw w := by simp [cw]
    have e3 : (false :: w).length = w.length + 1 := rfl
    rw [e1, e2, e3] at h
    have h2 : (2 : ℤ) ∣ 3 ^ w.count true * u := by
      have h1 : (2 : ℤ) ∣ 3 ^ w.count true * u + 2 * cw w :=
        (dvd_pow_self 2 (Nat.succ_ne_zero _)).trans h
      have := dvd_sub h1 (dvd_mul_right 2 (cw w))
      simpa using this
    obtain ⟨c, rfl⟩ := two_dvd_of_dvd_three_pow_mul h2
    have hT : Td 1 (2 * c) = c := by unfold Td; simp
    have h' : (2 : ℤ) ^ w.length ∣ 3 ^ w.count true * c + cw w := by
      rw [pow_succ'] at h
      have e : 3 ^ w.count true * (2 * c) + 2 * cw w = 2 * (3 ^ w.count true * c + cw w) := by
        ring
      rw [e] at h
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).1 h
    have ih := pw_eq_of_dvd w c h'
    show decide ((2 * c) % 2 = 1) :: pw 1 (Td 1 (2 * c)) w.length = false :: w
    rw [hT, ih]
    simp
  | true :: w, u, h => by
    have e1 : (true :: w).count true = w.count true + 1 := by simp
    have e2 : cw (true :: w) = 3 ^ w.count true + 2 * cw w := by simp [cw]
    have e3 : (true :: w).length = w.length + 1 := rfl
    rw [e1, e2, e3] at h
    have h2 : (2 : ℤ) ∣ 3 ^ w.count true * (3 * u + 1) := by
      have h1 : (2 : ℤ) ∣ 3 ^ (w.count true + 1) * u + (3 ^ w.count true + 2 * cw w) :=
        (dvd_pow_self 2 (Nat.succ_ne_zero _)).trans h
      have := dvd_sub h1 (dvd_mul_right 2 (cw w))
      have e : 3 ^ (w.count true + 1) * u + (3 ^ w.count true + 2 * cw w) - 2 * cw w =
          3 ^ w.count true * (3 * u + 1) := by ring
      rwa [e] at this
    obtain ⟨c, hc⟩ := two_dvd_of_dvd_three_pow_mul h2
    have hu : u % 2 = 1 := by omega
    have hT : Td 1 u = c := by unfold Td; split_ifs <;> omega
    have h' : (2 : ℤ) ^ w.length ∣ 3 ^ w.count true * c + cw w := by
      rw [pow_succ'] at h
      have e : 3 ^ (w.count true + 1) * u + (3 ^ w.count true + 2 * cw w) =
          2 * (3 ^ w.count true * c + cw w) := by
        rw [pow_succ]; linear_combination (3 : ℤ) ^ w.count true * hc
      rw [e] at h
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).1 h
    have ih := pw_eq_of_dvd w c h'
    show decide (u % 2 = 1) :: pw 1 (Td 1 u) w.length = true :: w
    rw [hT, ih]
    simp [hu]

/-- Easy direction (from the orbit identity). -/
theorem dvd_of_pw_eq {w : List Bool} {u : ℤ} (h : pw 1 u w.length = w) :
    (2 : ℤ) ^ w.length ∣ 3 ^ w.count true * u + cw w := by
  have i := iterate_identity (d := 1) (by norm_num) w.length u
  rw [h, one_mul] at i
  exact ⟨_, i.symm⟩

/-- **Terras, divisibility form.** -/
theorem pw_eq_iff_dvd (w : List Bool) (u : ℤ) :
    pw 1 u w.length = w ↔ (2 : ℤ) ^ w.length ∣ 3 ^ w.count true * u + cw w :=
  ⟨dvd_of_pw_eq, pw_eq_of_dvd w u⟩

/-- Every parity word occurs. -/
theorem exists_pw_eq (w : List Bool) : ∃ u : ℤ, pw 1 u w.length = w := by
  obtain ⟨a, c, hac⟩ := isCoprime_three_two (w.count true) w.length
  refine ⟨-a * cw w, pw_eq_of_dvd w _ ⟨cw w * c, ?_⟩⟩
  linear_combination (-cw w) * hac

/-- The starts with parity word `w` are exactly one residue class mod `2^{|w|}`. -/
theorem pw_eq_iff_modEq {w : List Bool} {u u' : ℤ} (hu : pw 1 u w.length = w) :
    pw 1 u' w.length = w ↔ u' ≡ u [ZMOD 2 ^ w.length] := by
  have d := dvd_of_pw_eq hu
  rw [pw_eq_iff_dvd, Int.modEq_iff_dvd]
  constructor
  · intro d'
    apply pow_dvd_of_dvd_three_pow_mul (k := w.count true)
    have := dvd_sub d d'
    have e : 3 ^ w.count true * u + cw w - (3 ^ w.count true * u' + cw w) =
        3 ^ w.count true * (u - u') := by ring
    rwa [e] at this
  · intro d'
    have := dvd_sub d (dvd_mul_of_dvd_right d' (3 ^ w.count true))
    have e : 3 ^ w.count true * u + cw w - 3 ^ w.count true * (u - u') =
        3 ^ w.count true * u' + cw w := by ring
    rwa [e] at this

/-- Cell sums of distinct words of the same length and number of ones are distinct mod `2^h`. -/
theorem cw_inj_modEq {w w' : List Bool} (hl : w.length = w'.length)
    (hc : w.count true = w'.count true) (hm : cw w ≡ cw w' [ZMOD 2 ^ w.length]) : w = w' := by
  obtain ⟨u, hu⟩ := exists_pw_eq w
  have d := dvd_of_pw_eq hu
  have d' : (2 : ℤ) ^ w'.length ∣ 3 ^ w'.count true * u + cw w' := by
    rw [← hl, ← hc]
    have := dvd_add d (Int.modEq_iff_dvd.1 hm)
    have e : 3 ^ w.count true * u + cw w + (cw w' - cw w) = 3 ^ w.count true * u + cw w' := by
      ring
    rwa [e] at this
  have h1 := pw_eq_of_dvd w' u d'
  rw [← hl, hu] at h1
  exact h1

theorem cw_inj {w w' : List Bool} (hl : w.length = w'.length)
    (hc : w.count true = w'.count true) (he : cw w = cw w') : w = w' :=
  cw_inj_modEq hl hc (by rw [he])

/-- **(i) The value-set criterion for one cell.** -/
theorem cell_iff {h b : ℕ} {v₀ v₁ φ : ℤ} (hrel : 2 ^ h * v₁ = 3 ^ b * v₀ + φ) :
    ((pw 1 v₀ h).count true = b ∧ v₁ = (Td 1)^[h] v₀) ↔ InS h b φ := by
  constructor
  · rintro ⟨hb, hv⟩
    refine ⟨pw 1 v₀ h, pw_length _ _ _, hb, ?_⟩
    have i := iterate_identity (d := 1) (by norm_num) h v₀
    rw [← hv, hb] at i
    linarith
  · rintro ⟨w, rfl, rfl, rfl⟩
    have hw := pw_eq_of_dvd w v₀ ⟨v₁, hrel.symm⟩
    refine ⟨by rw [hw], ?_⟩
    have i := iterate_identity (d := 1) (by norm_num) w.length v₀
    rw [hw, one_mul, ← hrel] at i
    exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)) i).symm

/-- If the cell sum is `cw w`, then `v₀` has parity word `w` (its residue class mod `2^h` is the
one of `w`) and `v₁ = T^h v₀`. -/
theorem cell_of_cw {w : List Bool} {v₀ v₁ : ℤ}
    (hrel : 2 ^ w.length * v₁ = 3 ^ w.count true * v₀ + cw w) :
    pw 1 v₀ w.length = w ∧ v₁ = (Td 1)^[w.length] v₀ := by
  have hw := pw_eq_of_dvd w v₀ ⟨v₁, hrel.symm⟩
  exact ⟨hw, ((cell_iff hrel).2 ⟨w, rfl, rfl, rfl⟩).2⟩

/-- **(ii)** A cell sum outside `S_{h,b}` is not a `T`-cell with `b` odd steps. -/
theorem not_cell_of_not_mem {h b : ℕ} {v₀ v₁ φ : ℤ} (hrel : 2 ^ h * v₁ = 3 ^ b * v₀ + φ)
    (hφ : ¬ InS h b φ) : ¬ ((pw 1 v₀ h).count true = b ∧ v₁ = (Td 1)^[h] v₀) :=
  fun hc => hφ ((cell_iff hrel).1 hc)

/-- (i) in the offset `u = x + 1` of critic-371/372: the cell sum is `s = cw w + 2^h − 3^b`. -/
theorem cell_iff_shift {h b : ℕ} {u₀ u₁ s : ℤ} (hrel : 2 ^ h * u₁ = 3 ^ b * u₀ + s) :
    ((pw 1 (u₀ - 1) h).count true = b ∧ u₁ - 1 = (Td 1)^[h] (u₀ - 1)) ↔
      ∃ w : List Bool, w.length = h ∧ w.count true = b ∧ s = cw w + 2 ^ h - 3 ^ b := by
  have hrel' : 2 ^ h * (u₁ - 1) = 3 ^ b * (u₀ - 1) + (s - 2 ^ h + 3 ^ b) := by
    linear_combination hrel
  rw [cell_iff hrel']
  constructor
  · rintro ⟨w, h1, h2, h3⟩; exact ⟨w, h1, h2, by linarith⟩
  · rintro ⟨w, h1, h2, h3⟩; exact ⟨w, h1, h2, by linarith⟩

/-- **(iii) Chained version.** -/
theorem chain_iff {h b m : ℕ} {v φ : ℕ → ℤ}
    (hrel : ∀ j < m, 2 ^ h * v (j + 1) = 3 ^ b * v j + φ j) :
    (∀ j < m, InS h b (φ j)) ↔
      (∀ j ≤ m, v j = (Td 1)^[h * j] (v 0)) ∧
        (∀ j < m, (pw 1 ((Td 1)^[h * j] (v 0)) h).count true = b) := by
  constructor
  · intro hS
    have hv : ∀ j ≤ m, v j = (Td 1)^[h * j] (v 0) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hc := (cell_iff (hrel j (by omega))).2 (hS j (by omega))
        rw [hc.2, ih (by omega), show h * (j + 1) = h + h * j by ring,
          Function.iterate_add_apply]
    refine ⟨hv, fun j hj => ?_⟩
    have hc := (cell_iff (hrel j hj)).2 (hS j hj)
    rw [← hv j hj.le]
    exact hc.1
  · rintro ⟨hv, hb⟩ j hj
    apply (cell_iff (hrel j hj)).1
    refine ⟨by rw [hv j hj.le]; exact hb j hj, ?_⟩
    rw [hv (j + 1) hj, hv j hj.le, show h * (j + 1) = h + h * j by ring,
      Function.iterate_add_apply]

/-- (iii) in the offset `u = x + 1`: `u_j − 1 = T^{hj}(u₀ − 1)` for all `j ≤ m` iff every cell sum
`s_j` lies in `{cw w + 2^h − 3^b}`. -/
theorem chain_iff_shift {h b m : ℕ} {u s : ℕ → ℤ}
    (hrel : ∀ j < m, 2 ^ h * u (j + 1) = 3 ^ b * u j + s j) :
    (∀ j < m, ∃ w : List Bool, w.length = h ∧ w.count true = b ∧ s j = cw w + 2 ^ h - 3 ^ b) ↔
      (∀ j ≤ m, u j - 1 = (Td 1)^[h * j] (u 0 - 1)) ∧
        (∀ j < m, (pw 1 ((Td 1)^[h * j] (u 0 - 1)) h).count true = b) := by
  have hrel' : ∀ j < m, 2 ^ h * (u (j + 1) - 1) = 3 ^ b * (u j - 1) + (s j - 2 ^ h + 3 ^ b) :=
    fun j hj => by linear_combination hrel j hj
  rw [← chain_iff (v := fun j => u j - 1) hrel']
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨w, h1, h2, h3⟩; exact ⟨w, h1, h2, by linarith⟩
  · rintro ⟨w, h1, h2, h3⟩; exact ⟨w, h1, h2, by linarith⟩

/-- **Chain Terras.** Two chains whose cell sums are the same elements of `S_{h,b}` agree on the
first `hm` parities, hence `v₀ ≡ v₀' (mod 2^{hm})`. -/
theorem chain_pw_eq {h b m : ℕ} {v v' φ : ℕ → ℤ}
    (hrel : ∀ j < m, 2 ^ h * v (j + 1) = 3 ^ b * v j + φ j)
    (hrel' : ∀ j < m, 2 ^ h * v' (j + 1) = 3 ^ b * v' j + φ j)
    (hS : ∀ j < m, InS h b (φ j)) : pw 1 (v 0) (h * m) = pw 1 (v' 0) (h * m) := by
  have hv := ((chain_iff hrel).1 hS).1
  have hv' := ((chain_iff hrel').1 hS).1
  have key : ∀ j ≤ m, pw 1 (v 0) (h * j) = pw 1 (v' 0) (h * j) := by
    intro j
    induction j with
    | zero => intro _; simp [pw]
    | succ j ih =>
      intro hj
      obtain ⟨w, hl, hc, hφ⟩ := hS j (by omega)
      have r1 : 2 ^ w.length * v (j + 1) = 3 ^ w.count true * v j + cw w := by
        rw [hl, hc, hφ]; exact hrel j (by omega)
      have r2 : 2 ^ w.length * v' (j + 1) = 3 ^ w.count true * v' j + cw w := by
        rw [hl, hc, hφ]; exact hrel' j (by omega)
      have p1 := (cell_of_cw r1).1
      have p2 := (cell_of_cw r2).1
      rw [hl, hv j (by omega)] at p1
      rw [hl, hv' j (by omega)] at p2
      rw [show h * (j + 1) = h * j + h by ring, pw_add, pw_add, ih (by omega), p1, p2]
  exact key m le_rfl

theorem chain_cong {h b m : ℕ} {v v' φ : ℕ → ℤ}
    (hrel : ∀ j < m, 2 ^ h * v (j + 1) = 3 ^ b * v j + φ j)
    (hrel' : ∀ j < m, 2 ^ h * v' (j + 1) = 3 ^ b * v' j + φ j)
    (hS : ∀ j < m, InS h b (φ j)) : v 0 ≡ v' 0 [ZMOD 2 ^ (h * m)] := by
  have e := chain_pw_eq hrel hrel' hS
  have hl : (pw 1 (v' 0) (h * m)).length = h * m := pw_length _ _ _
  have h1 : pw 1 (v' 0) (pw 1 (v' 0) (h * m)).length = pw 1 (v' 0) (h * m) := by rw [hl]
  have h2 : pw 1 (v 0) (pw 1 (v' 0) (h * m)).length = pw 1 (v' 0) (h * m) := by rw [hl, e]
  have := (pw_eq_iff_modEq h1).1 h2
  rwa [hl] at this

end CollatzConjecture.Ledger.CellValueSet
