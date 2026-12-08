import Collatz.Ledger.BasinDensityBridge
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.ShortcutForkFirstContact

/-! # Tripling from the three lowest valuations in the even comparison -/

namespace CollatzConjecture

open Function

private abbrev EvenComparison (P : ℕ → Prop) :=
  ∀ u : ℕ, u % 3 = 1 → ¬8 ∣ u → (P u ↔ P (9 * u + 1))

private abbrev UnitOneTripling (P : ℕ → Prop) :=
  ∀ r : ℕ, Odd r → r % 3 = 1 → (P r ↔ P (3 * r))

private abbrev OneOddStepTripling (P : ℕ → Prop) :=
  ∀ r : ℕ, r % 4 = 1 → r % 3 = 1 → (P r ↔ P (3 * r))

private theorem evenTripling_restrict {P : ℕ → Prop} (ht : UnitOneTripling P) :
    OneOddStepTripling P := by
  intro r hr h3
  exact ht r (by rw [Nat.odd_iff]; omega) h3

private theorem evenTripling_iterate {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k a b : ℕ} (h : shortcutStep^[k] a = b) : P a ↔ P b := by
  subst b
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem evenTripling_halve {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k a : ℕ) : P (2 ^ k * a) ↔ P a :=
  evenTripling_iterate hp (shortcutFork_halvings k a)

private theorem evenTripling_odd {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {a : ℕ} (ha : Odd a) : P a ↔ P (3 * a + 1) := by
  have hao := Nat.odd_iff.mp ha
  have he : Even (3 * a + 1) := by rw [Nat.even_iff]; omega
  have h : shortcutStep a = shortcutStep (3 * a + 1) := by
    simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ha), ite_eq_left he]
  have hfirst := hp a
  rw [h] at hfirst
  exact hfirst.trans (hp (3 * a + 1)).symm

private theorem evenTripling_odd_step {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {a b : ℕ} (ha : Odd a) (hab : 3 * a + 1 = 2 * b) : P a ↔ P b := by
  rw [← show shortcutStep a = b by rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ha), hab]; omega]
  exact hp a

private theorem evenTripling_odd_sibling {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {a : ℕ} (ha : Odd a) : P a ↔ P (4 * a + 1) := by
  have hb : Odd (4 * a + 1) := by rw [Nat.odd_iff]; omega
  have h := evenTripling_odd hp hb
  rw [show 3 * (4 * a + 1) + 1 = 2 ^ 2 * (3 * a + 1) by ring] at h
  exact (evenTripling_odd hp ha).trans (h.trans (evenTripling_halve hp 2 (3 * a + 1))).symm

private theorem evenTripling_one {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hc : EvenComparison P) {a : ℕ} (ha : Odd a) (ha3 : a % 3 = 1) : P a ↔ P (3 * a) := by
  have ha2 := Nat.odd_iff.mp ha
  have hodd : Odd (3 * a) := by rw [Nat.odd_iff]; omega
  exact (hc a ha3 (by rw [Nat.dvd_iff_mod_eq_zero]; omega)).trans
    (by simpa only [show 3 * (3 * a) + 1 = 9 * a + 1 by ring] using (evenTripling_odd hp hodd).symm)

private theorem evenTripling_two_comparison_right {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (a : ℕ) : P (9 * (2 * a) + 1) ↔ P (27 * a + 2) := by
  have hodd : Odd (9 * (2 * a) + 1) := by rw [Nat.odd_iff]; omega
  exact evenTripling_odd_step hp hodd (by ring)

private theorem evenTripling_two_shift {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hc : EvenComparison P) {a : ℕ} (ha : Odd a) (ha3 : a % 3 = 2) : P a ↔ P (27 * a + 2) := by
  have ha2 := Nat.odd_iff.mp ha
  exact (evenTripling_halve hp 1 a).symm.trans
    ((hc (2 * a) (by omega) (by rw [Nat.dvd_iff_mod_eq_zero]; omega)).trans
      (evenTripling_two_comparison_right hp a))

private theorem evenTripling_nine_comparison_right {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {a : ℕ} (ha : Odd a) :
    P (9 * (4 * a) + 1) ↔ P (9 * a) := by
  have ha2 := Nat.odd_iff.mp ha
  have hodd : Odd (9 * (4 * a) + 1) := by rw [Nat.odd_iff]; omega
  have hb : Odd (9 * a) := by rw [Nat.odd_iff]; omega
  have h := evenTripling_odd_step hp hodd (b := 2 * (3 * (9 * a) + 1)) (by ring)
  exact h.trans ((evenTripling_halve hp 1 _).trans (evenTripling_odd hp hb).symm)

private theorem evenTripling_one_nine {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hc : EvenComparison P) {a : ℕ} (ha : Odd a) (ha3 : a % 3 = 1) : P a ↔ P (9 * a) := by
  have ha2 := Nat.odd_iff.mp ha
  calc
    P a ↔ P (4 * a) := (evenTripling_halve hp 2 a).symm
    _ ↔ P (9 * (4 * a) + 1) := hc _ (by omega) (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    _ ↔ P (9 * a) := evenTripling_nine_comparison_right hp ha

private theorem evenTripling_two {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hc : EvenComparison P) {m : ℕ} (hm : Odd m) (hm3 : m % 3 = 2) : P m ↔ P (3 * m) := by
  have hm2 := Nat.odd_iff.mp hm
  have h₁ : Odd (3 * m) := by rw [Nat.odd_iff]; omega
  have h₂ : Odd (12 * m + 1) := by rw [Nat.odd_iff]; omega
  have h₃ : Odd (9 * (12 * m + 1)) := by rw [Nat.odd_iff]; omega
  have h₄ : Odd (27 * m + 2) := by rw [Nat.odd_iff]; omega
  symm
  calc
    P (3 * m) ↔ P (12 * m + 1) := by
      simpa only [show 4 * (3 * m) + 1 = 12 * m + 1 by ring] using evenTripling_odd_sibling hp h₁
    _ ↔ P (9 * (12 * m + 1)) := evenTripling_one_nine hp hc h₂ (by omega)
    _ ↔ P (3 * (9 * (12 * m + 1)) + 1) := evenTripling_odd hp h₃
    _ ↔ P (3 * (27 * m + 2) + 1) := by
      rw [show 3 * (9 * (12 * m + 1)) + 1 = 2 ^ 2 * (3 * (27 * m + 2) + 1) by ring]
      exact evenTripling_halve hp 2 _
    _ ↔ P (27 * m + 2) := (evenTripling_odd hp h₄).symm
    _ ↔ P m := (evenTripling_two_shift hp hc hm hm3).symm

private theorem evenTripling_shift_eq_nine_of_three_mod_four {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (ht : UnitOneTripling P) {m : ℕ}
    (hm : Odd m) (hm4 : m % 4 = 3) : P (27 * m + 2) ↔ P (9 * m) := by
  have hm2 := Nat.odd_iff.mp hm
  let x := (27 * m + 1) / 2
  have hx : 27 * m + 1 = 2 * x := by dsimp only [x]; omega
  have hxo : Odd x := by rw [Nat.odd_iff]; omega
  have h₁ : Odd (9 * m) := by rw [Nat.odd_iff]; omega
  have h₂ : Odd (18 * m + 1) := by rw [Nat.odd_iff]; omega
  have h₃ : Odd (3 * (18 * m + 1)) := by rw [Nat.odd_iff]; omega
  calc
    P (27 * m + 2) ↔ P (18 * m + 1) := (evenTripling_odd_step hp h₂ (by ring)).symm
    _ ↔ P (3 * (18 * m + 1)) := ht _ h₂ (by omega)
    _ ↔ P (3 * (3 * (18 * m + 1)) + 1) := evenTripling_odd hp h₃
    _ ↔ P (3 * x + 1) := by
      rw [show 3 * (3 * (18 * m + 1)) + 1 = 2 ^ 2 * (3 * x + 1) by omega]
      exact evenTripling_halve hp 2 _
    _ ↔ P x := (evenTripling_odd hp hxo).symm
    _ ↔ P (9 * m) := (evenTripling_odd_step hp h₁ (by omega)).symm

private theorem evenTripling_shift_eq_nine_of_one_mod_eight {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {m : ℕ}
    (hm : Odd m) (hm8 : m % 8 = 1) : P (27 * m + 2) ↔ P (9 * m) := by
  have hm2 := Nat.odd_iff.mp hm
  let a := (27 * m + 1) / 4
  have ha : 27 * m + 1 = 4 * a := by dsimp only [a]; omega
  have hao : Odd a := by rw [Nat.odd_iff]; omega
  have ho : Odd (9 * m) := by rw [Nat.odd_iff]; omega
  calc
    P (27 * m + 2) ↔ P a := by
      rw [show 27 * m + 2 = 4 * a + 1 by omega]
      exact (evenTripling_odd_sibling hp hao).symm
    _ ↔ P (3 * (9 * m) + 1) := by
      rw [show 3 * (9 * m) + 1 = 2 ^ 2 * a by omega]
      exact (evenTripling_halve hp 2 a).symm
    _ ↔ P (9 * m) := (evenTripling_odd hp ho).symm

private theorem evenTripling_comparison_of_tripling {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {a : ℕ}
    (ha : Odd a) (ht : P a ↔ P (3 * a)) : P a ↔ P (9 * a + 1) := by
  have ha2 := Nat.odd_iff.mp ha
  have hodd : Odd (3 * a) := by rw [Nat.odd_iff]; omega
  simpa only [show 3 * (3 * a) + 1 = 9 * a + 1 by ring]
    using ht.trans (evenTripling_odd hp hodd)

private theorem evenTripling_gap_of_tripling {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {a : ℕ}
    (ha : Odd a) (ht : P a ↔ P (3 * a)) : P (2 * a) ↔ P (9 * (2 * a) + 2) := by
  rw [show 9 * (2 * a) + 2 = 2 ^ 1 * (9 * a + 1) by ring]
  exact (evenTripling_halve hp 1 a).trans
    ((evenTripling_comparison_of_tripling hp ha ht).trans (evenTripling_halve hp 1 _).symm)

private theorem evenTripling_positive_phase_links {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {q : ℕ} (hqo : Odd q)
    (ht₁ : P (1 + 16 * q) ↔ P (3 * (1 + 16 * q)))
    (ht₂ : P (1 + 32 * q) ↔ P (3 * (1 + 32 * q))) :
    (P (3 * q) ↔ P (27 * q + 2)) ∧ (P (27 * q + 2) ↔ P (9 * q)) := by
  have hq2 := Nat.odd_iff.mp hqo
  have hlo : shortcutStep^[4] (1 + 16 * q) = 1 + 9 * q := by
    rw [show 16 * q = 2 ^ 4 * q by norm_num, shortcutIterate_add_pow,
      show shortcutStep^[4] 1 = 1 by decide, show shortcutSlope 4 1 = 9 by decide]
  have hhi : shortcutStep^[4] (9 * (1 + 16 * q) + 1) = 2 + 27 * q := by
    rw [show 9 * (1 + 16 * q) + 1 = 10 + 2 ^ 4 * (9 * q) by ring,
      shortcutIterate_add_pow, show shortcutStep^[4] 10 = 2 by decide,
      show shortcutSlope 4 10 = 3 by decide]
    ring
  have hlo' : shortcutStep^[5] (1 + 32 * q) = 2 + 27 * q := by
    rw [show 32 * q = 2 ^ 5 * q by norm_num, shortcutIterate_add_pow,
      show shortcutStep^[5] 1 = 2 by decide, show shortcutSlope 5 1 = 27 by decide]
  have hhi' : shortcutStep^[5] (9 * (1 + 32 * q) + 1) = 1 + 27 * q := by
    rw [show 9 * (1 + 32 * q) + 1 = 10 + 2 ^ 5 * (9 * q) by ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 10 = 1 by decide,
      show shortcutSlope 5 10 = 3 by decide]
    ring
  have h₁ := evenTripling_comparison_of_tripling hp (a := 1 + 16 * q)
    (by rw [Nat.odd_iff]; omega) ht₁
  have h₂ := evenTripling_comparison_of_tripling hp (a := 1 + 32 * q)
    (by rw [Nat.odd_iff]; omega) ht₂
  have h₃ : Odd (3 * q) := by rw [Nat.odd_iff]; omega
  have h₄ : Odd (9 * q) := by rw [Nat.odd_iff]; omega
  constructor
  · calc
      P (3 * q) ↔ P (1 + 9 * q) := by
        simpa only [show 3 * (3 * q) + 1 = 1 + 9 * q by ring] using (evenTripling_odd hp h₃)
      _ ↔ P (1 + 16 * q) := (evenTripling_iterate hp hlo).symm
      _ ↔ P (9 * (1 + 16 * q) + 1) := h₁
      _ ↔ P (27 * q + 2) := by simpa only [Nat.add_comm] using evenTripling_iterate hp hhi
  · calc
      P (27 * q + 2) ↔ P (1 + 32 * q) := by
        simpa only [Nat.add_comm] using (evenTripling_iterate hp hlo').symm
      _ ↔ P (9 * (1 + 32 * q) + 1) := h₂
      _ ↔ P (1 + 27 * q) := evenTripling_iterate hp hhi'
      _ ↔ P (9 * q) := by
        simpa only [show 3 * (9 * q) + 1 = 1 + 27 * q by ring] using (evenTripling_odd hp h₄).symm

private theorem evenTripling_positive_phases {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (ht : OneOddStepTripling P) {q : ℕ}
    (hqo : Odd q) (hq3 : 3 ∣ q) :
    (P (3 * q) ↔ P (27 * q + 2)) ∧ (P (27 * q + 2) ↔ P (9 * q)) := by
  have hq := Nat.mod_eq_zero_of_dvd hq3
  exact evenTripling_positive_phase_links hp hqo
    (ht _ (by omega) (by omega)) (ht _ (by omega) (by omega))

/-- Three even comparison depths give the tripling equivalences used in the descent argument. -/
theorem shortcutInvariant_tripling_of_evenComparisons {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hc : ∀ u : ℕ, u % 3 = 1 → ¬8 ∣ u → (P u ↔ P (9 * u + 1)))
    {q : ℕ} (hq : Odd q) (hq8 : q % 8 ≠ 7) : P q ↔ P (3 * q) := by
  have ht : UnitOneTripling P := fun _ h₁ h₂ => evenTripling_one hp hc h₁ h₂
  by_cases hq3 : 3 ∣ q
  · obtain ⟨m, rfl⟩ := hq3
    have hq2 := Nat.odd_iff.mp hq
    have hm : Odd m := by rw [Nat.odd_iff]; omega
    by_cases hm3 : 3 ∣ m
    · have hphase := evenTripling_positive_phases hp (evenTripling_restrict ht) hm hm3
      simpa only [show ∀ x : ℕ, 3 * (3 * x) = 9 * x by intro x; ring] using hphase.1.trans hphase.2
    · have hmne : m % 3 ≠ 0 := by rwa [Nat.dvd_iff_mod_eq_zero] at hm3
      have hphase : P (3 * m) ↔ P (9 * m) := by
        by_cases h : m % 3 = 1
        · exact (evenTripling_one hp hc hm h).symm.trans (evenTripling_one_nine hp hc hm h)
        · have hm₂ : m % 3 = 2 := by omega
          have hfirst := (evenTripling_two hp hc hm hm₂).symm.trans (evenTripling_two_shift hp hc hm hm₂)
          by_cases hm4 : m % 4 = 3
          · exact hfirst.trans (evenTripling_shift_eq_nine_of_three_mod_four hp ht hm hm4)
          · exact hfirst.trans (evenTripling_shift_eq_nine_of_one_mod_eight hp hm (by omega))
      simpa only [show ∀ x : ℕ, 3 * (3 * x) = 9 * x by intro x; ring] using hphase
  · have hqne : q % 3 ≠ 0 := by rwa [Nat.dvd_iff_mod_eq_zero] at hq3
    by_cases h : q % 3 = 1
    · exact evenTripling_one hp hc hq h
    · exact evenTripling_two hp hc hq (by omega)

/-- The smaller-start routes with tripling charges use only odd cofactors outside `7 mod 8`. -/
theorem shortcutInvariant_for_pos_of_tripling {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (h₁ : P 1)
    (htrip : ∀ q : ℕ, Odd q → q % 8 ≠ 7 → P q → P (3 * q))
    {n : ℕ} (hn : 0 < n) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · simpa only [h] using h₁
    by_cases hne : Even n
    · let a := n / 2
      have he := Nat.even_iff.mp hne
      have ha : n = 2 * a := by dsimp only [a]; omega
      rw [ha]
      exact (evenTripling_halve hp 1 a).mpr (ih a (by omega) (by omega))
    have hno := Nat.not_even_iff_odd.mp hne
    have hn2 := Nat.odd_iff.mp hno
    by_cases h4 : n % 4 = 1
    · let a := (3 * n + 1) / 4
      have ha : 3 * n + 1 = 4 * a := by dsimp only [a]; omega
      have h := evenTripling_odd hp hno
      rw [ha] at h
      exact h.mpr ((evenTripling_halve hp 2 a).mpr (ih a (by omega) (by omega)))
    have hn4 : n % 4 = 3 := by omega
    by_cases hz : n % 3 = 0
    · let a := n / 3
      have ha : n = 3 * a := by dsimp only [a]; omega
      rw [ha]
      exact htrip a (by rw [Nat.odd_iff]; omega) (by omega) (ih a (by omega) (by omega))
    by_cases ht : n % 3 = 2
    · let a := n / 3
      have hs : 3 * (2 * a + 1) + 1 = 2 * n := by dsimp only [a]; omega
      have ho : Odd (2 * a + 1) := by rw [Nat.odd_iff]; omega
      exact (evenTripling_odd_step hp ho hs).mp (ih _ (by omega) (by omega))
    let t := n / 18
    have hforms : n = 18 * t + 13 ∨ n = 18 * t + 7 ∨ n = 18 * t + 1 := by
      dsimp only [t]
      omega
    rcases hforms with h₁₃ | h₇ | h₁'
    · have hs : shortcutStep^[3] (16 * t + 11) = n := by
        rw [h₁₃, show 16 * t + 11 = 11 + 2 ^ 3 * (2 * t) by ring,
          shortcutIterate_add_pow, show shortcutStep^[3] 11 = 13 by decide,
          show shortcutSlope 3 11 = 9 by decide]
        ring
      exact (evenTripling_iterate hp hs).mp (ih _ (by omega) (by omega))
    · have hsource : P (3 * (8 * t + 3)) := htrip _ (by rw [Nat.odd_iff]; omega)
        (by omega) (ih _ (by omega) (by omega))
      have hs : shortcutStep^[2] (3 * (8 * t + 3)) = n := by
        rw [h₇, show 3 * (8 * t + 3) = 9 + 2 ^ 2 * (6 * t) by ring,
          shortcutIterate_add_pow, show shortcutStep^[2] 9 = 7 by decide,
          show shortcutSlope 2 9 = 3 by decide]
        ring
      exact (evenTripling_iterate hp hs).mp hsource
    · have htp : 0 < t := by omega
      have hsource : P (3 * (16 * t + 1)) := htrip _ (by rw [Nat.odd_iff]; omega)
        (by omega) (ih _ (by omega) (by omega))
      have hs : shortcutStep^[4] (3 * (16 * t + 1)) = 27 * t + 2 := by
        rw [show 3 * (16 * t + 1) = 3 + 2 ^ 4 * (3 * t) by ring,
          shortcutIterate_add_pow, show shortcutStep^[4] 3 = 2 by decide,
          show shortcutSlope 4 3 = 9 by decide]
        ring
      have hgoal := evenTripling_odd_step hp hno (b := 27 * t + 2) (by omega)
      exact hgoal.mpr ((evenTripling_iterate hp hs).mp hsource)

private theorem evenTripling_reachesOne_step (a : ℕ) : ReachesOne a ↔ ReachesOne (shortcutStep a) := by
  obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate 1 a
  rw [← show collatzStep^[k] a = shortcutStep a by simpa only [iterate_one] using hk]
  exact (reachesOne_iff_iterate k a).symm

/-- Agreement of convergence on `u, 9*u+1` for `u % 3 = 1` and `8 ∤ u`
implies the full positive-integer Collatz conjecture. -/
theorem collatz_of_evenComparisons_below_eight
    (hc : ∀ u : ℕ, u % 3 = 1 → ¬8 ∣ u → (ReachesOne u ↔ ReachesOne (9 * u + 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n :=
  shortcutInvariant_for_pos_of_tripling evenTripling_reachesOne_step ⟨0, rfl⟩
    (fun _ hq h₈ =>
      (shortcutInvariant_tripling_of_evenComparisons evenTripling_reachesOne_step hc hq h₈).mp) hn

/-- The same finite reduction with the boundedness label excludes divergence. -/
theorem noDivergentOrbit_of_evenComparisons_below_eight
    (hc : ∀ u : ℕ, u % 3 = 1 → ¬8 ∣ u → (HasBoundedOrbit u ↔ HasBoundedOrbit (9 * u + 1))) :
    NoDivergentOrbit := by
  have hp (a : ℕ) : HasBoundedOrbit a ↔ HasBoundedOrbit (shortcutStep a) :=
    hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 1) (u := 0) (by simp)
  intro n hn
  exact shortcutInvariant_for_pos_of_tripling hp
    (hasBoundedOrbit_of_repeatCheck (C := 4) (by decide : 0 < 1) (by decide))
    (fun _ hq h₈ => (shortcutInvariant_tripling_of_evenComparisons hp hc hq h₈).mp) hn

private theorem evenTripling_high_powers {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (ht : OneOddStepTripling P) {m : ℕ} (hm : Odd m) (d : ℕ) : P (3 ^ (d + 2) * m) ↔ P (9 * m) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let q := 3 ^ (d + 1) * m
    have hqo : Odd q := ((by decide : Odd (3 : ℕ)).pow).mul hm
    have hq3 : 3 ∣ q := by dsimp only [q]; rw [pow_succ', mul_assoc]; exact dvd_mul_right 3 _
    have h := evenTripling_positive_phases hp ht hqo hq3
    have hlo : 3 * q = 3 ^ (d + 2) * m := by dsimp only [q]; rw [pow_succ']; ring
    have hhi : 9 * q = 3 ^ (d + 1 + 2) * m := by dsimp only [q]; rw [pow_add]; ring
    rw [hlo, hhi] at h
    exact (h.1.trans h.2).symm.trans ih

private theorem evenTripling_positive_replay (k m : ℕ) :
    shortcutStep^[2 * k] (1 + 4 ^ k * m) = 1 + 3 ^ k * m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, iterate_add_apply,
      show 1 + 4 ^ (k + 1) * m = 1 + 2 ^ 2 * (4 ^ k * m) by rw [pow_succ]; ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
      show shortcutSlope 2 1 = 3 by decide,
      show 3 * (4 ^ k * m) = 4 ^ k * (3 * m) by ring, ih, pow_succ]
    ring

private theorem evenTripling_positive_replay_label {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {k e x : ℕ} (he : e ≤ 1) (hx : Odd x)
    (hphase : P (3 ^ (k + 2) * x) ↔ P (27 * (3 ^ (k + 1) * x) + 2)) :
    P (1 + 4 ^ (k + 3) * (2 ^ e * x)) ↔ P (3 ^ (k + 2) * x) := by
  apply (evenTripling_iterate hp (evenTripling_positive_replay (k + 3) (2 ^ e * x))).trans
  interval_cases e
  · have ho : Odd (3 ^ (k + 2) * x) := ((by decide : Odd (3 : ℕ)).pow).mul hx
    simpa [pow_succ' 3 (k + 2), Nat.mul_assoc, Nat.add_comm] using
      (evenTripling_odd hp ho).symm
  · have ho : Odd (1 + 3 ^ (k + 3) * (2 ^ 1 * x)) := by
      rw [Nat.odd_iff, show 1 + 3 ^ (k + 3) * (2 ^ 1 * x) =
        2 * (3 ^ (k + 3) * x) + 1 by ring]
      omega
    refine (evenTripling_odd_step hp ho ?_).trans hphase.symm
    have hpow : (3 : ℕ) ^ (k + 3) = 9 * 3 ^ (k + 1) := by
      rw [show k + 3 = 2 + (k + 1) by omega, pow_add]
      norm_num
    rw [hpow]
    ring

private theorem evenTripling_halving_first_three {k e x z : ℕ}
    (hz : 9 * z + 2 = 2 ^ (2 * k + 9 + e) * x) :
    shortcutStep^[3] z = 1 + 4 ^ (k + 3) * (2 ^ e * x) := by
  have heq : 9 * z + 2 = 8 * (4 ^ (k + 3) * (2 ^ e * x)) := by
    rw [hz, show 2 * k + 9 + e = 3 + 2 * (k + 3) + e by omega,
      pow_add, pow_add, pow_mul]
    norm_num
    ring
  rw [show z = 6 + 2 ^ 3 * (z / 8) by omega, shortcutIterate_add_pow,
    show shortcutStep^[3] 6 = 8 by decide, show shortcutSlope 3 6 = 9 by decide]
  omega

private theorem evenTripling_positive_halving_budget {J k e x z D C B : ℕ}
    (hx : 0 < x) (hz : D * z + C = B * (4 ^ k * (2 ^ e * x)))
    (hconstants : D * (2 + 64 * 3 ^ J) + C < B) :
    2 + 64 * (3 ^ (k + J) * x) < z := by
  have hbase : 0 < 4 ^ k * x := by positivity
  have hthree : 3 ^ k * x ≤ 4 ^ k * x :=
    Nat.mul_le_mul_right x (Nat.pow_le_pow_left (by decide) _)
  have htwo : 4 ^ k * x ≤ 4 ^ k * (2 ^ e * x) := by
    apply Nat.mul_le_mul_left
    have he : 0 < (2 : ℕ) ^ e := by positivity
    simpa using Nat.mul_le_mul_right x (Nat.succ_le_of_lt he)
  have hsmall : D * (2 + 64 * (3 ^ (k + J) * x)) + C < D * z + C := by
    calc
      D * (2 + 64 * (3 ^ (k + J) * x)) + C =
          D * 2 + C + (D * 64 * 3 ^ J) * (3 ^ k * x) := by rw [pow_add]; ring
      _ ≤ (D * 2 + C) * (4 ^ k * x) + (D * 64 * 3 ^ J) * (4 ^ k * x) := by
        apply Nat.add_le_add
        · simpa using Nat.mul_le_mul_left (D * 2 + C) (Nat.succ_le_of_lt hbase)
        · exact Nat.mul_le_mul_left _ hthree
      _ = (D * (2 + 64 * 3 ^ J) + C) * (4 ^ k * x) := by ring
      _ < B * (4 ^ k * x) := Nat.mul_lt_mul_of_pos_right hconstants hbase
      _ ≤ D * z + C := by rw [hz]; exact Nat.mul_le_mul_left B htwo
  by_contra! h
  exact (not_lt_of_ge (Nat.add_le_add_right (Nat.mul_le_mul_left D h) C)) hsmall

private theorem evenTripling_of_shortened_positive_halving {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {k e s x z w : ℕ} (he : e ≤ 1) (hxo : Odd x)
    (hw : 9 * w + 2 = 2 ^ (2 * k + 9 + e) * x) (hw3 : w % 3 = 2) (hwlt : w < z)
    (hstart : P z ↔ P (1 + 4 ^ (k + s + 3) * (2 ^ e * x)))
    (hupper : P (9 * w + 2) ↔ P (9 * z + 2))
    (hbudget : 2 + 64 * (3 ^ (k + s + 1) * x) < z)
    (hsmaller : ∀ a : ℕ, 2 * a < z → Odd a → a % 3 = 1 → (P a ↔ P (3 * a))) :
    P z ↔ P (9 * z + 2) := by
  have hw4 : w % 4 = 2 := by
    have hd : 4 ∣ 9 * w + 2 := by
      rw [hw, show 2 * k + 9 + e = 2 + (2 * k + 7 + e) by omega, pow_add, mul_assoc]
      exact dvd_mul_right 4 _
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  have hcomparison : P w ↔ P (9 * w + 2) := by
    let a := w / 2
    have ha : w = 2 * a := by dsimp [a]; omega
    have hao : Odd a := by rw [Nat.odd_iff]; omega
    have ht := hsmaller a (by omega) hao (by omega)
    rw [ha]
    exact evenTripling_gap_of_tripling hp hao ht
  have hlinks (q : ℕ) (hq : Odd q) (hq3 : 3 ∣ q) (hqb : q ≤ 3 ^ (k + s + 1) * x) :
      (P (3 * q) ↔ P (27 * q + 2)) ∧ (P (27 * q + 2) ↔ P (9 * q)) := by
    have hqmod := Nat.mod_eq_zero_of_dvd hq3
    exact evenTripling_positive_phase_links hp hq
      (hsmaller _ (by omega) (by rw [Nat.odd_iff]; omega) (by omega))
      (hsmaller _ (by omega) (by rw [Nat.odd_iff]; omega) (by omega))
  have hq (j : ℕ) (hj : j ≤ s) :
      (P (3 * (3 ^ (k + 1 + j) * x)) ↔ P (27 * (3 ^ (k + 1 + j) * x) + 2)) ∧
        (P (27 * (3 ^ (k + 1 + j) * x) + 2) ↔ P (9 * (3 ^ (k + 1 + j) * x))) := by
    refine hlinks _ (((by decide : Odd (3 : ℕ)).pow).mul hxo) ?_ ?_
    · rw [show k + 1 + j = 1 + (k + j) by omega, pow_add, pow_one, mul_assoc]
      exact dvd_mul_right 3 _
    · exact Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by omega) (by omega))
  have hchain (j : ℕ) (hj : j ≤ s) :
      P (3 ^ (k + 2) * x) ↔ P (3 ^ (k + 2 + j) * x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      apply (ih (by omega)).trans
      have hfirst : 3 ^ (k + 2 + j) * x = 3 * (3 ^ (k + 1 + j) * x) := by
        rw [show k + 2 + j = (k + 1 + j) + 1 by omega, pow_succ', mul_assoc]
      have hnext : 3 ^ (k + 2 + (j + 1)) * x = 9 * (3 ^ (k + 1 + j) * x) := by
        rw [show k + 2 + (j + 1) = 2 + (k + 1 + j) by omega, pow_add, mul_assoc]
        norm_num
      rw [hfirst, hnext]
      exact (hq j (by omega)).1.trans (hq j (by omega)).2
  have hphase (j : ℕ) (hj : j ≤ s) :
      P (3 ^ (k + 2 + j) * x) ↔ P (27 * (3 ^ (k + 1 + j) * x) + 2) := by
    rw [show k + 2 + j = (k + 1 + j) + 1 by omega, pow_succ', mul_assoc]
    exact (hq j hj).1
  have hl := (evenTripling_iterate hp (evenTripling_halving_first_three hw)).trans
    (evenTripling_positive_replay_label hp he hxo (by simpa using hphase 0 (Nat.zero_le _)))
  have hr := hstart.trans (evenTripling_positive_replay_label hp he hxo (by
    simpa only [show k + s + 2 = k + 2 + s by omega,
      show k + s + 1 = k + 1 + s by omega] using hphase s le_rfl))
  rw [show k + s + 2 = k + 2 + s by omega] at hr
  exact hr.trans ((hchain s le_rfl).symm.trans (hl.symm.trans (hcomparison.trans hupper)))

/-- A long initial halving run on the upper arm reduces to smaller unit-one tripling
comparisons, through the signed reference that reaches the positive cycle. -/
theorem shortcutInvariant_gapTwo_of_long_upper_halving {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ} (hz : z % 3 = 2)
    (hdiv : 2 ^ 27 ∣ 9 * z + 2)
    (hsmaller : ∀ a : ℕ, 2 * a < z → Odd a → a % 3 = 1 → (P a ↔ P (3 * a))) :
    P z ↔ P (9 * z + 2) := by
  obtain ⟨y, hy⟩ := hdiv
  obtain ⟨H, x, hfac, hxo⟩ := adaptive_exists_odd_part y (by omega)
  let k := H / 2
  let e := H % 2
  have he : e ≤ 1 := by dsimp [e]; omega
  have hH : H = 2 * k + e := by dsimp [k, e]; omega
  let A := 2 ^ (2 * k + 9 + e) * x
  have hA : 9 * z + 2 = 2 ^ 18 * A := by
    rw [hy, hfac, hH]
    dsimp only [A]
    rw [show 2 * k + 9 + e = 2 * k + e + 9 by omega, pow_add]
    rw [show (2 : ℕ) ^ 27 = 2 ^ 18 * 2 ^ 9 by norm_num]
    ring
  have hA27 : A % 27 = 20 := by
    have hmod : (2 ^ 18 * A) % 27 = A % 27 := by rw [Nat.mul_mod]; simp
    rw [← hA] at hmod
    omega
  let w := A / 9
  have hw : 9 * w + 2 = A := by dsimp [w]; omega
  have hzpart : 9 * z + 2 = 2 ^ (2 * (k + 9) + 9 + e) * x := by
    rw [hA, show 2 * (k + 9) + 9 + e = 18 + (2 * k + 9 + e) by omega, pow_add]
    exact (mul_assoc _ _ _).symm
  refine evenTripling_of_shortened_positive_halving hp (s := 9) he hxo hw (by omega) (by omega)
    (evenTripling_iterate hp (evenTripling_halving_first_three hzpart)) ?_ ?_ hsmaller
  · rw [hA, ← hw]
    exact (evenTripling_halve hp 18 _).symm
  · have hC : 9 * z + 2 = 2 ^ 27 * (4 ^ k * (2 ^ e * x)) := by
      rw [hy, hfac, hH, pow_add, pow_mul]
      norm_num
      ring
    exact evenTripling_positive_halving_budget (J := 10)
      (by have := Nat.odd_iff.mp hxo; omega) hC (by decide)

/-- If the upper arm is odd and its next state has a long halving run, the
signed reference -7/27 also gives a smaller even comparison. -/
theorem shortcutInvariant_gapTwo_of_odd_upper_then_halving {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ}
    (hdiv : 2 ^ 22 ∣ 27 * z + 7)
    (hsmaller : ∀ a : ℕ, 2 * a < z → Odd a → a % 3 = 1 → (P a ↔ P (3 * a))) :
    P z ↔ P (9 * z + 2) := by
  obtain ⟨y, hy⟩ := hdiv
  obtain ⟨H, x, hfac, hxo⟩ := adaptive_exists_odd_part y (by omega)
  let k := H / 2
  let e := H % 2
  have he : e ≤ 1 := by dsimp [e]; omega
  have hH : H = 2 * k + e := by dsimp [k, e]; omega
  let A := 2 ^ (2 * (k + 2) + 9 + e) * x
  have hA : 27 * z + 7 = 2 ^ 9 * A := by
    rw [hy, hfac, hH]
    dsimp only [A]
    rw [show 2 * (k + 2) + 9 + e = 2 * k + e + 13 by omega, pow_add,
      show (2 : ℕ) ^ 22 = 2 ^ 9 * 2 ^ 13 by norm_num]
    ring
  have hA27 : A % 27 = 20 := by
    have hmod : (27 * z + 7) % 27 = (26 * (A % 27)) % 27 := by
      rw [hA, Nat.mul_mod]
      rfl
    omega
  let w := A / 9
  have hw : 9 * w + 2 = A := by dsimp [w]; omega
  have hstart : shortcutStep^[4] z = 1 + 4 ^ (k + 2 + 4 + 3) * (2 ^ e * x) := by
    have heq : 27 * z + 7 = 16 * (4 ^ (k + 2 + 4 + 3) * (2 ^ e * x)) := by
      rw [hy, hfac, hH, pow_add, pow_mul,
        show k + 2 + 4 + 3 = 9 + k by omega, pow_add]
      norm_num
      ring
    rw [show z = 11 + 2 ^ 4 * (z / 16) by omega, shortcutIterate_add_pow,
      show shortcutStep^[4] 11 = 20 by decide, show shortcutSlope 4 11 = 27 by decide]
    omega
  refine evenTripling_of_shortened_positive_halving hp (s := 4) he hxo hw (by omega) (by omega)
    (evenTripling_iterate hp hstart) ?_ ?_ hsmaller
  · have ho : Odd (9 * z + 2) := by rw [Nat.odd_iff]; omega
    have hstep : P (9 * z + 2) ↔ P (2 ^ 8 * A) :=
      evenTripling_odd_step hp ho (by omega)
    rw [hw]
    exact (evenTripling_halve hp 8 A).symm.trans hstep.symm
  · have hC : 27 * z + 7 = 2 ^ 22 * (4 ^ k * (2 ^ e * x)) := by
      rw [hy, hfac, hH, pow_add, pow_mul]
      norm_num
      ring
    rw [show k + 2 + 4 + 1 = k + 7 by omega]
    exact evenTripling_positive_halving_budget (J := 7)
      (by have := Nat.odd_iff.mp hxo; omega) hC (by decide)

/-- With six upper halvings and the indicated ternary congruence, the pair
has the same two eventual states as the smaller pair at (8*z-10)/9. -/
theorem shortcutInvariant_gapTwo_of_six_upper_halvings {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ}
    (hz : z % 27 = 17) (hmod : z % 128 = 78)
    (hsmaller : ∀ a : ℕ, 2 * a < z → Odd a → a % 3 = 1 → (P a ↔ P (3 * a))) :
    P z ↔ P (9 * z + 2) := by
  let q := z / 128
  have hzq : z = 78 + 128 * q := by dsimp only [q]; omega
  have hq : q % 27 = 1 := by omega
  let t := q / 27
  have hzform : z = 206 + 3456 * t := by dsimp only [t]; omega
  let a := 91 + 1536 * t
  have hlo : shortcutStep^[5] z = 175 + 2916 * t := by
    rw [hzform, show 206 + 3456 * t = 206 + 2 ^ 5 * (108 * t) by ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 206 = 175 by decide,
      show shortcutSlope 5 206 = 27 by decide]
    ring
  have hhi : shortcutStep^[7] (9 * z + 2) = 44 + 729 * t := by
    rw [hzform, show 9 * (206 + 3456 * t) + 2 = 1856 + 2 ^ 7 * (243 * t) by ring,
      shortcutIterate_add_pow, show shortcutStep^[7] 1856 = 44 by decide,
      show shortcutSlope 7 1856 = 3 by decide]
    ring
  have hlo' : shortcutStep^[8] (2 * a) = 175 + 2916 * t := by
    rw [show 2 * a = 182 + 2 ^ 8 * (12 * t) by dsimp only [a]; ring,
      shortcutIterate_add_pow, show shortcutStep^[8] 182 = 175 by decide,
      show shortcutSlope 8 182 = 243 by decide]
    ring
  have hhi' : shortcutStep^[10] (9 * (2 * a) + 2) = 44 + 729 * t := by
    rw [show 9 * (2 * a) + 2 = 1640 + 2 ^ 10 * (27 * t) by dsimp only [a]; ring,
      shortcutIterate_add_pow, show shortcutStep^[10] 1640 = 44 by decide,
      show shortcutSlope 10 1640 = 27 by decide]
    ring
  have hao : Odd a := by rw [Nat.odd_iff]; dsimp only [a]; omega
  have ht := hsmaller a (by dsimp only [a]; omega) hao (by dsimp only [a]; omega)
  calc
    P z ↔ P (175 + 2916 * t) := evenTripling_iterate hp hlo
    _ ↔ P (2 * a) := (evenTripling_iterate hp hlo').symm
    _ ↔ P (9 * (2 * a) + 2) := evenTripling_gap_of_tripling hp hao ht
    _ ↔ P (44 + 729 * t) := evenTripling_iterate hp hhi'
    _ ↔ P (9 * z + 2) := (evenTripling_iterate hp hhi).symm

/-- At the one-halving minus-five exit with one following odd input,
its ternary reserve supplies a smaller pair even when the late halving run is short. -/
theorem shortcutInvariant_gapTwo_six_upper_halvings_of_minusFive_reserve {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {z : ℕ}
    (hreserve : 3 ^ 13 ∣ 16 * z + 7) (hmod : z % 128 = 78)
    (hsmaller : ∀ a : ℕ, 2 * a < z → Odd a → a % 3 = 1 → (P a ↔ P (3 * a))) :
    P z ↔ P (9 * z + 2) := by
  obtain ⟨u, hu⟩ := hreserve
  have hNmod : (16 * z + 7) % 2048 = 1255 := by omega
  have huMod : (1115 * (16 * z + 7)) % 2048 = u % 2048 := by
    rw [hu, ← mul_assoc, Nat.mul_mod]
    simp
  rw [Nat.mul_mod, hNmod] at huMod
  norm_num at huMod
  let t := u / 2048
  have hzform : z = 53908046 + 204073344 * t := by
    norm_num at hu
    dsimp only [t]
    omega
  let a := 26591227 + 100663296 * t
  have hlo : shortcutStep^[5] z = 45484915 + 172186884 * t := by
    rw [hzform, show 53908046 + 204073344 * t =
      53908046 + 2 ^ 5 * (6377292 * t) by ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 53908046 = 45484915 by decide,
      show shortcutSlope 5 53908046 = 27 by decide]
    ring
  have hhi : shortcutStep^[7] (9 * z + 2) = 11371229 + 43046721 * t := by
    rw [hzform, show 9 * (53908046 + 204073344 * t) + 2 =
      485172416 + 2 ^ 7 * (14348907 * t) by ring,
      shortcutIterate_add_pow, show shortcutStep^[7] 485172416 = 11371229 by decide,
      show shortcutSlope 7 485172416 = 3 by decide]
    ring
  have hlo' : shortcutStep^[26] (2 * a) = 11371229 + 43046721 * t := by
    rw [show 2 * a = 53182454 + 2 ^ 26 * (3 * t) by dsimp only [a]; ring,
      shortcutIterate_add_pow, show shortcutStep^[26] 53182454 = 11371229 by decide,
      show shortcutSlope 26 53182454 = 14348907 by decide]
    ring
  have hhi' : shortcutStep^[24] (9 * (2 * a) + 2) = 45484915 + 172186884 * t := by
    rw [show 9 * (2 * a) + 2 = 478642088 + 2 ^ 24 * (108 * t) by dsimp only [a]; ring,
      shortcutIterate_add_pow, show shortcutStep^[24] 478642088 = 45484915 by decide,
      show shortcutSlope 24 478642088 = 1594323 by decide]
    ring
  have hao : Odd a := by rw [Nat.odd_iff]; dsimp only [a]; omega
  have ht := hsmaller a (by dsimp only [a]; omega) hao (by dsimp only [a]; omega)
  calc
    P z ↔ P (45484915 + 172186884 * t) := evenTripling_iterate hp hlo
    _ ↔ P (9 * (2 * a) + 2) := (evenTripling_iterate hp hhi').symm
    _ ↔ P (2 * a) := (evenTripling_gap_of_tripling hp hao ht).symm
    _ ↔ P (11371229 + 43046721 * t) := evenTripling_iterate hp hlo'
    _ ↔ P (9 * z + 2) := (evenTripling_iterate hp hhi).symm

/-- In the numerical induction on unit-one tripling, a long halving run after
the first odd shortcut on the tripled arm supplies the needed descent. -/
theorem shortcutInvariant_tripling_of_long_upper_halving {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {m : ℕ} (hm : Odd m) (hm3 : m % 3 = 1)
    (hdiv : 2 ^ 26 ∣ 9 * m + 1)
    (hsmaller : ∀ a < m, Odd a → a % 3 = 1 → (P a ↔ P (3 * a))) :
    P m ↔ P (3 * m) := by
  have hdiv' : 2 ^ 27 ∣ 9 * (2 * m) + 2 := by
    obtain ⟨t, ht⟩ := hdiv
    exact ⟨t, by omega⟩
  have hpair := shortcutInvariant_gapTwo_of_long_upper_halving hp (z := 2 * m)
    (by omega) hdiv' (fun a ha => hsmaller a (by omega))
  rw [show 9 * (2 * m) + 2 = 2 ^ 1 * (9 * m + 1) by ring] at hpair
  have hup := evenTripling_odd hp (a := 3 * m) ((by decide : Odd (3 : ℕ)).mul hm)
  rw [show 3 * (3 * m) + 1 = 9 * m + 1 by ring] at hup
  exact (evenTripling_halve hp 1 m).symm.trans
    (hpair.trans ((evenTripling_halve hp 1 _).trans hup.symm))

private theorem evenTripling_nine_minus_one {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (ht : OneOddStepTripling P)
    {b : ℕ} (hb : b % 9 = 1) : P b ↔ P (9 * b - 1) := by
  let r := (4 * b - 1) / 3
  have hr : 3 * r + 1 = 4 * b := by dsimp only [r]; omega
  have hr4 : r % 4 = 1 := by omega
  have hr3 : r % 3 = 1 := by omega
  have hro : Odd r := by rw [Nat.odd_iff]; omega
  have hthree : Odd (3 * r) := by rw [Nat.odd_iff]; omega
  have hs : Odd (6 * b - 1) := by rw [Nat.odd_iff]; omega
  calc
    P b ↔ P (2 * b) := (evenTripling_halve hp 1 b).symm
    _ ↔ P r := (evenTripling_odd_step hp hro (by omega)).symm
    _ ↔ P (3 * r) := ht r hr4 hr3
    _ ↔ P (6 * b - 1) := evenTripling_odd_step hp hthree (by omega)
    _ ↔ P (9 * b - 1) := evenTripling_odd_step hp hs (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem evenTripling_four_digit_lift (m : ℕ) (hm3 : m % 3 ≠ 0) :
    ∃ i : Fin 27, (4 ^ (i.val + 1 + 3) * ((m % 3) * m)) % 81 = 1 := by
  have htable : ∀ a : Fin 81, a.val % 3 ≠ 0 →
      ∃ i : Fin 27, (4 ^ (i.val + 1 + 3) * ((a.val % 3) * a.val)) % 81 = 1 := by decide
  let a : Fin 81 := ⟨m % 81, Nat.mod_lt _ (by decide)⟩
  have ha3 : a.val % 3 = m % 3 := by dsimp only [a]; omega
  obtain ⟨i, hi⟩ := htable a (by rwa [ha3])
  refine ⟨i, ?_⟩
  let b := 4 ^ (i.val + 1 + 3) * (m % 3)
  rw [ha3, show 4 ^ (i.val + 1 + 3) * ((m % 3) * a.val) = b * a.val by dsimp only [b]; ring] at hi
  rw [show 4 ^ (i.val + 1 + 3) * ((m % 3) * m) = b * m by dsimp only [b]; ring]
  rw [Nat.mul_mod] at hi ⊢
  simpa only [a, Nat.mod_mod] using hi

/-- The lift through `(2^e*m+1)/9` gives ninefold agreement for every odd unit
from the tripling comparisons in `1 mod 12`. -/
theorem shortcutInvariant_nine_of_oneOddStepTripling {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (ht : ∀ r : ℕ, r % 4 = 1 → r % 3 = 1 → (P r ↔ P (3 * r)))
    {m : ℕ} (hm : Odd m) (hm3 : m % 3 ≠ 0) : P m ↔ P (9 * m) := by
  obtain ⟨i, hi⟩ := evenTripling_four_digit_lift m hm3
  let j := i.val + 1
  let k := j + 3
  let w := 4 ^ k * ((m % 3) * m)
  have hw81 : w % 81 = 1 := hi
  let b := 72 * (w / 81) + 1
  have hb : 9 * b = 8 * w + 1 := by dsimp only [b]; omega
  have hb8 : b % 8 = 1 := by dsimp only [b]; omega
  have hb9 : b % 9 = 1 := by dsimp only [b]; omega
  have hstep : shortcutStep^[3] b = 1 + w := by
    rw [show b = 1 + 2 ^ 3 * (b / 8) by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 1 = 2 by decide, show shortcutSlope 3 1 = 9 by decide]
    omega
  have hscale : P (8 * w) ↔ P ((m % 3) * m) := by
    apply (evenTripling_halve hp 3 w).trans
    rw [show w = 2 ^ (2 * k) * ((m % 3) * m) by dsimp only [w]; rw [pow_mul]; norm_num]
    exact evenTripling_halve hp (2 * k) _
  have hb_m : P b ↔ P m := by
    have h := evenTripling_nine_minus_one hp ht hb9
    rw [show 9 * b - 1 = 8 * w by omega] at h
    apply h.trans (hscale.trans ?_)
    by_cases hm₁ : m % 3 = 1
    · simp [hm₁]
    · rw [show m % 3 = 2 by omega]
      exact evenTripling_halve hp 1 m
  have hreplay := evenTripling_iterate hp (evenTripling_positive_replay k ((m % 3) * m))
  have hphase : P (1 + 3 ^ k * ((m % 3) * m)) ↔ P (3 ^ (j + 2) * m) := by
    by_cases hm₁ : m % 3 = 1
    · rw [hm₁, one_mul, show 1 + 3 ^ k * m = 3 * (3 ^ (j + 2) * m) + 1 by
        dsimp only [k]; rw [pow_succ]; ring]
      exact (evenTripling_odd hp (((by decide : Odd (3 : ℕ)).pow).mul hm)).symm
    · rw [show m % 3 = 2 by omega]
      have hao : Odd (1 + 3 ^ k * (2 * m)) := by
        rw [Nat.odd_iff, show 1 + 3 ^ k * (2 * m) = 2 * (3 ^ k * m) + 1 by ring]
        omega
      have h := evenTripling_odd_step hp hao (b := 27 * (3 ^ (j + 1) * m) + 2) (by
        dsimp only [k]
        rw [show j + 3 = (j + 1) + 2 by omega, pow_add]
        ring)
      let q := 3 ^ (j + 1) * m
      have hqo : Odd q := ((by decide : Odd (3 : ℕ)).pow).mul hm
      have hq3 : 3 ∣ q := by dsimp only [q]; rw [pow_succ', mul_assoc]; exact dvd_mul_right 3 _
      have hbottom := (evenTripling_positive_phases hp ht hqo hq3).1.symm
      rw [show 3 * q = 3 ^ (j + 2) * m by dsimp only [q]; rw [pow_succ']; ring] at hbottom
      exact h.trans hbottom
  exact hb_m.symm.trans ((evenTripling_iterate hp hstep).trans
    (hreplay.trans (hphase.trans (evenTripling_high_powers hp ht hm j))))

/-- Unit-one tripling gives ninefold agreement on every odd unit. -/
theorem shortcutInvariant_nine_of_unitOneTripling {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (ht : ∀ r : ℕ, Odd r → r % 3 = 1 → (P r ↔ P (3 * r)))
    {m : ℕ} (hm : Odd m) (hm3 : m % 3 ≠ 0) : P m ↔ P (9 * m) :=
  shortcutInvariant_nine_of_oneOddStepTripling hp (evenTripling_restrict ht) hm hm3

private theorem evenTripling_middle_five_mod_eight {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (ht : UnitOneTripling P) {m : ℕ}
    (hm : Odd m) (hm3 : m % 3 = 2) (hm8 : m % 8 = 5) : P m ↔ P (27 * m + 2) := by
  let t := 32 * m + 1
  let v := 1944 * m + 61
  let a := shortcutStep^[2] (81 * m + 2)
  have hta : shortcutStep^[5] t = 27 * m + 2 := by
    rw [show t = 1 + 2 ^ 5 * m by dsimp only [t]; ring, shortcutIterate_add_pow,
      show shortcutStep^[5] 1 = 2 by decide, show shortcutSlope 5 1 = 27 by decide, Nat.add_comm]
  have htv : shortcutStep^[2] (81 * t) = v := by
    rw [show 81 * t = 81 + 2 ^ 2 * (648 * m) by dsimp only [t]; ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 81 = 61 by decide,
      show shortcutSlope 2 81 = 3 by decide]
    dsimp only [v]
    ring
  have ha : 4 * a = 729 * m + 23 := by
    obtain ⟨j, hj⟩ : ∃ j, m = 8 * j + 5 := ⟨m / 8, by omega⟩
    dsimp only [a]
    rw [hj, show 81 * (8 * j + 5) + 2 = 407 + 2 ^ 2 * (162 * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 407 = 917 by decide,
      show shortcutSlope 2 407 = 9 by decide]
    ring
  have hvo : Odd v := by dsimp only [v]; rw [Nat.odd_iff]; omega
  have htb : Odd t := by dsimp only [t]; rw [Nat.odd_iff]; omega
  have ht3 : t % 3 ≠ 0 := by dsimp only [t]; omega
  have hva := evenTripling_odd hp hvo
  rw [show 3 * v + 1 = 2 ^ 5 * a by dsimp only [v]; omega] at hva
  have hphase := (evenTripling_positive_phases hp (evenTripling_restrict ht) (q := 3 * m)
    (by rw [Nat.odd_iff] at hm ⊢; omega) (dvd_mul_right 3 m)).1
  have hnine : P (9 * m) ↔ P (81 * m + 2) := by
    simpa only [show 3 * (3 * m) = 9 * m by ring, show 27 * (3 * m) + 2 = 81 * m + 2 by ring]
      using hphase
  calc
    P m ↔ P (9 * m) := shortcutInvariant_nine_of_unitOneTripling hp ht hm (by omega)
    _ ↔ P (81 * m + 2) := hnine
    _ ↔ P a := evenTripling_iterate hp (show shortcutStep^[2] (81 * m + 2) = a from rfl)
    _ ↔ P v := (hva.trans (evenTripling_halve hp 5 a)).symm
    _ ↔ P (81 * t) := (evenTripling_iterate hp htv).symm
    _ ↔ P (9 * t) := evenTripling_high_powers hp (evenTripling_restrict ht) htb 2
    _ ↔ P t := (shortcutInvariant_nine_of_unitOneTripling hp ht htb ht3).symm
    _ ↔ P (27 * m + 2) := evenTripling_iterate hp hta

/-- The middle comparison for every odd unit congruent to two modulo three
follows from tripling at the odd units congruent to one modulo three. -/
theorem shortcutInvariant_middle_of_unitOneTripling {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (ht : ∀ r : ℕ, Odd r → r % 3 = 1 → (P r ↔ P (3 * r)))
    {m : ℕ} (hm : Odd m) (hm3 : m % 3 = 2) : P m ↔ P (27 * m + 2) := by
  have h := shortcutInvariant_nine_of_unitOneTripling hp ht hm (by omega)
  have hm2 := Nat.odd_iff.mp hm
  by_cases hm4 : m % 4 = 3
  · exact h.trans (evenTripling_shift_eq_nine_of_three_mod_four hp ht hm hm4).symm
  by_cases hm8 : m % 8 = 1
  · exact h.trans (evenTripling_shift_eq_nine_of_one_mod_eight hp hm hm8).symm
  · exact evenTripling_middle_five_mod_eight hp ht hm hm3 (by omega)

private theorem evenTripling_even_comparison_from_unit_one {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (ht : UnitOneTripling P) : EvenComparison P := by
  intro u hu h8
  by_cases ho : Odd u
  · exact evenTripling_comparison_of_tripling hp ho (ht u ho hu)
  have he := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
  let m := u / 2
  have hm : u = 2 * m := by dsimp only [m]; omega
  by_cases hmo : Odd m
  · rw [hm]
    exact (evenTripling_halve hp 1 m).trans
      ((shortcutInvariant_middle_of_unitOneTripling hp ht hmo (by omega)).trans
        (evenTripling_two_comparison_right hp m).symm)
  have hme := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hmo)
  let a := m / 2
  have ha : u = 4 * a := by dsimp only [a]; omega
  have hao : Odd a := by rw [Nat.dvd_iff_mod_eq_zero] at h8; rw [Nat.odd_iff]; omega
  rw [ha]
  exact (evenTripling_halve hp 2 a).trans
    ((shortcutInvariant_nine_of_unitOneTripling hp ht hao (by omega)).trans
      (evenTripling_nine_comparison_right hp hao).symm)

/-- The odd-unit tripling comparisons in just the residue class `1 mod 6`
suffice for the full positive-integer Collatz conjecture. -/
theorem collatz_of_unitOneTripling
    (ht : ∀ r : ℕ, Odd r → r % 3 = 1 → (ReachesOne r ↔ ReachesOne (3 * r)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n :=
  collatz_of_evenComparisons_below_eight
    (evenTripling_even_comparison_from_unit_one evenTripling_reachesOne_step ht) n hn

/-- The same comparison of boundedness is sufficient to rule out divergence. -/
theorem noDivergentOrbit_of_unitOneTripling
    (ht : ∀ r : ℕ, Odd r → r % 3 = 1 → (HasBoundedOrbit r ↔ HasBoundedOrbit (3 * r))) :
    NoDivergentOrbit := by
  have hp (a : ℕ) : HasBoundedOrbit a ↔ HasBoundedOrbit (shortcutStep a) :=
    hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 1) (u := 0) (by simp)
  exact noDivergentOrbit_of_evenComparisons_below_eight (evenTripling_even_comparison_from_unit_one hp ht)

private theorem evenTripling_depthTwo_lift {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (ht : ∀ r : ℕ, r % 8 = 3 → r % 3 = 1 → (P r ↔ P (3 * r)))
    {u : ℕ} (hu : 0 < u) (hu3 : 3 ∣ u) :
    P (3 ^ 21 * u - 1) ↔ P (3 ^ 14 * u - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  let a := 134217699 + 2 ^ 27 * k
  have ha8 : a % 8 = 3 := by change (134217699 + 134217728 * k) % 8 = 3; omega
  have hku := Nat.mod_eq_zero_of_dvd hu3
  have ha3 : a % 3 = 1 := by change (134217699 + 134217728 * k) % 3 = 1; omega
  have hleft : shortcutStep^[27] a = 3 ^ 21 * k.succ - 1 := by
    dsimp only [a]
    rw [shortcutIterate_add_pow, show shortcutStep^[27] 134217699 = 10460353202 by decide,
      show shortcutSlope 27 134217699 = 10460353203 by decide]
    norm_num
    omega
  have hright : shortcutStep^[27] (3 * a) = 3 ^ 14 * k.succ - 1 := by
    rw [show 3 * a = 402653097 + 2 ^ 27 * (3 * k) by dsimp only [a]; ring,
      shortcutIterate_add_pow, show shortcutStep^[27] 402653097 = 4782968 by decide,
      show shortcutSlope 27 402653097 = 1594323 by decide]
    norm_num
    omega
  exact (evenTripling_iterate hp hleft).symm.trans ((ht a ha8 ha3).trans
    (evenTripling_iterate hp hright))

set_option maxHeartbeats 600000 in
/-- A run of at least sixteen odd shortcuts reduces tripling to comparisons
at starts with exactly two initial odd shortcuts. -/
theorem shortcutInvariant_tripling_of_long_odd_run {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (ht : ∀ r : ℕ, r % 8 = 3 → r % 3 = 1 → (P r ↔ P (3 * r)))
    {n : ℕ} (hn : 2 ^ 16 ∣ n + 1) : P n ↔ P (3 * n) := by
  obtain ⟨h, t, hfactor, htodd⟩ := adaptive_exists_odd_part (n + 1) (by omega)
  have hlong : 16 ≤ h := le_of_not_gt fun hshort =>
    adaptive_not_dvd_of_short hshort htodd (hfactor ▸ hn)
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, h = s + 16 := ⟨h - 16, by omega⟩
  have htpos : 0 < t := by have := Nat.odd_iff.mp htodd; omega
  let u := 3 ^ (s + 1) * t
  have hupos : 0 < u := by dsimp only [u]; positivity
  have hu3 : 3 ∣ u := by
    change 3 ∣ (3 : ℕ) ^ (s + 1) * t
    rw [pow_succ', Nat.mul_assoc]
    exact dvd_mul_right 3 _
  have hleft : P n ↔ P (3 ^ 15 * u - 1) := by
    rw [show n = 2 ^ (s + 16) * t - 1 by omega,
      show 3 ^ 15 * u = 3 ^ (s + 16) * t by simp only [u, pow_add]; ring]
    exact evenTripling_iterate hp (adaptive_odd_shift _ _ htpos)
  have hn2 : n % 2 = 1 := by
    have hd : 2 ∣ n + 1 := (by decide : 2 ∣ (2 : ℕ) ^ 16).trans hn
    have hd2 := Nat.mod_eq_zero_of_dvd hd
    omega
  have hright : P (3 * n) ↔ P (3 ^ 14 * u - 1) := by
    have hodd : Odd (3 * n) := by rw [Nat.odd_iff]; omega
    have hscale : 2 ^ (s + 16) * t = 8 * (2 ^ (s + 13) * t) := by
      rw [show s + 16 = (s + 13) + 3 by omega, pow_add]; ring
    have hsize : 0 < 2 ^ (s + 13) * t := by positivity
    have hcomp : 3 * (3 * n) + 1 = 2 ^ 3 * (2 ^ (s + 13) * (9 * t) - 1) := by
      rw [show 2 ^ (s + 13) * (9 * t) = 9 * (2 ^ (s + 13) * t) by ring]
      norm_num
      omega
    have hc := evenTripling_odd hp hodd
    rw [hcomp] at hc
    have hh := evenTripling_iterate hp (adaptive_odd_shift (s + 13) (9 * t) (by positivity))
    rw [show 3 ^ (s + 13) * (9 * t) = 3 ^ 14 * u by simp only [u, pow_add]; ring] at hh
    exact hc.trans ((evenTripling_halve hp 3 _).trans hh)
  have hphases : P (3 ^ 15 * u - 1) ↔ P (3 ^ 14 * u - 1) := by
    by_cases hfree : (3 ^ 14 * u) % 4 = 3
    · have hmerge := adaptive_free_phase hp hfree
      rw [show 3 * (3 ^ 14 * u) = 3 ^ 15 * u by ring] at hmerge
      exact hmerge.symm
    have huodd : Odd u := ((by decide : Odd (3 : ℕ)).pow).mul htodd
    have hu2 := Nat.odd_iff.mp huodd
    have hu4 : u % 4 = 1 := by
      rw [Nat.mul_mod, show (3 : ℕ) ^ 14 % 4 = 1 by decide, one_mul, Nat.mod_mod] at hfree
      omega
    have hmid : (3 ^ 21 * u) % 4 = 3 := by
      rw [Nat.mul_mod, show (3 : ℕ) ^ 21 % 4 = 3 by decide, hu4]
    have hmerge := adaptive_free_phase hp hmid
    rw [show 3 * (3 ^ 21 * u) = 3 ^ 22 * u by ring] at hmerge
    have hlow := evenTripling_depthTwo_lift hp ht hupos hu3
    have hhigh := evenTripling_depthTwo_lift hp ht (u := 3 * u) (by positivity) (dvd_mul_right 3 u)
    rw [show 3 ^ 21 * (3 * u) = 3 ^ 22 * u by ring,
      show 3 ^ 14 * (3 * u) = 3 ^ 15 * u by ring] at hhigh
    exact hhigh.symm.trans (hmerge.symm.trans hlow)
  exact hleft.trans (hphases.trans hright.symm)

/-- For convergence it suffices to settle the tripling comparisons at odd
starts congruent to one modulo six with fewer than sixteen initial odd steps. -/
theorem collatz_of_unitOneTripling_short_odd_run
    (ht : ∀ r : ℕ, Odd r → r % 3 = 1 → ¬ 2 ^ 16 ∣ r + 1 →
      (ReachesOne r ↔ ReachesOne (3 * r)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  apply collatz_of_unitOneTripling ?_ n hn
  intro r hodd hthree
  by_cases hlong : 2 ^ 16 ∣ r + 1
  · apply shortcutInvariant_tripling_of_long_odd_run evenTripling_reachesOne_step ?_ hlong
    intro q hq8 hq3
    apply ht q (by rw [Nat.odd_iff]; omega) hq3
    intro hq
    have hd : 8 ∣ q + 1 := (by decide : 8 ∣ (2 : ℕ) ^ 16).trans hq
    have hd8 := Nat.mod_eq_zero_of_dvd hd
    omega
  · exact ht r hodd hthree hlong

private theorem evenTripling_minusFive_paths (k : ℕ) :
    let m := 2097147 + 2 ^ 21 * k
    shortcutStep^[6] m = shortcutStep^[9] (8 * m + 5) ∧
    shortcutStep^[21] m = shortcutStep^[24] (3 * (24 * m + 61)) ∧
    shortcutStep^[7] (3 * m) = 2 ^ 14 * (27 * k.succ) - 1 ∧
    shortcutStep^[13] (3 * (8 * m + 5)) = 2 ^ 11 * (243 * k.succ) - 1 ∧
    shortcutStep^[9] (24 * m + 61) = 2 ^ 15 * (27 * k.succ) - 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show 8 * (2097147 + 2 ^ 21 * k) + 5 = 477 + 2 ^ 9 * (32767 + 2 ^ 15 * k) by ring,
      show 2097147 + 2 ^ 21 * k = 59 + 2 ^ 6 * (32767 + 2 ^ 15 * k) by ring,
      shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[6] 59 = 76 by decide, show shortcutStep^[9] 477 = 76 by decide,
      show shortcutSlope 6 59 = 81 by decide, show shortcutSlope 9 477 = 81 by decide]
  · rw [show 3 * (24 * (2097147 + 2 ^ 21 * k) + 61) = 150994767 + 2 ^ 24 * (9 * k) by ring,
      shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[21] 2097147 = 4782964 by decide,
      show shortcutStep^[24] 150994767 = 4782964 by decide,
      show shortcutSlope 21 2097147 = 4782969 by decide,
      show shortcutSlope 24 150994767 = 531441 by decide]
    ring
  · rw [show 3 * (2097147 + 2 ^ 21 * k) = 6291441 + 2 ^ 7 * (3 * 2 ^ 14 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[7] 6291441 = 442367 by decide,
      show shortcutSlope 7 6291441 = 9 by decide]
    norm_num
    omega
  · rw [show 3 * (8 * (2097147 + 2 ^ 21 * k) + 5) = 50331543 + 2 ^ 13 * (3 * 2 ^ 11 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[13] 50331543 = 497663 by decide,
      show shortcutSlope 13 50331543 = 81 by decide]
    norm_num
    omega
  · rw [show 24 * (2097147 + 2 ^ 21 * k) + 61 = 50331589 + 2 ^ 9 * (3 * 2 ^ 15 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[9] 50331589 = 884735 by decide,
      show shortcutSlope 9 50331589 = 9 by decide]
    norm_num
    omega

set_option maxHeartbeats 600000 in
/-- Deep lifts of the signed pair `(-5,-15)` transfer to unit-one tripling at
one initial odd shortcut, through the base `8*m+5` or `24*m+61`. -/
theorem shortcutInvariant_tripling_of_deep_minusFive {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (ht : ∀ q : ℕ, q % 4 = 1 → q % 3 = 1 → (P q ↔ P (3 * q)))
    {m : ℕ} (hm3 : m % 3 = 1) (hmdeep : 2 ^ 21 ∣ m + 5) : P m ↔ P (3 * m) := by
  obtain ⟨h, t, hm, htodd⟩ := adaptive_exists_odd_part (m + 5) (by omega)
  have hdeep : 21 ≤ h := le_of_not_gt fun hshort =>
    adaptive_not_dvd_of_short hshort htodd (hm ▸ hmdeep)
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, h = s + 21 := ⟨h - 21, by omega⟩
  have htpos : 0 < t := by have := Nat.odd_iff.mp htodd; omega
  have hwpos : 0 < 2 ^ s * t := by positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hwpos.ne'
  have hm' : m = 2097147 + 2 ^ 21 * k := by
    rw [pow_add, show 2 ^ s * 2 ^ 21 * t = 2 ^ 21 * (2 ^ s * t) by ring, hk] at hm
    change m + 5 = 2097152 * k.succ at hm
    change m = 2097147 + 2097152 * k
    omega
  obtain ⟨ha, hb, hmain, hlow, hhigh⟩ := evenTripling_minusFive_paths k
  rw [← hm'] at ha hb hmain hlow hhigh
  have finish {a d : ℕ} (p c : ℕ) (hc : 0 < c)
      (h : shortcutStep^[d] a = 2 ^ p * (c * k.succ) - 1) :
      P a ↔ P (3 ^ (s + p) * (c * t) - 1) := by
    rw [show 2 ^ p * (c * k.succ) = 2 ^ (s + p) * (c * t) by rw [← hk, pow_add]; ring] at h
    exact (evenTripling_iterate hp h).trans
      (evenTripling_iterate hp (adaptive_odd_shift _ _ (by positivity)))
  have hmain' := finish 14 27 (by decide) hmain
  rw [show 3 ^ (s + 14) * (27 * t) = 3 ^ (s + 17) * t by simp only [pow_add]; ring] at hmain'
  have hmerge {a b i j : ℕ} (h : shortcutStep^[i] a = shortcutStep^[j] b) : P a ↔ P b :=
    (evenTripling_iterate hp h).trans
      (evenTripling_iterate hp (rfl : shortcutStep^[j] b = shortcutStep^[j] b)).symm
  have hnext (j : ℕ) : 3 * (3 ^ (s + j) * t) = 3 ^ (s + (j + 1)) * t := by
    rw [show s + (j + 1) = (s + j) + 1 by omega, pow_succ]; ring
  have ha4 : (8 * m + 5) % 4 = 1 := by rw [Nat.add_mod, Nat.mul_mod]; simp
  have ha3 : (8 * m + 5) % 3 = 1 := by rw [Nat.add_mod, Nat.mul_mod, hm3]
  have hb4 : (24 * m + 61) % 4 = 1 := by rw [Nat.add_mod, Nat.mul_mod]; simp
  have hb3 : (24 * m + 61) % 3 = 1 := by rw [Nat.add_mod, Nat.mul_mod]; simp
  by_cases hphase : (3 ^ (s + 17) * t) % 4 = 3
  · have hhigh' := finish 15 27 (by decide) hhigh
    rw [show 3 ^ (s + 15) * (27 * t) = 3 ^ (s + 18) * t by simp only [pow_add]; ring] at hhigh'
    have hfree := adaptive_free_phase hp hphase
    rw [hnext 17] at hfree
    calc
      P m ↔ P (3 * (24 * m + 61)) := hmerge hb
      _ ↔ P (24 * m + 61) := (ht (24 * m + 61) hb4 hb3).symm
      _ ↔ P (3 ^ (s + 18) * t - 1) := hhigh'
      _ ↔ P (3 ^ (s + 17) * t - 1) := hfree.symm
      _ ↔ P (3 * m) := hmain'.symm
  · have hlow' := finish 11 243 (by decide) hlow
    rw [show 3 ^ (s + 11) * (243 * t) = 3 ^ (s + 16) * t by simp only [pow_add]; ring] at hlow'
    have hodd : Odd (3 ^ (s + 16) * t) := ((by decide : Odd (3 : ℕ)).pow).mul htodd
    have hodd' := Nat.odd_iff.mp hodd
    have hnot : (3 * (3 ^ (s + 16) * t)) % 4 ≠ 3 := by rw [hnext 16]; exact hphase
    have hfree := adaptive_free_phase hp (x := 3 ^ (s + 16) * t) (by omega)
    rw [hnext 16] at hfree
    calc
      P m ↔ P (8 * m + 5) := hmerge ha
      _ ↔ P (3 * (8 * m + 5)) := ht (8 * m + 5) ha4 ha3
      _ ↔ P (3 ^ (s + 16) * t - 1) := hlow'
      _ ↔ P (3 ^ (s + 17) * t - 1) := hfree
      _ ↔ P (3 * m) := hmain'.symm

/-- The tripling hypothesis can omit both deep dyadic neighborhoods. -/
theorem collatz_of_unitOneTripling_short_shadows
    (ht : ∀ r : ℕ, Odd r → r % 3 = 1 → ¬ 2 ^ 16 ∣ r + 1 → ¬ 2 ^ 21 ∣ r + 5 →
      (ReachesOne r ↔ ReachesOne (3 * r)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  apply collatz_of_unitOneTripling_short_odd_run ?_ n hn
  intro r hodd hthree hshort
  by_cases hdeep : 2 ^ 21 ∣ r + 5
  · apply shortcutInvariant_tripling_of_deep_minusFive evenTripling_reachesOne_step ?_ hthree hdeep
    intro q hq4 hq3
    apply ht q (by rw [Nat.odd_iff]; omega) hq3
    · intro hd
      have hm := Nat.mod_eq_zero_of_dvd ((by decide : 4 ∣ (2 : ℕ) ^ 16).trans hd)
      omega
    · intro hd
      have hm := Nat.mod_eq_zero_of_dvd ((by decide : 4 ∣ (2 : ℕ) ^ 21).trans hd)
      omega
  · exact ht r hodd hthree hshort hdeep

private abbrev NinefoldAgreement (P : ℕ → Prop) :=
  ∀ q : ℕ, Odd q → q % 3 ≠ 0 → (P q ↔ P (9 * q))

private abbrev TriplingAtMultiplesOfNine (P : ℕ → Prop) :=
  ∀ q : ℕ, Odd q → 9 ∣ q → (P q ↔ P (3 * q))

private theorem evenTripling_affine_merge {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {a b i j u v k : ℕ}
    (h : shortcutStep^[i] a = shortcutStep^[j] b)
    (hs : shortcutSlope i a * u = shortcutSlope j b * v) :
    P (a + 2 ^ i * (u * k)) ↔ P (b + 2 ^ j * (v * k)) := by
  have hleft := evenTripling_iterate hp (shortcutIterate_add_pow i a (u * k))
  have hright := evenTripling_iterate hp (shortcutIterate_add_pow j b (v * k))
  have hscale : shortcutSlope i a * (u * k) = shortcutSlope j b * (v * k) := by
    simpa only [mul_assoc] using congrArg (fun n : ℕ => n * k) hs
  rw [h, hscale] at hleft
  exact hleft.trans hright.symm

private theorem evenTripling_seven_mod_fortyEight {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (h₉ : NinefoldAgreement P)
    (h₃ : TriplingAtMultiplesOfNine P) (k : ℕ) :
    P (7 + 48 * k) ↔ P (3 * (7 + 48 * k)) := by
  let m := 7 + 48 * k
  let a := 85 + 576 * k
  let b := 169 + 1152 * k
  calc
    P m ↔ P (9 * m) := h₉ m (by dsimp only [m]; rw [Nat.odd_iff]; omega) (by dsimp only [m]; omega)
    _ ↔ P (3 * (9 * m)) := h₃ _ (by dsimp only [m]; rw [Nat.odd_iff]; omega) (dvd_mul_right 9 m)
    _ ↔ P (9 * b) := by
      convert evenTripling_affine_merge hp (a := 189) (b := 1521) (i := 4) (j := 7)
        (u := 81) (v := 81) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, b] <;> ring
    _ ↔ P b := (h₉ b (by dsimp only [b]; rw [Nat.odd_iff]; omega) (by dsimp only [b]; omega)).symm
    _ ↔ P (9 * a) := by
      convert evenTripling_affine_merge hp (a := 169) (b := 765) (i := 7) (j := 6)
        (u := 9) (v := 81) (k := k) (by decide) (by decide) using 1 <;> dsimp only [a, b] <;> ring
    _ ↔ P a := (h₉ a (by dsimp only [a]; rw [Nat.odd_iff]; omega) (by dsimp only [a]; omega)).symm
    _ ↔ P (3 * m) := by
      convert evenTripling_affine_merge hp (a := 85) (b := 21) (i := 6) (j := 4)
        (u := 9) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring

private theorem evenTripling_nineteen_mod_fortyEight {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (h₉ : NinefoldAgreement P) (k : ℕ) :
    P (19 + 48 * k) ↔ P (3 * (19 + 48 * k)) := by
  let m := 19 + 48 * k
  let a := 29 + 72 * k
  calc
    P m ↔ P a := by
      convert evenTripling_affine_merge hp (a := 19) (b := 29) (i := 4) (j := 3)
        (u := 3) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring
    _ ↔ P (9 * a) := h₉ a (by dsimp only [a]; rw [Nat.odd_iff]; omega) (by dsimp only [a]; omega)
    _ ↔ P (3 * m) := by
      convert evenTripling_affine_merge hp (a := 261) (b := 57) (i := 3) (j := 4)
        (u := 81) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring

private theorem evenTripling_thirtyOne_mod_fortyEight {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (h₉ : NinefoldAgreement P)
    (h₃ : TriplingAtMultiplesOfNine P) (k : ℕ) :
    P (31 + 48 * k) ↔ P (3 * (31 + 48 * k)) := by
  let m := 31 + 48 * k
  let a := 189 + 288 * k
  let b := 251 + 384 * k
  let c := 565 + 864 * k
  calc
    P m ↔ P a := by
      convert evenTripling_affine_merge hp (a := 31) (b := 189) (i := 4) (j := 5)
        (u := 3) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring
    _ ↔ P (3 * a) := h₃ a (by dsimp only [a]; rw [Nat.odd_iff]; omega)
      (by dsimp only [a]; rw [Nat.dvd_iff_mod_eq_zero]; omega)
    _ ↔ P b := by
      convert evenTripling_affine_merge hp (a := 567) (b := 251) (i := 5) (j := 7)
        (u := 27) (v := 3) (k := k) (by decide) (by decide) using 1 <;> dsimp only [a, b] <;> ring
    _ ↔ P (9 * b) := h₉ b (by dsimp only [b]; rw [Nat.odd_iff]; omega) (by dsimp only [b]; omega)
    _ ↔ P (9 * c) := by
      convert evenTripling_affine_merge hp (a := 2259) (b := 5085) (i := 7) (j := 5)
        (u := 27) (v := 243) (k := k) (by decide) (by decide) using 1 <;> dsimp only [b, c] <;> ring
    _ ↔ P c := (h₉ c (by dsimp only [c]; rw [Nat.odd_iff]; omega) (by dsimp only [c]; omega)).symm
    _ ↔ P (3 * m) := by
      convert evenTripling_affine_merge hp (a := 565) (b := 93) (i := 5) (j := 4)
        (u := 27) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, c] <;> ring

private theorem evenTripling_fortyThree_mod_fortyEight {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (h₉ : NinefoldAgreement P) (k : ℕ) :
    P (43 + 48 * k) ↔ P (3 * (43 + 48 * k)) := by
  let m := 43 + 48 * k
  let a := 173 + 192 * k
  calc
    P m ↔ P a := by
      convert evenTripling_affine_merge hp (a := 43) (b := 173) (i := 4) (j := 6)
        (u := 3) (v := 3) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring
    _ ↔ P (9 * a) := h₉ a (by dsimp only [a]; rw [Nat.odd_iff]; omega) (by dsimp only [a]; omega)
    _ ↔ P (3 * m) := by
      convert evenTripling_affine_merge hp (a := 1557) (b := 129) (i := 6) (j := 4)
        (u := 27) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring

/-- Agreement on tripling in `1 mod 12` extends to all of `1 mod 6`. -/
theorem shortcutInvariant_unitOneTripling_of_oneOddStep {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (ht : ∀ r : ℕ, r % 4 = 1 → r % 3 = 1 → (P r ↔ P (3 * r)))
    {m : ℕ} (hm : Odd m) (hm3 : m % 3 = 1) : P m ↔ P (3 * m) := by
  by_cases hm4 : m % 4 = 1
  · exact ht m hm4 hm3
  have h₉ : NinefoldAgreement P := fun _ ho hu => shortcutInvariant_nine_of_oneOddStepTripling hp ht ho hu
  have h₃ : TriplingAtMultiplesOfNine P := by
    intro q ho hq
    obtain ⟨u, rfl⟩ := hq
    have huo : Odd (3 * u) := by rw [Nat.odd_iff] at ho ⊢; omega
    have h := evenTripling_positive_phases hp ht huo (dvd_mul_right 3 u)
    simpa only [show ∀ x : ℕ, 3 * (3 * x) = 9 * x by intro x; ring,
      show ∀ x : ℕ, 9 * (3 * x) = 3 * (9 * x) by intro x; ring] using h.1.trans h.2
  have hm2 := Nat.odd_iff.mp hm
  let k := m / 48
  have hc : m % 48 = 7 ∨ m % 48 = 19 ∨ m % 48 = 31 ∨ m % 48 = 43 := by omega
  rcases hc with h | h | h | h
  · rw [show m = 7 + 48 * k by dsimp only [k]; omega]
    exact evenTripling_seven_mod_fortyEight hp h₉ h₃ k
  · rw [show m = 19 + 48 * k by dsimp only [k]; omega]
    exact evenTripling_nineteen_mod_fortyEight hp h₉ k
  · rw [show m = 31 + 48 * k by dsimp only [k]; omega]
    exact evenTripling_thirtyOne_mod_fortyEight hp h₉ h₃ k
  · rw [show m = 43 + 48 * k by dsimp only [k]; omega]
    exact evenTripling_fortyThree_mod_fortyEight hp h₉ k

/-- It suffices to compare convergence at `m` and `3*m` for `m ≡ 1 mod 12`. -/
theorem collatz_of_unitOneTripling_oneOddStep
    (ht : ∀ r : ℕ, r % 12 = 1 → (ReachesOne r ↔ ReachesOne (3 * r)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  apply collatz_of_unitOneTripling ?_ n hn
  intro r hodd hthree
  exact shortcutInvariant_unitOneTripling_of_oneOddStep evenTripling_reachesOne_step
    (fun q h4 h3 => ht q (by omega)) hodd hthree

#print axioms shortcutInvariant_tripling_of_evenComparisons
#print axioms shortcutInvariant_gapTwo_of_long_upper_halving
#print axioms shortcutInvariant_gapTwo_of_odd_upper_then_halving
#print axioms shortcutInvariant_gapTwo_of_six_upper_halvings
#print axioms shortcutInvariant_gapTwo_six_upper_halvings_of_minusFive_reserve
#print axioms shortcutInvariant_tripling_of_long_upper_halving
#print axioms shortcutInvariant_for_pos_of_tripling
#print axioms collatz_of_evenComparisons_below_eight
#print axioms noDivergentOrbit_of_evenComparisons_below_eight
#print axioms shortcutInvariant_nine_of_unitOneTripling
#print axioms shortcutInvariant_middle_of_unitOneTripling
#print axioms collatz_of_unitOneTripling
#print axioms noDivergentOrbit_of_unitOneTripling
#print axioms shortcutInvariant_tripling_of_long_odd_run
#print axioms collatz_of_unitOneTripling_short_odd_run
#print axioms shortcutInvariant_tripling_of_deep_minusFive
#print axioms collatz_of_unitOneTripling_short_shadows
#print axioms shortcutInvariant_nine_of_oneOddStepTripling
#print axioms shortcutInvariant_unitOneTripling_of_oneOddStep
#print axioms collatz_of_unitOneTripling_oneOddStep

end CollatzConjecture
