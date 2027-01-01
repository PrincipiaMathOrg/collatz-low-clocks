import Mathlib
import Collatz.Community.Ledger.PeriodicWordFactor

/-!
# Rotation invariance of `gcd(D, N₀)`, wrap-around defects, and the `P`-floor

Notation as in `PeriodicWordFactor` (notes/swarm/gcd-shapes.md §2–§3): `N₀ = wordNumerator`,
`D = cycleDenominator = 2^S − 3^K`, `D₁ = D(u)`, `P = periodicFactor u.sum u.length g`,
`d_w = |D| / gcd(D, N₀)`.

* `gcd_rotate_one`, `gcd_append_comm`, `gcd_rotate` : if `S ≥ 1` then `gcd(D, N₀)` is the same
  for every cyclic rotation of the word. The engine is the landed
  `CycleFormula.wordNumerator_rotate_signed` (`2^a N₀(w ++ [a]) = 3 N₀(a :: w) + D`) together
  with `gcd(D, 6) = 1` (`isCoprime_cycleDenominator_six`). (The landed
  `CommonDenominator.gcd_rotation` is the abstract ℕ-form of the same step for `D > 0`; here `D`
  is a signed integer, so the ℤ form is proved directly.)
* `rep_rotate` : `u₁ ++ (u₂ ++ u₁)^g = (u₁ ++ u₂)^g ++ u₁`, so rotations of periodic words are
  periodic.
* `gcd_dvd_of_rep_wrap_defect` : the one-defect bound of `PeriodicWordFactor.gcd_dvd_of_rep_defect`
  for a defect across the word boundary (`e` moved between the last and the first exponent):
  `gcd(D, N₀(w)) ∣ D₁·gcd(P, 2^e − 1)`; `gcd_dvd_of_rep_wrap_defect_le_two` : `∣ D₁` for `e ≤ 2`.
* `periodicFactor_dvd_reduced`, `periodicFactor_dvd_reduced_of_rep_defect`,
  `periodicFactor_dvd_reduced_of_rep_wrap_defect` : the `P`-floor `P ∣ d_w` (gcd-shapes §3) for
  every word one `t`-defect (`1 ≤ e ≤ 2`) from a periodic word, internal or wrap-around.
-/

namespace CollatzConjecture.PeriodicWordRotation

open CollatzConjecture.CycleWordPower CollatzConjecture.PeriodicWordFactor

/-- `D = 2^S − 3^K` is prime to `6` when `S ≥ 1`, `K ≥ 1`. -/
theorem isCoprime_cycleDenominator_six {w : List ℕ} (hs : 0 < w.sum) (hk : 0 < w.length) :
    IsCoprime (cycleDenominator w) 6 := by
  have h2 : ¬ (2 : ℤ) ∣ cycleDenominator w := by
    intro h
    have h1 : (2 : ℤ) ∣ 2 ^ w.sum := dvd_pow_self 2 hs.ne'
    have h3 : (2 : ℤ) ∣ 3 ^ w.length := by
      have := dvd_sub h1 h
      simpa [cycleDenominator] using this
    have := Prime.dvd_of_dvd_pow Int.prime_two h3
    norm_num at this
  have h3 : ¬ (3 : ℤ) ∣ cycleDenominator w := by
    intro h
    have h1 : (3 : ℤ) ∣ 3 ^ w.length := dvd_pow_self 3 hk.ne'
    have h4 : (3 : ℤ) ∣ 2 ^ w.sum := by
      have := dvd_add h h1
      simpa [cycleDenominator] using this
    have := Prime.dvd_of_dvd_pow Int.prime_three h4
    norm_num at this
  have c2 : IsCoprime (cycleDenominator w) 2 :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by
      have := Int.gcd_dvd_right (cycleDenominator w) 2
      have hle : Int.gcd (cycleDenominator w) 2 ∣ 2 := by exact_mod_cast this
      rcases (Nat.dvd_prime Nat.prime_two).mp hle with h | h
      · exact h
      · exfalso; apply h2
        have := Int.gcd_dvd_left (cycleDenominator w) 2
        rwa [h] at this))
  have c3 : IsCoprime (cycleDenominator w) 3 :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by
      have := Int.gcd_dvd_right (cycleDenominator w) 3
      have hle : Int.gcd (cycleDenominator w) 3 ∣ 3 := by exact_mod_cast this
      rcases (Nat.dvd_prime Nat.prime_three).mp hle with h | h
      · exact h
      · exfalso; apply h3
        have := Int.gcd_dvd_left (cycleDenominator w) 3
        rwa [h] at this))
  rw [show (6 : ℤ) = 2 * 3 by norm_num]
  exact c2.mul_right c3

/-- If `x·B = y·A + m·D` with `x, y` prime to `D`, then `gcd(D, A) = gcd(D, B)`. -/
theorem gcd_eq_of_unit_relation {D A B x y m : ℤ} (hx : IsCoprime x D) (hy : IsCoprime y D)
    (h : x * B = y * A + m * D) : Int.gcd D B = Int.gcd D A := by
  apply Nat.dvd_antisymm
  · have hG : ((Int.gcd D B : ℕ) : ℤ) ∣ A := by
      have hD : ((Int.gcd D B : ℕ) : ℤ) ∣ D := Int.gcd_dvd_left _ _
      have hB : ((Int.gcd D B : ℕ) : ℤ) ∣ B := Int.gcd_dvd_right _ _
      have : ((Int.gcd D B : ℕ) : ℤ) ∣ y * A := by
        have := dvd_sub (hB.mul_left x) (hD.mul_left m)
        rwa [h, add_sub_cancel_right] at this
      exact (hy.symm.of_isCoprime_of_dvd_left hD).dvd_of_dvd_mul_left this
    have := Int.dvd_coe_gcd (Int.gcd_dvd_left D B) hG
    exact_mod_cast this
  · have hG : ((Int.gcd D A : ℕ) : ℤ) ∣ B := by
      have hD : ((Int.gcd D A : ℕ) : ℤ) ∣ D := Int.gcd_dvd_left _ _
      have hA : ((Int.gcd D A : ℕ) : ℤ) ∣ A := Int.gcd_dvd_right _ _
      have : ((Int.gcd D A : ℕ) : ℤ) ∣ x * B := by
        rw [h]; exact dvd_add (hA.mul_left y) (hD.mul_left m)
      exact (hx.symm.of_isCoprime_of_dvd_left hD).dvd_of_dvd_mul_left this
    have := Int.dvd_coe_gcd (Int.gcd_dvd_left D A) hG
    exact_mod_cast this

/-- One-letter rotation: `gcd(D, N₀)` is the same for `a :: w` and `w ++ [a]` (`S ≥ 1`). -/
theorem gcd_rotate_one (a : ℕ) (w : List ℕ) (hs : 0 < (a :: w).sum) :
    Int.gcd (cycleDenominator (w ++ [a])) (wordNumerator (w ++ [a])) =
      Int.gcd (cycleDenominator (a :: w)) (wordNumerator (a :: w)) := by
  have h6 := isCoprime_cycleDenominator_six hs (by simp)
  have h2 : IsCoprime (2 : ℤ) (cycleDenominator (a :: w)) := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num] at h6
    exact h6.of_mul_right_left.symm
  have h3 : IsCoprime (3 : ℤ) (cycleDenominator (a :: w)) := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num] at h6
    exact h6.of_mul_right_right.symm
  rw [cycleDenominator_rotate]
  exact gcd_eq_of_unit_relation (m := 1) h2.pow_left h3
    (by rw [wordNumerator_rotate_signed]; ring)

/-- Rotation invariance: `gcd(D, N₀(v ++ u)) = gcd(D, N₀(u ++ v))` when `S ≥ 1`. -/
theorem gcd_append_comm (u v : List ℕ) (hs : 0 < (u ++ v).sum) :
    Int.gcd (cycleDenominator (v ++ u)) (wordNumerator (v ++ u)) =
      Int.gcd (cycleDenominator (u ++ v)) (wordNumerator (u ++ v)) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    have h1 := ih (v ++ [a]) (by simp [List.sum_append] at hs ⊢; omega)
    have h2 := gcd_rotate_one a (u ++ v) (by simpa using hs)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢
    rw [← h2, ← h1]

/-- `gcd(D, N₀)` is invariant under every `List.rotate` (`S ≥ 1`). -/
theorem gcd_rotate (w : List ℕ) (n : ℕ) (hs : 0 < w.sum) :
    Int.gcd (cycleDenominator (w.rotate n)) (wordNumerator (w.rotate n)) =
      Int.gcd (cycleDenominator w) (wordNumerator w) := by
  rw [List.rotate_eq_drop_append_take_mod]
  conv_rhs => rw [← List.take_append_drop (n % w.length) w]
  apply gcd_append_comm
  rwa [List.take_append_drop]

/-- Rotations of periodic words are periodic: `u₁ ++ (u₂ ++ u₁)^g = (u₁ ++ u₂)^g ++ u₁`. -/
theorem rep_rotate (u₁ u₂ : List ℕ) (g : ℕ) :
    u₁ ++ rep (u₂ ++ u₁) g = rep (u₁ ++ u₂) g ++ u₁ := by
  induction g with
  | zero => simp [rep]
  | succ g ih => simp only [rep, List.append_assoc, ← ih]

/-- **Wrap-around defect.** Let `w` arise from the periodic word `u^g` by moving `e` units between
the last and the first exponent (in either direction). Then
`gcd(D, N₀(w)) ∣ D₁·gcd(P, 2^e − 1)`. -/
theorem gcd_dvd_of_rep_wrap_defect (u m : List ℕ) (p q e g : ℕ) (hs : 0 < u.sum)
    (hk : 0 < u.length) (hg : 0 < g) {w : List ℕ}
    (h : (rep u g = (p + e) :: (m ++ [q]) ∧ w = p :: (m ++ [q + e])) ∨
      (rep u g = p :: (m ++ [q + e]) ∧ w = (p + e) :: (m ++ [q]))) :
    Int.gcd (cycleDenominator w) (wordNumerator w) ∣
      (cycleDenominator u).natAbs * Int.gcd (periodicFactor u.sum u.length g) (2 ^ e - 1) := by
  obtain ⟨a, u₀, rfl⟩ : ∃ a u₀, u = a :: u₀ := by
    cases u with
    | nil => simp at hk
    | cons a u₀ => exact ⟨a, u₀, rfl⟩
  have hrot := rep_rotate [a] u₀ g
  simp only [List.singleton_append] at hrot
  have hsum : (u₀ ++ [a]).sum = (a :: u₀).sum := by simp [List.sum_append]; omega
  have hlen : (u₀ ++ [a]).length = (a :: u₀).length := by simp
  have hD : cycleDenominator (u₀ ++ [a]) = cycleDenominator (a :: u₀) :=
    cycleDenominator_rotate a u₀
  have hs' : 0 < (u₀ ++ [a]).sum := hsum ▸ hs
  have hk' : 0 < (u₀ ++ [a]).length := by simp
  have hwsum : ∀ {x : List ℕ}, rep (a :: u₀) g = x → 0 < x.sum := by
    rintro x rfl; rw [rep_sum]; exact Nat.mul_pos hg hs
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · -- `rep u g = (p+e) :: m ++ [q]`, `w = p :: m ++ [q+e]`
    rw [h1] at hrot
    simp only [List.cons_append, List.cons.injEq] at hrot
    obtain ⟨ha, hr⟩ := hrot
    subst a
    have hr' : rep (u₀ ++ [p + e]) g = m ++ q :: (p + e) :: [] := by rw [hr]; simp
    have hws : 0 < ([p] ++ (m ++ [q + e])).sum := by
      have := hwsum h1; simp [List.sum_append] at this ⊢; omega
    have hrw := gcd_append_comm [p] (m ++ [q + e]) hws
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hrw
    rw [← hrw]
    have H := gcd_dvd_of_rep_defect (u₀ ++ [p + e]) m [] q p e g hs' hk' hg
      (w := m ++ (q + e) :: p :: []) (Or.inr ⟨hr', rfl⟩)
    rwa [hD, hsum, hlen] at H
  · -- `rep u g = p :: m ++ [q+e]`, `w = (p+e) :: m ++ [q]`
    rw [h1] at hrot
    simp only [List.cons_append, List.cons.injEq] at hrot
    obtain ⟨ha, hr⟩ := hrot
    subst a
    have hr' : rep (u₀ ++ [p]) g = m ++ (q + e) :: p :: [] := by rw [hr]; simp
    have hws : 0 < ([p + e] ++ (m ++ [q])).sum := by
      have := hwsum h1; simp [List.sum_append] at this ⊢; omega
    have hrw := gcd_append_comm [p + e] (m ++ [q]) hws
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hrw
    rw [← hrw]
    have H := gcd_dvd_of_rep_defect (u₀ ++ [p]) m [] q p e g hs' hk' hg
      (w := m ++ q :: (p + e) :: []) (Or.inl ⟨hr', rfl⟩)
    rwa [hD, hsum, hlen] at H

theorem gcd_periodicFactor_two_pow_sub_one {s k g e : ℕ} (hk : 0 < k) (hg : 0 < g)
    (he0 : 0 < e) (he : e ≤ 2) : Int.gcd (periodicFactor s k g) (2 ^ e - 1) = 1 := by
  have h3 := three_not_dvd_periodicFactor s hk g hg
  interval_cases e
  · simp
  · rw [show ((2 : ℤ) ^ 2 - 1) = ((3 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3))

/-- Wrap-around defect with `1 ≤ e ≤ 2`: `gcd(D, N₀(w)) ∣ D₁`. -/
theorem gcd_dvd_of_rep_wrap_defect_le_two (u m : List ℕ) (p q e g : ℕ) (hs : 0 < u.sum)
    (hk : 0 < u.length) (hg : 0 < g) (he0 : 0 < e) (he : e ≤ 2) {w : List ℕ}
    (h : (rep u g = (p + e) :: (m ++ [q]) ∧ w = p :: (m ++ [q + e])) ∨
      (rep u g = p :: (m ++ [q + e]) ∧ w = (p + e) :: (m ++ [q]))) :
    Int.gcd (cycleDenominator w) (wordNumerator w) ∣ (cycleDenominator u).natAbs := by
  have H := gcd_dvd_of_rep_wrap_defect u m p q e g hs hk hg h
  rwa [gcd_periodicFactor_two_pow_sub_one hk hg he0 he, mul_one] at H

/-- Abstract `P`-floor: if `D = D₁·P` and `gcd(D, N) ∣ |D₁|` then `P ∣ |D| / gcd(D, N)`. -/
theorem periodicFactor_dvd_reduced {D D₁ N : ℤ} {P : ℕ} (hD : D = D₁ * P)
    (hG : Int.gcd D N ∣ D₁.natAbs) : P ∣ D.natAbs / Int.gcd D N := by
  obtain ⟨c, hc⟩ := hG
  have hDabs : D.natAbs = Int.gcd D N * c * P := by
    rw [← hc, ← Int.natAbs_natCast P, ← Int.natAbs_mul, ← hD]
  rcases Nat.eq_zero_or_pos (Int.gcd D N) with h0 | hpos
  · rw [h0]; simp
  · rw [hDabs, mul_assoc, Nat.mul_div_cancel_left _ hpos]
    exact dvd_mul_left _ _

/-- **`P`-floor, internal defect** (gcd-shapes §3): `P ∣ d_w` for `w` one `t`-defect
(`1 ≤ e ≤ 2`) from `u^g`. -/
theorem periodicFactor_dvd_reduced_of_rep_defect (u x y : List ℕ) (p q e g : ℕ)
    (hs : 0 < u.sum) (hk : 0 < u.length) (hg : 0 < g) (he0 : 0 < e) (he : e ≤ 2) {w : List ℕ}
    (h : (rep u g = x ++ (p + e) :: q :: y ∧ w = x ++ p :: (q + e) :: y) ∨
      (rep u g = x ++ p :: (q + e) :: y ∧ w = x ++ (p + e) :: q :: y)) :
    periodicFactor u.sum u.length g ∣
      (cycleDenominator w).natAbs / Int.gcd (cycleDenominator w) (wordNumerator w) := by
  have hG := gcd_dvd_of_rep_defect_le_two u x y p q e g hs hk hg he0 he h
  have hD : cycleDenominator w = cycleDenominator u * periodicFactor u.sum u.length g := by
    rw [← cycleDenominator_rep]
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · rw [h1, cycleDenominator_transfer]
    · rw [h1, cycleDenominator_transfer]
  exact periodicFactor_dvd_reduced hD hG

/-- **`P`-floor, wrap-around defect**: `P ∣ d_w` for `w` one wrap defect (`1 ≤ e ≤ 2`) from
`u^g`. -/
theorem periodicFactor_dvd_reduced_of_rep_wrap_defect (u m : List ℕ) (p q e g : ℕ)
    (hs : 0 < u.sum) (hk : 0 < u.length) (hg : 0 < g) (he0 : 0 < e) (he : e ≤ 2) {w : List ℕ}
    (h : (rep u g = (p + e) :: (m ++ [q]) ∧ w = p :: (m ++ [q + e])) ∨
      (rep u g = p :: (m ++ [q + e]) ∧ w = (p + e) :: (m ++ [q]))) :
    periodicFactor u.sum u.length g ∣
      (cycleDenominator w).natAbs / Int.gcd (cycleDenominator w) (wordNumerator w) := by
  have hG := gcd_dvd_of_rep_wrap_defect_le_two u m p q e g hs hk hg he0 he h
  have hD : cycleDenominator w = cycleDenominator u * periodicFactor u.sum u.length g := by
    rw [← cycleDenominator_rep]
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · rw [h1]; simp only [cycleDenominator, List.sum_cons, List.sum_append, List.length_cons,
        List.length_append]
      congr 2; ring
    · rw [h1]; simp only [cycleDenominator, List.sum_cons, List.sum_append, List.length_cons,
        List.length_append]
      congr 2; ring
  exact periodicFactor_dvd_reduced hD hG

end CollatzConjecture.PeriodicWordRotation

#print axioms CollatzConjecture.PeriodicWordRotation.gcd_rotate
#print axioms CollatzConjecture.PeriodicWordRotation.gcd_dvd_of_rep_wrap_defect
#print axioms CollatzConjecture.PeriodicWordRotation.periodicFactor_dvd_reduced_of_rep_defect
#print axioms CollatzConjecture.PeriodicWordRotation.periodicFactor_dvd_reduced_of_rep_wrap_defect
