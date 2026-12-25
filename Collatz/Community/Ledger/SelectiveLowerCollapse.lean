import Mathlib
import Collatz.Community.Ledger.SelectiveQlist
import Collatz.Community.Ledger.SelectiveLeafRows

/-!
# Selective cover lower-arm collapse

Part `lean-050b09019857`. Gate-free collapse of `B = 3034 + 36864q`
to `1 + 2 * 3^58 * t'` where `5120 + 62208q = 2^120 * t'`.
Split from `SelectiveLowerArm` to fit the check time budget.
-/

namespace CollatzConjecture.SelectiveQlist

open TriplingJoint224225Seven (marks)
open TriplingJoint224225SevenInterval (cover)


/-- Local copy of `Step` from `SelectiveInitialRun` (same definition),
kept local so this file does not import `SelectiveInitialRun`. -/
def StepC (z y : ℕ) : Prop :=
  Qboth marks cover z = Qboth marks cover y ∧
  Qlist marks cover z = Qlist marks cover y

theorem StepC.refl (z : ℕ) : StepC z z := ⟨rfl, rfl⟩

theorem StepC.trans {x y z : ℕ} (h1 : StepC x y) (h2 : StepC y z) :
    StepC x z :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem StepC.of_row {z y : ℕ} (hz : 2 ≤ z)
    (hg : leafGates marks 38 cover 2 1 (z - 2) = [])
    (hgc : leafGatesChosen marks 38 cover 2 1 (z - 2) = [])
    (hs : leafSuccs marks 38 cover 2 1 (z - 2) = [y])
    (hsc : leafSuccChosen marks 38 cover 2 1 (z - 2) = [y]) :
    StepC z y :=
  Q_eq_of_gateFree_step TriplingJoint224225SevenInterval.checked hz hg hs hgc hsc

set_option maxHeartbeats 1600000 in
theorem lower_collapse {q t' : ℕ}
    (ht_eq : 5120 + 62208 * q = 2 ^ 120 * t')
    (ht6561 : (5120 + 62208 * q) % 6561 = 17) :
    StepC (3034 + 36864 * q) (1 + 3 ^ 58 * 2 ^ 1 * t') := by
  have hz5 : (379 + 4608 * q) % 62208 = 7291 := by
    clear ht_eq
    -- ht6561 : (5120 + 62208q) % 6561 = 17 forces q ≡ 15 (mod 27)
    have hq : q % 27 = 15 := by omega
    obtain ⟨r, hr⟩ : ∃ r, q = 27 * r + 15 := ⟨q / 27, by omega⟩
    rw [hr]
    omega
  have hz6 : 361 + 4374 * q = 1 + 3 ^ 2 * 2 ^ 113 * t' := by
    have h128 : 128 * (361 + 4374 * q) = 128 * (1 + 3 ^ 2 * 2 ^ 113 * t') := by
      linear_combination 9 * ht_eq
    exact Nat.mul_left_cancel (by norm_num) h128
  -- 56 steps of (5,4): w m = 1 + 3^(m+2) * 2^(113-2m) * t'
  have ht'pos : 1 ≤ t' := by
    clear ht6561 hz5 hz6
    rcases Nat.eq_zero_or_pos t' with h | h
    · rw [h, mul_zero] at ht_eq; omega
    · exact h
  have hpre : StepC (3034 + 36864 * q) (361 + 4374 * q) := by
    clear ht_eq ht6561 hz6
    have s0 : StepC (3034 + 36864 * q) (1517 + 18432 * q) := by
      obtain ⟨hg, hgc, hs, hsc⟩ := row_2_2 (z := 3034 + 36864 * q) (by omega) (by omega)
      have e : (3034 + 36864 * q) / 2 = 1517 + 18432 * q := by omega
      rw [e] at hs hsc
      exact StepC.of_row (by omega) hg hgc hs hsc
    have s1 : StepC (1517 + 18432 * q) (1138 + 13824 * q) := by
      obtain ⟨hg, hgc, hs, hsc⟩ := row_5_4 (z := 1517 + 18432 * q) (by omega) (by omega)
      have e : (3 * (1517 + 18432 * q) + 1) / 4 = 1138 + 13824 * q := by omega
      rw [e] at hs hsc
      exact StepC.of_row (by omega) hg hgc hs hsc
    have s2 : StepC (1138 + 13824 * q) (569 + 6912 * q) := by
      obtain ⟨hg, hgc, hs, hsc⟩ := row_2_2 (z := 1138 + 13824 * q) (by omega) (by omega)
      have e : (1138 + 13824 * q) / 2 = 569 + 6912 * q := by omega
      rw [e] at hs hsc
      exact StepC.of_row (by omega) hg hgc hs hsc
    have s3 : StepC (569 + 6912 * q) (427 + 5184 * q) := by
      obtain ⟨hg, hgc, hs, hsc⟩ := row_5_4 (z := 569 + 6912 * q) (by omega) (by omega)
      have e : (3 * (569 + 6912 * q) + 1) / 4 = 427 + 5184 * q := by omega
      rw [e] at hs hsc
      exact StepC.of_row (by omega) hg hgc hs hsc
    have s4 : StepC (427 + 5184 * q) (379 + 4608 * q) := by
      obtain ⟨hg, hgc, hs, hsc⟩ := row_139_144 (z := 427 + 5184 * q) (by omega)
      have e : (8 * (427 + 5184 * q) - 5) / 9 = 379 + 4608 * q := by omega
      rw [e] at hs hsc
      exact StepC.of_row (by omega) hg hgc hs hsc
    have s5 : StepC (379 + 4608 * q) (361 + 4374 * q) := by
      obtain ⟨hg, hgc, hs, hsc⟩ := row_lower_7291_62208 hz5
      have e : (243 * (379 + 4608 * q) + 319) / 256 = 361 + 4374 * q := by omega
      rw [e] at hs hsc
      exact StepC.of_row (by omega) hg hgc hs hsc
    -- z₆ = 361 + 4374q = 1 + 9 * 2^113 * t' = w 0
    exact ((((s0.trans s1).trans s2).trans s3).trans s4).trans s5
  have htower : StepC (1 + 3 ^ 2 * 2 ^ 113 * t')
      (1 + 3 ^ 58 * 2 ^ 1 * t') := by
    clear ht_eq ht6561 hz5 hz6 hpre
    -- ht'pos stays for the 2 ≤ w step
    have hw : ∀ d m : ℕ, m + d = 56 →
        StepC (1 + 3 ^ (m + 2) * 2 ^ (113 - 2 * m) * t')
          (1 + 3 ^ 58 * 2 ^ 1 * t') := by
      intro d
      induction d with
      | zero =>
        intro m hm
        have : m = 56 := by omega
        subst this
        -- exponents: 56+2=58, 113-112=1
        show StepC (1 + 3 ^ 58 * 2 ^ 1 * t') (1 + 3 ^ 58 * 2 ^ 1 * t')
        exact StepC.refl _
      | succ d ih =>
        intro m hm
        have hm56 : m < 56 := by omega
        have hstep : StepC (1 + 3 ^ (m + 2) * 2 ^ (113 - 2 * m) * t')
            (1 + 3 ^ (m + 1 + 2) * 2 ^ (113 - 2 * (m + 1)) * t') := by
          have hdiv4 : 4 ∣ 3 ^ (m + 2) * 2 ^ (113 - 2 * m) * t' := by
            obtain ⟨e, he⟩ : ∃ e, 113 - 2 * m = e + 2 := ⟨111 - 2 * m, by omega⟩
            refine ⟨3 ^ (m + 2) * 2 ^ e * t', ?_⟩
            rw [he, pow_add]
            ring
          have hz2 : 2 ≤ 1 + 3 ^ (m + 2) * 2 ^ (113 - 2 * m) * t' := by
            have hpos : 0 < 3 ^ (m + 2) * 2 ^ (113 - 2 * m) * t' :=
              Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _)
                (pow_pos (by norm_num) _)) ht'pos
            omega
          obtain ⟨hg, hgc, hs, hsc⟩ := row_5_4
            (z := 1 + 3 ^ (m + 2) * 2 ^ (113 - 2 * m) * t') hz2 (by omega)
          have e : (3 * (1 + 3 ^ (m + 2) * 2 ^ (113 - 2 * m) * t') + 1) / 4 =
              1 + 3 ^ (m + 1 + 2) * 2 ^ (113 - 2 * (m + 1)) * t' := by
            have h4 : 4 * (1 + 3 ^ (m + 1 + 2) * 2 ^ (113 - 2 * (m + 1)) * t') =
                3 * (1 + 3 ^ (m + 2) * 2 ^ (113 - 2 * m) * t') + 1 := by
              have e1 : 113 - 2 * m = (113 - 2 * (m + 1)) + 2 := by omega
              have e2 : m + 1 + 2 = (m + 2) + 1 := by omega
              rw [e1, e2, pow_add, pow_succ]
              ring
            omega
          rw [e] at hs hsc
          exact StepC.of_row hz2 hg hgc hs hsc
        exact hstep.trans (ih (m + 1) (by omega))
    exact hw 56 0 (by norm_num)
  exact hpre.trans (by rw [hz6]; exact htower)

end CollatzConjecture.SelectiveQlist

#print axioms CollatzConjecture.SelectiveQlist.lower_collapse
