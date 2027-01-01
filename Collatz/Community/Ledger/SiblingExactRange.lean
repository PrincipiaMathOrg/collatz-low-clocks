import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingFarOppositeUniform
import Collatz.Community.Ledger.SiblingSameSignSmallA
import Collatz.Community.Ledger.SiblingOppositeE27

/-!
# Sibling exact range from `(Hpos)` + `(Hneg)` alone (corrected domain)

Assembly of paper note `n-a29b310005` with the `a ≥ 2` correction,
part `lean-6bbc012b3016`.  For a sibling clock tuple
`SiblingClockParametric.SiblingClockTuple P h m d p q B w` with
`P ≥ 8`, conditional only on

* `(Hpos) : ∀ a t, 2 ≤ a → a ≠ 3 → a ≠ 5 → 3^a < 2^t →
    416 * 3^a < 171 * (2^t - 3^a) * 2^a`, and
* `(Hneg) : ∀ a t, 2 ≤ a → a ≠ 2 → a ≠ 3 → a ≠ 4 → 2^t < 3^a →
    272 * 3^a < 45 * (3^a - 2^t) * 2^a`

(the `2 ≤ a` domain is essential: both forms are false at `a = 0, 1`;
the application has `a = h + 2 + d ≥ 2`), we prove
`-wminus ≤ w ≤ wplus` where
`wplus = (19 * 2^(P-3) + 229) / 13` and
`wminus = (5 * 2^(P-2) + 55) / 17` (natural division).

Partition: `q > p` forces `q = P` and, by parity of the clock
equation, `m = 0`, so `p + m < P` is the landed far case
(`SiblingFarOppositeUniform.far`).  Near (`q ≤ p`, so `p = P`):
opposite positive is landed unconditional
(`near_opposite_pos`); opposite negative has `E ≤ 13` by size and
`E > 27` from `(Hpos)` (`e_gt_27` below, the landed
`SiblingOppositeE27.e_gt_27` adapted to the corrected hypothesis);
same-sign non-exception uses `(Hpos)`/`(Hneg)` giving
`104 * 3^d < 19 * E * 2^d` resp. `68 * 3^d < 5 * D * 2^d`, whence
`104 * w < 19 * 2^P` resp. `68 * (-w) < 5 * 2^P`; same-sign
exceptions `a ∈ {3, 5}` / `a ∈ {2, 3, 4}` are the landed
`SiblingSameSignSmallA` cases.  No `(Hopp)`, no `E ∈ {7, 13}`
enumeration, no Step/S claim; `(Hpos)`/`(Hneg)` themselves and the
clock-to-Step bridge remain open.
-/

namespace SiblingExactRange

open SiblingClockParametric

theorem pow2_le {d P : ℕ} (h : d ≤ P) : (2 : ℤ) ^ d ≤ 2 ^ P := by
  have hnat : 2 ^ d ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) h
  have hcast : ((2 ^ d : ℕ) : ℤ) ≤ ((2 ^ P : ℕ) : ℤ) := by
    exact_mod_cast hnat
  push_cast at hcast
  exact hcast

/-- Opposite negative case: `(Hpos)` (corrected `a ≥ 2` form) alone
forces `E = 2^t - 3^a > 27`.  Adapted from the landed
`SiblingOppositeE27.e_gt_27`, whose hypothesis lacked `2 ≤ a`. -/
theorem e_gt_27 (P h d a t : ℕ) (w : ℤ)
    (hP : 8 ≤ P)
    (ha : a = h + 2 + d)
    (hEpos : 0 < (2 : ℤ) ^ t - 3 ^ a)
    (hopp : ((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) < -w)
    (hprod : ((2 : ℤ) ^ t - 3 ^ a) * (-w) < 2 ^ d)
    (Hpos : ∀ a t : ℕ, 2 ≤ a → a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a) :
    27 < (2 : ℤ) ^ t - 3 ^ a := by
  by_contra hle
  push Not at hle
  by_cases ha6 : 6 ≤ a
  · have hlt_nat : 3 ^ a < 2 ^ t := by
      have hcast : ((3 ^ a : ℕ) : ℤ) < ((2 ^ t : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast hcast
    have hH := Hpos a t (by omega) (by omega) (by omega) hlt_nat
    have hE_nat : 2 ^ t - 3 ^ a ≤ 27 := by
      have hcast : (((2 ^ t - 3 ^ a : ℕ)) : ℤ) ≤ 27 := by
        rw [Nat.cast_sub (le_of_lt hlt_nat)]
        push_cast
        linarith
      exact_mod_cast hcast
    have hle27 : 171 * (2 ^ t - 3 ^ a) * 2 ^ a ≤ 171 * 27 * 2 ^ a :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 171 hE_nat) (le_refl _)
    have hcontra := SiblingOppositeE27.pow_bound a ha6
    omega
  · have hd : d ≤ 3 := by omega
    have h2d : (2 : ℤ) ^ d ≤ 8 := by
      have h := pow2_le hd
      norm_num at h
      exact h
    have hw : 23 ≤ -w := by
      have hwm := SiblingOppositeE27.wminus_ge P hP
      have hcast : (22 : ℤ) ≤ ((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) := by
        exact_mod_cast hwm
      linarith
    have hE1 : (1 : ℤ) ≤ (2 : ℤ) ^ t - 3 ^ a := by linarith
    have hprod_ge : (23 : ℤ) ≤ ((2 : ℤ) ^ t - 3 ^ a) * (-w) := by
      calc (23 : ℤ) = 1 * 23 := by norm_num
        _ ≤ ((2 : ℤ) ^ t - 3 ^ a) * (-w) :=
            mul_le_mul hE1 hw (by norm_num) (by linarith)
    linarith

/-- Main assembly: `-wminus ≤ w ≤ wplus` conditional only on
`(Hpos)` and `(Hneg)` in the corrected `a ≥ 2` form. -/
theorem exact_range (P h m d p q : ℕ) (B w : ℤ) (hP : 8 ≤ P)
    (htuple : SiblingClockTuple P h m d p q B w)
    (Hpos : ∀ a t : ℕ, 2 ≤ a → a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a)
    (Hneg : ∀ a t : ℕ, 2 ≤ a → a ≠ 2 → a ≠ 3 → a ≠ 4 → 2 ^ t < 3 ^ a →
      272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w ∧
      w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  obtain ⟨hdp, hmax, hB1, hB2, heq⟩ := htuple
  have htuple' : SiblingClockTuple P h m d p q B w :=
    ⟨hdp, hmax, hB1, hB2, heq⟩
  by_cases hnear : q ≤ p
  · -- NEAR case: `p = P`.
    obtain ⟨hpP, hEq, hprodle⟩ :=
      SiblingFarOppositeUniform.near_eq P h m d p q B w hP htuple' hnear
    rw [hpP] at hdp hB2
    set a : ℕ := h + 2 + d with ha_def
    set t : ℕ := P + m - q with ht_def
    set D : ℤ := (3 : ℤ) ^ a - 2 ^ t with hD_def
    set E : ℤ := (2 : ℤ) ^ t - 3 ^ a with hE_def
    set u : ℤ := (2 : ℤ) ^ (P - q) with hu_def
    have ha2 : 2 ≤ a := by omega
    have hS : (3 : ℤ) ^ a = 9 * 3 ^ h * 3 ^ d := by
      rw [ha_def, pow_add, pow_add]
      ring
    have hT : (2 : ℤ) ^ a = 4 * 2 ^ h * 2 ^ d := by
      rw [ha_def, pow_add, pow_add]
      ring
    have h23h : (2 : ℤ) ^ h ≤ 3 ^ h := by
      have hnat : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by norm_num) h
      have hcast : ((2 ^ h : ℕ) : ℤ) ≤ ((3 ^ h : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have huP : u ≤ (2 : ℤ) ^ P := pow2_le (by omega)
    have hut : u ≤ (2 : ℤ) ^ t := pow2_le (by omega)
    have hu1 : (1 : ℤ) ≤ u := one_le_pow₀ (by norm_num)
    -- `2^d * (B + u) < 3^d * 2^P`.
    have hBplus : (2 : ℤ) ^ d * (B + u) < 3 ^ d * 2 ^ P := by
      have hBu : B + u ≤ (3 : ℤ) ^ d * (2 ^ (P - d) - 1) := by
        linarith [hB2, huP]
      have hPP : (2 : ℤ) ^ d * 2 ^ (P - d) = 2 ^ P := by
        rw [← pow_add]
        congr 1
        omega
      have hexpand : (2 : ℤ) ^ d * (3 ^ d * (2 ^ (P - d) - 1)) =
          3 ^ d * 2 ^ P - 2 ^ d * 3 ^ d := by
        linear_combination 3 ^ d * hPP
      have hmul := mul_le_mul_of_nonneg_left hBu
        (le_of_lt (pow_pos (show (0 : ℤ) < 2 by norm_num) d))
      rw [hexpand] at hmul
      have hpos : (0 : ℤ) < 2 ^ d * 3 ^ d := by positivity
      linarith
    have hD0 : D ≠ 0 := by
      intro hDz
      obtain ⟨k, hk | hk⟩ := SiblingFarOppositeUniform.two_pow_mod3 t
      · obtain ⟨j, hj⟩ : ∃ j : ℤ, (3 : ℤ) ^ a = 3 * j :=
          ⟨3 * 3 ^ h * 3 ^ d, by rw [hS]; ring⟩
        rw [hD_def] at hDz
        omega
      · obtain ⟨j, hj⟩ : ∃ j : ℤ, (3 : ℤ) ^ a = 3 * j :=
          ⟨3 * 3 ^ h * 3 ^ d, by rw [hS]; ring⟩
        rw [hD_def] at hDz
        omega
    -- Upper bound `w ≤ wplus`.
    have hupper : w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
      by_cases hw0 : w ≤ 0
      · have hnn : (0 : ℤ) ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
          positivity
        linarith
      push Not at hw0
      rcases lt_trichotomy D 0 with hDneg | hDz | hDpos
      · -- Same-sign positive: `E > 0`, `w * E = B + u`.
        have hEpos : 0 < E := by rw [hD_def] at hDneg; rw [hE_def]; linarith
        have hprodE : w * E = B + u := by
          rw [hE_def]
          linear_combination -hEq
        by_cases ha3 : a = 3
        · apply SiblingSameSignSmallA.pos_a3 P d t B u w hP (by omega)
            hB2 huP hut _ _
          · have hEeq : E = (2 : ℤ) ^ t - 27 := by
              rw [hE_def, ha3]; norm_num
            rw [← hEeq]; exact hprodE
          · have hEeq : E = (2 : ℤ) ^ t - 27 := by
              rw [hE_def, ha3]; norm_num
            rw [← hEeq]; exact hEpos
        by_cases ha5 : a = 5
        · apply SiblingSameSignSmallA.pos_a5 P d t B u w hP (by omega)
            hB2 huP hut _ _
          · have hEeq : E = (2 : ℤ) ^ t - 243 := by
              rw [hE_def, ha5]; norm_num
            rw [← hEeq]; exact hprodE
          · have hEeq : E = (2 : ℤ) ^ t - 243 := by
              rw [hE_def, ha5]; norm_num
            rw [← hEeq]; exact hEpos
        -- Non-exception: `(Hpos)` gives `104 * w < 19 * 2^P`.
        have hlt_nat : 3 ^ a < 2 ^ t := by
          have hcast : ((3 ^ a : ℕ) : ℤ) < ((2 ^ t : ℕ) : ℤ) := by
            push_cast
            rw [hE_def] at hEpos
            linarith
          exact_mod_cast hcast
        have hHnat := Hpos a t ha2 ha3 ha5 hlt_nat
        have hHint : 416 * (3 : ℤ) ^ a < 171 * E * 2 ^ a := by
          have hEcast : (((2 ^ t - 3 ^ a : ℕ)) : ℤ) = E := by
            rw [hE_def, Nat.cast_sub (le_of_lt hlt_nat)]
            push_cast
            ring
          calc 416 * (3 : ℤ) ^ a = ((416 * 3 ^ a : ℕ) : ℤ) := by
                push_cast; ring
            _ < ((171 * (2 ^ t - 3 ^ a) * 2 ^ a : ℕ) : ℤ) := by
                exact_mod_cast hHnat
            _ = 171 * E * 2 ^ a := by
                rw [← hEcast]; push_cast; ring
        have hkey : 104 * (3 : ℤ) ^ d < 19 * E * 2 ^ d := by
          have hmul : (36 * (3 : ℤ) ^ h) * (104 * 3 ^ d) <
              (36 * 3 ^ h) * (19 * E * 2 ^ d) := by
            calc (36 * (3 : ℤ) ^ h) * (104 * 3 ^ d)
                = 416 * (3 : ℤ) ^ a := by rw [hS]; ring
              _ < 171 * E * 2 ^ a := hHint
              _ = 171 * E * (4 * 2 ^ h * 2 ^ d) := by rw [hT]
              _ ≤ 171 * E * (4 * 3 ^ h * 2 ^ d) := by
                  apply mul_le_mul_of_nonneg_left _ (by linarith [hEpos])
                  apply mul_le_mul_of_nonneg_right _
                    (le_of_lt (pow_pos (show (0 : ℤ) < 2 by norm_num) d))
                  exact mul_le_mul_of_nonneg_left h23h (by norm_num)
              _ = (36 * 3 ^ h) * (19 * E * 2 ^ d) := by ring
          exact lt_of_mul_lt_mul_left hmul (by positivity)
        have h104 : 104 * w < 19 * (2 : ℤ) ^ P := by
          have h1 : (104 * w) * (3 : ℤ) ^ d < (19 * 2 ^ P) * 3 ^ d := by
            calc (104 * w) * (3 : ℤ) ^ d = w * (104 * 3 ^ d) := by ring
              _ < w * (19 * E * 2 ^ d) :=
                  mul_lt_mul_of_pos_left hkey hw0
              _ = 19 * ((2 : ℤ) ^ d * (B + u)) := by
                  rw [← hprodE]; ring
              _ < 19 * (3 ^ d * 2 ^ P) :=
                  mul_lt_mul_of_pos_left hBplus (by norm_num)
              _ = (19 * 2 ^ P) * 3 ^ d := by ring
          exact lt_of_mul_lt_mul_right h1
            (le_of_lt (pow_pos (show (0 : ℤ) < 3 by norm_num) d))
        apply SiblingSameSignSmallA.le_wplus
        obtain ⟨hP8, -, -, -⟩ := SiblingSameSignSmallA.pow_rel P hP
        linarith
      · exact absurd hDz hD0
      · -- Opposite positive: landed unconditional.
        by_cases hw : w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ)
        · exact hw
        · exfalso
          push Not at hw
          exact SiblingFarOppositeUniform.near_opposite_pos P h m d p q
            B w hP htuple' hnear hw hDpos
    -- Lower bound `-w ≤ wminus`.
    have hlower : -w ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
      by_cases hv0 : -w ≤ 0
      · have hnn : (0 : ℤ) ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) := by
          positivity
        linarith
      push Not at hv0
      rcases lt_trichotomy D 0 with hDneg | hDz | hDpos
      · -- Opposite negative: `E > 0`, size `E ≤ 13`, but `E > 27`.
        by_cases hv : -w ≤ (((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ)
        · exact hv
        · exfalso
          push Not at hv
          have hEpos : 0 < E := by rw [hD_def] at hDneg; rw [hE_def]; linarith
          have hEv : E * (-w) = -u - B := by
            rw [hE_def]
            linear_combination hEq
          have hsize : E ≤ 13 := by
            by_contra hE14
            push Not at hE14
            have h14 : (2 : ℤ) ^ P - 1 <
                14 * ((((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) + 1) := by
              have hnat : (2 : ℕ) ^ P - 1 <
                  14 * ((5 * 2 ^ (P - 2) + 55) / 17 + 1) := by
                have hY : (2 : ℕ) ^ P = 4 * 2 ^ (P - 2) := by
                  obtain ⟨n, rfl⟩ : ∃ n, P = n + 8 := ⟨P - 8, by omega⟩
                  rw [show n + 8 - 2 = n + 6 by omega, pow_add, pow_add]
                  ring
                omega
              calc (2 : ℤ) ^ P - 1 = (((2 ^ P - 1 : ℕ)) : ℤ) := by
                    rw [Nat.cast_sub Nat.one_le_two_pow]
                    push_cast
                    ring
                _ < ((14 * ((5 * 2 ^ (P - 2) + 55) / 17 + 1) : ℕ) : ℤ) := by
                    exact_mod_cast hnat
                _ = 14 * ((((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) + 1) := by
                    push_cast
                    ring
            have hmul : 14 * ((((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) + 1) ≤
                E * (-w) :=
              mul_le_mul (by linarith) (by linarith) (by positivity)
                (by linarith)
            linarith [hEv, hprodle]
          have hprodlt : E * (-w) < (2 : ℤ) ^ d := by
            linarith [hEv, hB1, hu1]
          have h27 := e_gt_27 P h d a t w hP rfl hEpos hv hprodlt Hpos
          linarith
      · exact absurd hDz hD0
      · -- Same-sign negative: `D > 0`, `(-w) * D = B + u`.
        have hprodD : (-w) * D = B + u := by
          rw [hD_def]
          linear_combination -hEq
        by_cases ha2eq : a = 2
        · apply SiblingSameSignSmallA.neg_a2 P d t B u w hP (by omega)
            hB2 hut _ _
          · have hDeq : D = 9 - (2 : ℤ) ^ t := by
              rw [hD_def, ha2eq]; norm_num
            rw [← hDeq]; exact hprodD
          · have hDeq : D = 9 - (2 : ℤ) ^ t := by
              rw [hD_def, ha2eq]; norm_num
            rw [← hDeq]; exact hDpos
        by_cases ha3 : a = 3
        · apply SiblingSameSignSmallA.neg_a3 P d t B u w hP (by omega)
            hB2 hut _ _
          · have hDeq : D = 27 - (2 : ℤ) ^ t := by
              rw [hD_def, ha3]; norm_num
            rw [← hDeq]; exact hprodD
          · have hDeq : D = 27 - (2 : ℤ) ^ t := by
              rw [hD_def, ha3]; norm_num
            rw [← hDeq]; exact hDpos
        by_cases ha4 : a = 4
        · apply SiblingSameSignSmallA.neg_a4 P d t B u w hP (by omega)
            hB2 hut _ _
          · have hDeq : D = 81 - (2 : ℤ) ^ t := by
              rw [hD_def, ha4]; norm_num
            rw [← hDeq]; exact hprodD
          · have hDeq : D = 81 - (2 : ℤ) ^ t := by
              rw [hD_def, ha4]; norm_num
            rw [← hDeq]; exact hDpos
        -- Non-exception: `(Hneg)` gives `68 * (-w) < 5 * 2^P`.
        have hlt_nat : 2 ^ t < 3 ^ a := by
          have hcast : ((2 ^ t : ℕ) : ℤ) < ((3 ^ a : ℕ) : ℤ) := by
            push_cast
            rw [hD_def] at hDpos
            linarith
          exact_mod_cast hcast
        have hHnat := Hneg a t ha2 ha2eq ha3 ha4 hlt_nat
        have hHint : 272 * (3 : ℤ) ^ a < 45 * D * 2 ^ a := by
          have hDcast : (((3 ^ a - 2 ^ t : ℕ)) : ℤ) = D := by
            rw [hD_def, Nat.cast_sub (le_of_lt hlt_nat)]
            push_cast
            ring
          calc 272 * (3 : ℤ) ^ a = ((272 * 3 ^ a : ℕ) : ℤ) := by
                push_cast; ring
            _ < ((45 * (3 ^ a - 2 ^ t) * 2 ^ a : ℕ) : ℤ) := by
                exact_mod_cast hHnat
            _ = 45 * D * 2 ^ a := by
                rw [← hDcast]; push_cast; ring
        have hkey : 68 * (3 : ℤ) ^ d < 5 * D * 2 ^ d := by
          have hmul : (36 * (3 : ℤ) ^ h) * (68 * 3 ^ d) <
              (36 * 3 ^ h) * (5 * D * 2 ^ d) := by
            calc (36 * (3 : ℤ) ^ h) * (68 * 3 ^ d)
                = 272 * (3 : ℤ) ^ a := by rw [hS]; ring
              _ < 45 * D * 2 ^ a := hHint
              _ = 45 * D * (4 * 2 ^ h * 2 ^ d) := by rw [hT]
              _ ≤ 45 * D * (4 * 3 ^ h * 2 ^ d) := by
                  apply mul_le_mul_of_nonneg_left _ (by linarith [hDpos])
                  apply mul_le_mul_of_nonneg_right _
                    (le_of_lt (pow_pos (show (0 : ℤ) < 2 by norm_num) d))
                  exact mul_le_mul_of_nonneg_left h23h (by norm_num)
              _ = (36 * 3 ^ h) * (5 * D * 2 ^ d) := by ring
          exact lt_of_mul_lt_mul_left hmul (by positivity)
        have h68 : 68 * (-w) < 5 * (2 : ℤ) ^ P := by
          have h1 : (68 * (-w)) * (3 : ℤ) ^ d < (5 * 2 ^ P) * 3 ^ d := by
            calc (68 * (-w)) * (3 : ℤ) ^ d = (-w) * (68 * 3 ^ d) := by ring
              _ < (-w) * (5 * D * 2 ^ d) :=
                  mul_lt_mul_of_pos_left hkey hv0
              _ = 5 * ((2 : ℤ) ^ d * (B + u)) := by
                  rw [← hprodD]; ring
              _ < 5 * (3 ^ d * 2 ^ P) :=
                  mul_lt_mul_of_pos_left hBplus (by norm_num)
              _ = (5 * 2 ^ P) * 3 ^ d := by ring
          exact lt_of_mul_lt_mul_right h1
            (le_of_lt (pow_pos (show (0 : ℤ) < 3 by norm_num) d))
        apply SiblingSameSignSmallA.le_wminus
        obtain ⟨hP8, -, hP2, -⟩ := SiblingSameSignSmallA.pow_rel P hP
        linarith
    exact ⟨by linarith, hupper⟩
  · -- FAR case: `q > p`, so `q = P` and parity forces `m = 0`.
    push Not at hnear
    have hqP : q = P := by omega
    have hm0 : m = 0 := by
      by_contra hm
      have hm1 : 1 ≤ m := by omega
      rw [hqP] at heq
      -- `(2^m * w - 1)` is even, from cancelling `2^p`.
      obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 ^ m * w - 1 = 2 * k := by
        obtain ⟨j, hj⟩ : ∃ j : ℕ, P = p + 1 + j := ⟨P - (p + 1), by omega⟩
        refine ⟨(3 ^ (h + 2 + d) * w + B) * 2 ^ j, ?_⟩
        apply mul_right_cancel₀ (b := (2 : ℤ) ^ p)
          (pow_ne_zero p (by norm_num))
        have hPpow : (2 : ℤ) ^ P = 2 ^ p * 2 * 2 ^ j := by
          rw [hj, pow_add, pow_add]
          ring
        linear_combination -heq + (3 ^ (h + 2 + d) * w + B) * hPpow
      obtain ⟨j, hj⟩ : ∃ j : ℤ, (2 : ℤ) ^ m * w = 2 * j := by
        refine ⟨2 ^ (m - 1) * w, ?_⟩
        have h2m : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [h2m]
        ring
      omega
    rw [hqP] at htuple'
    obtain ⟨hw0, hwminus⟩ :=
      SiblingFarOppositeUniform.far P h m d p B w hP htuple' (by omega)
    have hnn : (0 : ℤ) ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
      positivity
    constructor <;> linarith

end SiblingExactRange
