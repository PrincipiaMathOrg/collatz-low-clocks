import Mathlib

/-!
# Sibling opposite joins: P-dependent clock bounds

Part `lean-178d9033803a`.  Abstract finite algebra for the sibling-join
scoping (consumer assembly `lean-d8a3cec359cd`, distinct from the
`a ≤ 18/25` form).  With `P ≥ 8`, `a = h + 2 + d`, `d ≤ P`,

* `wminus P = (5 * 2^(P-2) + 55) / 17` (natural division),
* `wplus  P = (19 * 2^(P-3) + 229) / 13`,

we prove, writing `u` for `-w` in the `E = 2^t - 3^a > 0` case and
`v` for `w` in the `D = 3^a - 2^t > 0` case:

1. `opposite_E_a_ge`: if `wminus P < u`, `E * u < 2^d` and the gap
   hypothesis `(Hpos)` holds, then `2*P + 3 ≤ a` and `P + 1 ≤ h`.
2. `opposite_D_a_ge`: if `wplus P < v`, `D * v < 2^d` and `(Hneg)`
   holds, then `2*P + 10 ≤ a` and `P + 8 ≤ h`.
3. Size-only: `opposite_E_d_ge` gives `P - 3 ≤ d` and
   `opposite_D_d_ge` gives `P - 2 ≤ d`, with no gap hypothesis.

`(Hpos)` / `(Hneg)` are explicit hypotheses, not proved here.
No Step / S-membership claim; the clock-to-Step bridge remains open.
-/

namespace SiblingOppositePdep

/-- Lower sibling range endpoint magnitude at clock `P`. -/
def wminus (P : ℕ) : ℕ := (5 * 2 ^ (P - 2) + 55) / 17

/-- Upper sibling range endpoint at clock `P`. -/
def wplus (P : ℕ) : ℕ := (19 * 2 ^ (P - 3) + 229) / 13

theorem wminus_bound (P : ℕ) : 5 * 2 ^ (P - 2) < 17 * (wminus P + 1) := by
  unfold wminus
  have h1 := Nat.div_add_mod (5 * 2 ^ (P - 2) + 55) 17
  have h2 := Nat.mod_lt (5 * 2 ^ (P - 2) + 55) (by norm_num : 0 < 17)
  omega

theorem wplus_bound (P : ℕ) :
    19 * 2 ^ (P - 3) + 229 < 13 * (wplus P + 1) := by
  unfold wplus
  have h1 := Nat.div_add_mod (19 * 2 ^ (P - 3) + 229) 13
  have h2 := Nat.mod_lt (19 * 2 ^ (P - 3) + 229) (by norm_num : 0 < 13)
  omega

theorem wminus_succ_gt (P : ℕ) (hP : 8 ≤ P) : 2 ^ (P - 4) < wminus P + 1 := by
  have hb := wminus_bound P
  have he : 2 ^ (P - 2) = 4 * 2 ^ (P - 4) := by
    rw [show P - 2 = (P - 4) + 2 by omega, pow_add]; norm_num; ring
  rw [he] at hb
  omega

theorem wplus_succ_gt (P : ℕ) : 2 ^ (P - 3) < wplus P + 1 := by
  have hb := wplus_bound P
  omega

/-- Numeric core, `E` side, at the maximal `a = 2P + 2`. -/
theorem e_core_max : ∀ P : ℕ, 8 ≤ P →
    2907 * 4 ^ (2 * P + 2) ≤ 2080 * 3 ^ (2 * P + 2) * 2 ^ P := by
  intro P hP
  induction P, hP using Nat.le_induction with
  | base => norm_num
  | succ P hP ih =>
    have e4 : 4 ^ (2 * (P + 1) + 2) = 16 * 4 ^ (2 * P + 2) := by ring
    have e3 : 3 ^ (2 * (P + 1) + 2) = 9 * 3 ^ (2 * P + 2) := by ring
    have e2 : 2 ^ (P + 1) = 2 * 2 ^ P := by ring
    rw [e4, e3, e2]
    calc 2907 * (16 * 4 ^ (2 * P + 2))
        = 16 * (2907 * 4 ^ (2 * P + 2)) := by ring
      _ ≤ 16 * (2080 * 3 ^ (2 * P + 2) * 2 ^ P) :=
          Nat.mul_le_mul_left 16 ih
      _ ≤ 2080 * (9 * 3 ^ (2 * P + 2)) * (2 * 2 ^ P) := by
          have hpos : 0 ≤ 2080 * 3 ^ (2 * P + 2) * 2 ^ P := Nat.zero_le _
          nlinarith [hpos]

/-- Numeric core, `E` side: `2080 * 3^a * 2^P ≥ 2907 * 4^a` for
`a ≤ 2P + 2`, `P ≥ 8`. -/
theorem e_core (P a : ℕ) (hP : 8 ≤ P) (ha : a ≤ 2 * P + 2) :
    2907 * 4 ^ a ≤ 2080 * 3 ^ a * 2 ^ P := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
  have hmax := e_core_max P hP
  rw [hk] at hmax
  have h3k : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hmul : (2907 * 4 ^ a) * 4 ^ k ≤ (2080 * 3 ^ a * 2 ^ P) * 4 ^ k := by
    calc (2907 * 4 ^ a) * 4 ^ k = 2907 * 4 ^ (a + k) := by
            rw [pow_add]; ring
      _ ≤ 2080 * 3 ^ (a + k) * 2 ^ P := hmax
      _ = (2080 * 3 ^ a * 2 ^ P) * 3 ^ k := by
            rw [pow_add]; ring
      _ ≤ (2080 * 3 ^ a * 2 ^ P) * 4 ^ k :=
            Nat.mul_le_mul_left _ h3k
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by norm_num) k)

/-- Numeric core, `D` side, at the maximal `a = 2P + 9`, cleared form. -/
theorem d_core_max_cleared : ∀ P : ℕ, 8 ≤ P →
    585 * 2 ^ (4 * P + 16) ≤
      272 * 3 ^ (2 * P + 9) * (19 * 2 ^ (P - 3) + 229) := by
  intro P hP
  by_cases h8 : P = 8
  · subst h8; norm_num
  · have hP9 : 9 ≤ P := by omega
    induction P, hP9 using Nat.le_induction with
    | base => norm_num
    | succ P hP ih =>
      have e2 : 2 ^ (4 * (P + 1) + 16) = 16 * 2 ^ (4 * P + 16) := by ring
      have e3 : 3 ^ (2 * (P + 1) + 9) = 9 * 3 ^ (2 * P + 9) := by ring
      have eb : 19 * 2 ^ (P + 1 - 3) + 229
          = 2 * (19 * 2 ^ (P - 3) + 229) - 229 := by
        have h1 : 2 ^ (P + 1 - 3) = 2 * 2 ^ (P - 3) := by
          rw [show P + 1 - 3 = (P - 3) + 1 by omega, pow_succ]; ring
        rw [h1]
        have hpos : 229 ≤ 2 * (19 * 2 ^ (P - 3) + 229) := by
          have : 0 < 2 ^ (P - 3) := pow_pos (by norm_num) _
          omega
        omega
      have hB : 1031 ≤ 19 * 2 ^ (P - 3) + 229 := by
        have h1 : 2 ^ 6 ≤ 2 ^ (P - 3) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h1 ⊢; omega
      rw [e2, e3, eb]
      calc 585 * (16 * 2 ^ (4 * P + 16))
          = 16 * (585 * 2 ^ (4 * P + 16)) := by ring
        _ ≤ 16 * (272 * 3 ^ (2 * P + 9) * (19 * 2 ^ (P - 3) + 229)) :=
            Nat.mul_le_mul_left 16 (ih (by omega) (by omega))
        _ ≤ 272 * (9 * 3 ^ (2 * P + 9)) *
              (2 * (19 * 2 ^ (P - 3) + 229) - 229) := by
            have hle : 16 * (19 * 2 ^ (P - 3) + 229)
                ≤ 9 * (2 * (19 * 2 ^ (P - 3) + 229) - 229) := by omega
            calc 16 * (272 * 3 ^ (2 * P + 9) * (19 * 2 ^ (P - 3) + 229))
                = (272 * 3 ^ (2 * P + 9)) * (16 * (19 * 2 ^ (P - 3) + 229)) := by ring
              _ ≤ (272 * 3 ^ (2 * P + 9)) *
                    (9 * (2 * (19 * 2 ^ (P - 3) + 229) - 229)) :=
                  Nat.mul_le_mul_left _ hle
              _ = 272 * (9 * 3 ^ (2 * P + 9)) *
                    (2 * (19 * 2 ^ (P - 3) + 229) - 229) := by ring

/-- Numeric core, `D` side, at the maximal `a = 2P + 9`. -/
theorem d_core_max (P : ℕ) (hP : 8 ≤ P) :
    45 * 2 ^ (2 * (2 * P + 9) - 2) ≤ 272 * 3 ^ (2 * P + 9) * (wplus P + 1) := by
  have hcleared := d_core_max_cleared P hP
  have hb := wplus_bound P
  have he : 2 * (2 * P + 9) - 2 = 4 * P + 16 := by omega
  rw [he]
  have h13 : 13 * (45 * 2 ^ (4 * P + 16))
      ≤ 13 * (272 * 3 ^ (2 * P + 9) * (wplus P + 1)) := by
    calc 13 * (45 * 2 ^ (4 * P + 16))
        = 585 * 2 ^ (4 * P + 16) := by ring
      _ ≤ 272 * 3 ^ (2 * P + 9) * (19 * 2 ^ (P - 3) + 229) := hcleared
      _ ≤ 272 * 3 ^ (2 * P + 9) * (13 * (wplus P + 1)) :=
          Nat.mul_le_mul_left _ hb.le
      _ = 13 * (272 * 3 ^ (2 * P + 9) * (wplus P + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h13 (by norm_num)

/-- Numeric core, `D` side: `45 * 2^(2a-2) ≤ 272 * 3^a * (wplus P + 1)`
for `2 ≤ a ≤ 2P + 9`, `P ≥ 8`. -/
theorem d_core (P a : ℕ) (hP : 8 ≤ P) (ha2 : 2 ≤ a) (ha : a ≤ 2 * P + 9) :
    45 * 2 ^ (2 * a - 2) ≤ 272 * 3 ^ a * (wplus P + 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
  have hmax := d_core_max P hP
  rw [hk] at hmax
  have h3k : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have he : 2 * (a + k) - 2 = (2 * a - 2) + 2 * k := by omega
  rw [he, pow_add] at hmax
  have hmul : (45 * 2 ^ (2 * a - 2)) * 4 ^ k
      ≤ (272 * 3 ^ a * (wplus P + 1)) * 4 ^ k := by
    calc (45 * 2 ^ (2 * a - 2)) * 4 ^ k
        = 45 * (2 ^ (2 * a - 2) * 2 ^ (2 * k)) := by
            have h4 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            rw [h4]; ring
      _ ≤ 272 * 3 ^ (a + k) * (wplus P + 1) := hmax
      _ = (272 * 3 ^ a * (wplus P + 1)) * 3 ^ k := by
            rw [pow_add]; ring
      _ ≤ (272 * 3 ^ a * (wplus P + 1)) * 4 ^ k :=
            Nat.mul_le_mul_left _ h3k
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by norm_num) k)

/-- Size-only, `E` side: `P - 3 ≤ d`. -/
theorem opposite_E_d_ge (P d t a u : ℕ) (hP : 8 ≤ P) (hE : 3 ^ a < 2 ^ t)
    (hu : wminus P < u) (hprod : (2 ^ t - 3 ^ a) * u < 2 ^ d) :
    P - 3 ≤ d := by
  have h1 : 2 ^ (P - 4) < u := lt_of_lt_of_le (wminus_succ_gt P hP) hu
  have h2 : u ≤ (2 ^ t - 3 ^ a) * u := by
    have hE1 : 1 ≤ 2 ^ t - 3 ^ a := by omega
    calc u = 1 * u := (one_mul u).symm
      _ ≤ (2 ^ t - 3 ^ a) * u := Nat.mul_le_mul_right u hE1
  have h3 : 2 ^ (P - 4) < 2 ^ d := lt_of_lt_of_le h1 (le_of_lt (lt_of_le_of_lt h2 hprod))
  have h4 : P - 4 < d := by
    by_contra hc
    push Not at hc
    exact absurd (Nat.pow_le_pow_right (by norm_num) hc) (not_le_of_gt h3)
  omega

/-- Size-only, `D` side: `P - 2 ≤ d`. -/
theorem opposite_D_d_ge (P d t a v : ℕ) (hP : 8 ≤ P) (hD : 2 ^ t < 3 ^ a)
    (hv : wplus P < v) (hprod : (3 ^ a - 2 ^ t) * v < 2 ^ d) :
    P - 2 ≤ d := by
  have h1 : 2 ^ (P - 3) < v := lt_of_lt_of_le (wplus_succ_gt P) hv
  have h2 : v ≤ (3 ^ a - 2 ^ t) * v := by
    have hD1 : 1 ≤ 3 ^ a - 2 ^ t := by omega
    calc v = 1 * v := (one_mul v).symm
      _ ≤ (3 ^ a - 2 ^ t) * v := Nat.mul_le_mul_right v hD1
  have h3 : 2 ^ (P - 3) < 2 ^ d := lt_of_lt_of_le h1 (le_of_lt (lt_of_le_of_lt h2 hprod))
  have h4 : P - 3 < d := by
    by_contra hc
    push Not at hc
    exact absurd (Nat.pow_le_pow_right (by norm_num) hc) (not_le_of_gt h3)
  omega

/-- `E` side under `(Hpos)`: `2P + 3 ≤ a` and `P + 1 ≤ h`,
where `u` stands for `-w`. -/
theorem opposite_E_a_ge (P h d a t u : ℕ) (hP : 8 ≤ P)
    (ha : a = h + 2 + d) (hd : d ≤ P) (hE : 3 ^ a < 2 ^ t)
    (hu : wminus P < u) (hprod : (2 ^ t - 3 ^ a) * u < 2 ^ d)
    (Hpos : ∀ a t : ℕ, a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a) :
    2 * P + 3 ≤ a ∧ P + 1 ≤ h := by
  have ha2 : 2 ≤ a := by omega
  have hdle : d ≤ a - 2 := by omega
  by_contra hcon
  push Not at hcon
  have ha_le : a ≤ 2 * P + 2 := by
    by_contra hc; push Not at hc
    have hh := hcon (by omega); omega
  -- Exceptional `a ∈ {3, 5}`: size-only contradiction.
  by_cases hexc : a = 3 ∨ a = 5
  · have hd3 : d ≤ 3 := by rcases hexc with rfl | rfl <;> omega
    have hu16 : 16 < u := by
      have h1 := wminus_succ_gt P hP
      have h2 : 2 ^ 4 ≤ 2 ^ (P - 4) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h2; omega
    have hE1 : 1 ≤ 2 ^ t - 3 ^ a := by omega
    have hle : u ≤ (2 ^ t - 3 ^ a) * u := by
      calc u = 1 * u := (one_mul u).symm
        _ ≤ (2 ^ t - 3 ^ a) * u := Nat.mul_le_mul_right u hE1
    have h2d : 2 ^ d ≤ 8 := by
      calc 2 ^ d ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hd3
        _ = 8 := by norm_num
    omega
  · push Not at hexc
    have hgap := Hpos a t hexc.1 hexc.2 hE
    -- `416 * 3^a * (wminus P + 1) < 171 * 2^(2a-2)`
    have hI : 416 * 3 ^ a * (wminus P + 1) < 171 * 2 ^ (2 * a - 2) := by
      calc 416 * 3 ^ a * (wminus P + 1)
          ≤ 416 * 3 ^ a * u := Nat.mul_le_mul_left _ hu
        _ < (171 * (2 ^ t - 3 ^ a) * 2 ^ a) * u :=
            (Nat.mul_lt_mul_right (by omega : 0 < u)).mpr hgap
        _ = 171 * 2 ^ a * ((2 ^ t - 3 ^ a) * u) := by ring
        _ < 171 * 2 ^ a * 2 ^ d :=
            (Nat.mul_lt_mul_left (by positivity)).mpr hprod
        _ ≤ 171 * 2 ^ a * 2 ^ (a - 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hdle)
        _ = 171 * 2 ^ (2 * a - 2) := by
            rw [show 171 * 2 ^ a * 2 ^ (a - 2) = 171 * (2 ^ a * 2 ^ (a - 2)) by ring,
              ← pow_add]
            congr 2; omega
    -- Clear `wminus` and the `-2` exponents.
    have hb := wminus_bound P
    have hJ : 2080 * 3 ^ a * 2 ^ (P - 2) < 2907 * 2 ^ (2 * a - 2) := by
      have h1 : 17 * (416 * 3 ^ a * (wminus P + 1))
          < 17 * (171 * 2 ^ (2 * a - 2)) :=
        (Nat.mul_lt_mul_left (by norm_num : 0 < 17)).mpr hI
      have h2 : 416 * 3 ^ a * (5 * 2 ^ (P - 2))
          < 416 * 3 ^ a * (17 * (wminus P + 1)) :=
        (Nat.mul_lt_mul_left (by positivity : 0 < 416 * 3 ^ a)).mpr hb
      nlinarith [h1, h2]
    have hK : 2080 * 3 ^ a * 2 ^ P < 2907 * 4 ^ a := by
      have eP : 2 ^ P = 4 * 2 ^ (P - 2) := by
        rw [show P = (P - 2) + 2 by omega, pow_add]; norm_num; ring
      have ea : 4 ^ a = 4 * 2 ^ (2 * a - 2) := by
        rw [show (4 : ℕ) ^ a = 2 ^ (2 * a) by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul],
          show 2 * a = (2 * a - 2) + 2 by omega, pow_add]
        norm_num; ring
      rw [eP, ea]
      nlinarith [hJ]
    exact absurd hK (not_lt_of_ge (e_core P a hP ha_le))

/-- `D` side under `(Hneg)`: `2P + 10 ≤ a` and `P + 8 ≤ h`,
where `v` stands for `w`. -/
theorem opposite_D_a_ge (P h d a t v : ℕ) (hP : 8 ≤ P)
    (ha : a = h + 2 + d) (hd : d ≤ P) (hD : 2 ^ t < 3 ^ a)
    (hv : wplus P < v) (hprod : (3 ^ a - 2 ^ t) * v < 2 ^ d)
    (Hneg : ∀ a t : ℕ, a ≠ 2 → a ≠ 3 → a ≠ 4 → 2 ^ t < 3 ^ a →
      272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a) :
    2 * P + 10 ≤ a ∧ P + 8 ≤ h := by
  have ha2 : 2 ≤ a := by omega
  have hdle : d ≤ a - 2 := by omega
  by_contra hcon
  push Not at hcon
  have ha_le : a ≤ 2 * P + 9 := by
    by_contra hc; push Not at hc
    have hh := hcon (by omega); omega
  by_cases hexc : a = 2 ∨ a = 3 ∨ a = 4
  · have hd2 : d ≤ 2 := by
      rcases hexc with rfl | rfl | rfl <;> omega
    have hv32 : 32 < v := by
      have h1 := wplus_succ_gt P
      have h2 : 2 ^ 5 ≤ 2 ^ (P - 3) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h2; omega
    have hD1 : 1 ≤ 3 ^ a - 2 ^ t := by omega
    have hle : v ≤ (3 ^ a - 2 ^ t) * v := by
      calc v = 1 * v := (one_mul v).symm
        _ ≤ (3 ^ a - 2 ^ t) * v := Nat.mul_le_mul_right v hD1
    have h2d : 2 ^ d ≤ 4 := by
      calc 2 ^ d ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hd2
        _ = 4 := by norm_num
    omega
  · push Not at hexc
    have hgap := Hneg a t hexc.1 hexc.2.1 hexc.2.2 hD
    have hI : 272 * 3 ^ a * (wplus P + 1) < 45 * 2 ^ (2 * a - 2) := by
      calc 272 * 3 ^ a * (wplus P + 1)
          ≤ 272 * 3 ^ a * v := Nat.mul_le_mul_left _ hv
        _ < (45 * (3 ^ a - 2 ^ t) * 2 ^ a) * v :=
            (Nat.mul_lt_mul_right (by omega : 0 < v)).mpr hgap
        _ = 45 * 2 ^ a * ((3 ^ a - 2 ^ t) * v) := by ring
        _ < 45 * 2 ^ a * 2 ^ d :=
            (Nat.mul_lt_mul_left (by positivity)).mpr hprod
        _ ≤ 45 * 2 ^ a * 2 ^ (a - 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hdle)
        _ = 45 * 2 ^ (2 * a - 2) := by
            rw [show 45 * 2 ^ a * 2 ^ (a - 2) = 45 * (2 ^ a * 2 ^ (a - 2)) by ring,
              ← pow_add]
            congr 2; omega
    exact absurd hI (not_lt_of_ge (d_core P a hP ha2 ha_le))

end SiblingOppositePdep
