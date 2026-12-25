import Mathlib

/-!
# Sibling opposite joins: slope `53/22` clock bounds

Part `lean-c50b9ee2f5af`.  Abstract finite algebra for the sibling-join
scoping (consumer assembly `lean-d8a3cec359cd`), sharpening the landed
`SiblingOppositePdep` bounds `a ≥ 2P+3 / 2P+10` to slope `53/22`.
With `P ≥ 8`, `a = h + 2 + d`, `d ≤ P`,

* `wminus P = (5 * 2^(P-2) + 55) / 17` (natural division),
* `wplus  P = (19 * 2^(P-3) + 229) / 13`,

we prove, writing `u` for `-w` in the `E = 2^t - 3^a > 0` case and
`v` for `w` in the `D = 3^a - 2^t > 0` case:

1. `opposite_E_a_ge`: if `wminus P < u`, `E * u < 2^d` and the gap
   hypothesis `(Hpos)` holds, then `⌊53P/22⌋ - 1 ≤ a` and
   `⌊31P/22⌋ - 3 ≤ h`.
2. `opposite_D_a_ge`: if `wplus P < v`, `D * v < 2^d` and `(Hneg)`
   holds, then `⌊53P/22⌋ + 6 ≤ a` and `⌊31P/22⌋ + 4 ≤ h`.

`(Hpos)` / `(Hneg)` are explicit hypotheses, not proved here.
No Step / S-membership claim; the clock-to-Step bridge remains open.
Numeric cores are integer-cleared, using `2^84 < 3^53`,
`26163 = 2907*9 < 33280 = 2080*16` and
`585*2048 = 1198080 < 1255824 = 5168*243`.
-/

namespace SiblingOppositeSlope53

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

/-- `2^(84P) ≤ 3^(53P)`, from `2^84 < 3^53`. -/
theorem pow84_le_pow53 (P : ℕ) : 2 ^ (84 * P) ≤ 3 ^ (53 * P) := by
  have h : (2 ^ 84 : ℕ) ^ P ≤ (3 ^ 53 : ℕ) ^ P :=
    Nat.pow_le_pow_left (by norm_num) P
  rwa [← pow_mul, ← pow_mul] at h

/-- Numeric core, `E` side: `2907 * 4^a ≤ 2080 * 3^a * 2^P`
whenever `22a + 44 ≤ 53P`. -/
theorem e_core (P a : ℕ) (h : 22 * a + 44 ≤ 53 * P) :
    2907 * 4 ^ a ≤ 2080 * 3 ^ a * 2 ^ P := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
  -- hr : 53 * P = 22 * a + 44 + r
  have hconst : 2907 ^ 22 * 3 ^ (44 + r) ≤ 2080 ^ 22 * 2 ^ (88 + 2 * r) := by
    have hc : 2907 ^ 22 * 3 ^ 44 ≤ 2080 ^ 22 * 2 ^ 88 := by
      have hle : (26163 : ℕ) ^ 22 ≤ 33280 ^ 22 :=
        Nat.pow_le_pow_left (by norm_num) 22
      have e1 : (26163 : ℕ) ^ 22 = 2907 ^ 22 * 3 ^ 44 := by
        rw [show (26163 : ℕ) = 2907 * 9 by norm_num, mul_pow,
          show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
      have e2 : (33280 : ℕ) ^ 22 = 2080 ^ 22 * 2 ^ 88 := by
        rw [show (33280 : ℕ) = 2080 * 16 by norm_num, mul_pow,
          show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
      rwa [e1, e2] at hle
    calc 2907 ^ 22 * 3 ^ (44 + r)
        = (2907 ^ 22 * 3 ^ 44) * 3 ^ r := by rw [pow_add]; ring
      _ ≤ (2080 ^ 22 * 2 ^ 88) * 4 ^ r :=
          Nat.mul_le_mul hc (Nat.pow_le_pow_left (by norm_num) r)
      _ = 2080 ^ 22 * 2 ^ (88 + 2 * r) := by
          rw [pow_add, show (4 : ℕ) ^ r = 2 ^ (2 * r) by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]]; ring
  have key : (2907 * 4 ^ a) ^ 22 * 3 ^ (44 + r)
      ≤ (2080 * 3 ^ a * 2 ^ P) ^ 22 * 3 ^ (44 + r) := by
    calc (2907 * 4 ^ a) ^ 22 * 3 ^ (44 + r)
        = (2907 ^ 22 * 3 ^ (44 + r)) * 2 ^ (44 * a) := by
          have e4 : (4 ^ a : ℕ) ^ 22 = 2 ^ (44 * a) := by
            rw [show (4 : ℕ) ^ a = 2 ^ (2 * a) by
                  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul],
              ← pow_mul]
            congr 1; ring
          rw [mul_pow, e4]; ring
      _ ≤ (2080 ^ 22 * 2 ^ (88 + 2 * r)) * 2 ^ (44 * a) :=
          Nat.mul_le_mul_right _ hconst
      _ = 2080 ^ 22 * 2 ^ (106 * P) := by
          have hexp : 88 + 2 * r + 44 * a = 106 * P := by omega
          rw [mul_assoc, ← pow_add, hexp]
      _ = 2080 ^ 22 * (2 ^ (84 * P) * 2 ^ (22 * P)) := by
          rw [← pow_add]
          congr 2
          ring
      _ ≤ 2080 ^ 22 * (3 ^ (53 * P) * 2 ^ (22 * P)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pow84_le_pow53 P))
      _ = (2080 * 3 ^ a * 2 ^ P) ^ 22 * 3 ^ (44 + r) := by
          have e3 : (3 ^ a : ℕ) ^ 22 * 3 ^ (44 + r) = 3 ^ (53 * P) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
          have e2 : (2 ^ P : ℕ) ^ 22 = 2 ^ (22 * P) := by
            rw [← pow_mul]; congr 1; ring
          rw [mul_pow, mul_pow, e2]
          calc 2080 ^ 22 * (3 ^ (53 * P) * 2 ^ (22 * P))
              = 2080 ^ 22 * ((3 ^ a) ^ 22 * 3 ^ (44 + r)) * 2 ^ (22 * P) := by
                rw [e3]; ring
            _ = 2080 ^ 22 * (3 ^ a) ^ 22 * 2 ^ (22 * P) * 3 ^ (44 + r) := by ring
  have h22 : (2907 * 4 ^ a) ^ 22 ≤ (2080 * 3 ^ a * 2 ^ P) ^ 22 :=
    Nat.le_of_mul_le_mul_right key (pow_pos (by norm_num) _)
  by_contra hc
  push Not at hc
  exact absurd (Nat.pow_lt_pow_left hc (by norm_num : 22 ≠ 0)) (not_lt_of_ge h22)

/-- Numeric core, `D` side, cleared form at the maximal `a`:
`585 * 4^a ≤ 5168 * 3^a * 2^(P-1)` when `22a + r = 53P + 110`, `r < 22`. -/
theorem d_core_max (P a r : ℕ) (hP : 8 ≤ P) (hr : r < 22)
    (h : 22 * a + r = 53 * P + 110) :
    585 * 4 ^ a ≤ 5168 * 3 ^ a * 2 ^ (P - 1) := by
  have hconst : 585 ^ 22 * 3 ^ r * 2 ^ (242 - 2 * r) ≤ 5168 ^ 22 * 3 ^ 110 := by
    have hc : 585 ^ 22 * 2 ^ 242 ≤ 5168 ^ 22 * 3 ^ 110 := by
      have hle : (1198080 : ℕ) ^ 22 ≤ 1255824 ^ 22 :=
        Nat.pow_le_pow_left (by norm_num) 22
      have e1 : (1198080 : ℕ) ^ 22 = 585 ^ 22 * 2 ^ 242 := by
        rw [show (1198080 : ℕ) = 585 * 2048 by norm_num, mul_pow,
          show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul]
      have e2 : (1255824 : ℕ) ^ 22 = 5168 ^ 22 * 3 ^ 110 := by
        rw [show (1255824 : ℕ) = 5168 * 243 by norm_num, mul_pow,
          show (243 : ℕ) = 3 ^ 5 by norm_num, ← pow_mul]
      rwa [e1, e2] at hle
    calc 585 ^ 22 * 3 ^ r * 2 ^ (242 - 2 * r)
        ≤ 585 ^ 22 * 4 ^ r * 2 ^ (242 - 2 * r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (by norm_num) r))
      _ = 585 ^ 22 * 2 ^ 242 := by
          have hexp : 2 * r + (242 - 2 * r) = 242 := by omega
          rw [show (4 : ℕ) ^ r = 2 ^ (2 * r) by
                rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul],
            mul_assoc, ← pow_add, hexp]
      _ ≤ 5168 ^ 22 * 3 ^ 110 := hc
  have key : (585 * 4 ^ a) ^ 22 * (3 ^ r * 2 ^ 22)
      ≤ (5168 * 3 ^ a * 2 ^ (P - 1)) ^ 22 * (3 ^ r * 2 ^ 22) := by
    calc (585 * 4 ^ a) ^ 22 * (3 ^ r * 2 ^ 22)
        = (585 ^ 22 * 3 ^ r * 2 ^ (242 - 2 * r)) * 2 ^ (106 * P) := by
          have e4 : (4 ^ a : ℕ) ^ 22 = 2 ^ (44 * a) := by
            rw [show (4 : ℕ) ^ a = 2 ^ (2 * a) by
                  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul],
              ← pow_mul]
            congr 1; ring
          have hexp : 44 * a + 22 = (242 - 2 * r) + 106 * P := by omega
          rw [mul_pow, e4,
            show 585 ^ 22 * 2 ^ (44 * a) * (3 ^ r * 2 ^ 22)
                = 585 ^ 22 * 3 ^ r * (2 ^ (44 * a) * 2 ^ 22) by ring,
            ← pow_add, hexp, pow_add]
          ring
      _ ≤ (5168 ^ 22 * 3 ^ 110) * 2 ^ (106 * P) :=
          Nat.mul_le_mul_right _ hconst
      _ = 5168 ^ 22 * 3 ^ 110 * (2 ^ (84 * P) * 2 ^ (22 * P)) := by
          rw [← pow_add]
          congr 2
          ring
      _ ≤ 5168 ^ 22 * 3 ^ 110 * (3 ^ (53 * P) * 2 ^ (22 * P)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pow84_le_pow53 P))
      _ = (5168 * 3 ^ a * 2 ^ (P - 1)) ^ 22 * (3 ^ r * 2 ^ 22) := by
          have e3 : (3 ^ a : ℕ) ^ 22 * 3 ^ r = 3 ^ (53 * P) * 3 ^ 110 := by
            rw [← pow_mul, ← pow_add, ← pow_add]
            congr 1
            omega
          have e2 : (2 ^ (P - 1) : ℕ) ^ 22 * 2 ^ 22 = 2 ^ (22 * P) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            have : 22 * (P - 1) = 22 * P - 22 := by omega
            omega
          rw [mul_pow, mul_pow]
          calc 5168 ^ 22 * 3 ^ 110 * (3 ^ (53 * P) * 2 ^ (22 * P))
              = 5168 ^ 22 * ((3 ^ a) ^ 22 * 3 ^ r) *
                  ((2 ^ (P - 1)) ^ 22 * 2 ^ 22) := by
                rw [e3, e2]; ring
            _ = 5168 ^ 22 * (3 ^ a) ^ 22 * (2 ^ (P - 1)) ^ 22 *
                  (3 ^ r * 2 ^ 22) := by ring
  have h22 : (585 * 4 ^ a) ^ 22 ≤ (5168 * 3 ^ a * 2 ^ (P - 1)) ^ 22 :=
    Nat.le_of_mul_le_mul_right key (by positivity)
  by_contra hc
  push Not at hc
  exact absurd (Nat.pow_lt_pow_left hc (by norm_num : 22 ≠ 0)) (not_lt_of_ge h22)

/-- Numeric core, `D` side, cleared form:
`585 * 4^a ≤ 5168 * 3^a * 2^(P-1)` whenever `22a ≤ 53P + 110`. -/
theorem d_core_cleared (P a : ℕ) (hP : 8 ≤ P) (h : 22 * a ≤ 53 * P + 110) :
    585 * 4 ^ a ≤ 5168 * 3 ^ a * 2 ^ (P - 1) := by
  set a' := (53 * P + 110) / 22 with ha'
  have ha_le : a ≤ a' := by
    rw [ha', Nat.le_div_iff_mul_le (by norm_num : 0 < 22)]
    omega
  have hmax : 585 * 4 ^ a' ≤ 5168 * 3 ^ a' * 2 ^ (P - 1) := by
    apply d_core_max P a' ((53 * P + 110) % 22) hP
      (Nat.mod_lt _ (by norm_num))
    have hdm := Nat.div_add_mod (53 * P + 110) 22
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha_le
  rw [hk] at hmax
  have h3k : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hmul : (585 * 4 ^ a) * 4 ^ k ≤ (5168 * 3 ^ a * 2 ^ (P - 1)) * 4 ^ k := by
    calc (585 * 4 ^ a) * 4 ^ k = 585 * 4 ^ (a + k) := by
            rw [pow_add]; ring
      _ ≤ 5168 * 3 ^ (a + k) * 2 ^ (P - 1) := hmax
      _ = (5168 * 3 ^ a * 2 ^ (P - 1)) * 3 ^ k := by
            rw [pow_add]; ring
      _ ≤ (5168 * 3 ^ a * 2 ^ (P - 1)) * 4 ^ k :=
            Nat.mul_le_mul_left _ h3k
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by norm_num) k)

/-- Numeric core, `D` side: `45 * 2^(2a-2) ≤ 272 * 3^a * (wplus P + 1)`
for `2 ≤ a`, `22a ≤ 53P + 110`, `P ≥ 8`. -/
theorem d_core (P a : ℕ) (hP : 8 ≤ P) (ha2 : 2 ≤ a)
    (h : 22 * a ≤ 53 * P + 110) :
    45 * 2 ^ (2 * a - 2) ≤ 272 * 3 ^ a * (wplus P + 1) := by
  have hcleared := d_core_cleared P a hP h
  have hb := wplus_bound P
  have h52 : 52 * (45 * 2 ^ (2 * a - 2))
      ≤ 52 * (272 * 3 ^ a * (wplus P + 1)) := by
    calc 52 * (45 * 2 ^ (2 * a - 2)) = 585 * 4 ^ a := by
            have e4 : (4 : ℕ) ^ a = 4 * 2 ^ (2 * a - 2) := by
              rw [show (4 : ℕ) ^ a = 2 ^ (2 * a) by
                    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul],
                show 2 * a = (2 * a - 2) + 2 by omega, pow_add]
              norm_num; ring
            rw [e4]; ring
      _ ≤ 5168 * 3 ^ a * 2 ^ (P - 1) := hcleared
      _ = 272 * 3 ^ a * (19 * 2 ^ (P - 1)) := by ring
      _ ≤ 272 * 3 ^ a * (52 * (wplus P + 1)) := by
            apply Nat.mul_le_mul_left
            have he : 2 ^ (P - 1) = 4 * 2 ^ (P - 3) := by
              rw [show P - 1 = (P - 3) + 2 by omega, pow_add]
              norm_num; ring
            rw [he]
            omega
      _ = 52 * (272 * 3 ^ a * (wplus P + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h52 (by norm_num)

/-- `E` side under `(Hpos)`: `⌊53P/22⌋ - 1 ≤ a` and
`⌊31P/22⌋ - 3 ≤ h`, where `u` stands for `-w`. -/
theorem opposite_E_a_ge (P h d a t u : ℕ) (hP : 8 ≤ P)
    (ha : a = h + 2 + d) (hd : d ≤ P) (hE : 3 ^ a < 2 ^ t)
    (hu : wminus P < u) (hprod : (2 ^ t - 3 ^ a) * u < 2 ^ d)
    (Hpos : ∀ a t : ℕ, a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a) :
    (53 * P) / 22 - 1 ≤ a ∧ (31 * P) / 22 - 3 ≤ h := by
  have ha_bound : (53 * P) / 22 - 1 ≤ a := by
    by_contra hcon
    push Not at hcon
    have h22 : 22 * a + 44 ≤ 53 * P := by omega
    have hdle : d ≤ a - 2 := by omega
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
              rw [show 171 * 2 ^ a * 2 ^ (a - 2)
                    = 171 * (2 ^ a * 2 ^ (a - 2)) by ring, ← pow_add]
              congr 2; omega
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
      exact absurd hK (not_lt_of_ge (e_core P a h22))
  constructor
  · exact ha_bound
  · omega

/-- `D` side under `(Hneg)`: `⌊53P/22⌋ + 6 ≤ a` and
`⌊31P/22⌋ + 4 ≤ h`, where `v` stands for `w`. -/
theorem opposite_D_a_ge (P h d a t v : ℕ) (hP : 8 ≤ P)
    (ha : a = h + 2 + d) (hd : d ≤ P) (hD : 2 ^ t < 3 ^ a)
    (hv : wplus P < v) (hprod : (3 ^ a - 2 ^ t) * v < 2 ^ d)
    (Hneg : ∀ a t : ℕ, a ≠ 2 → a ≠ 3 → a ≠ 4 → 2 ^ t < 3 ^ a →
      272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a) :
    (53 * P) / 22 + 6 ≤ a ∧ (31 * P) / 22 + 4 ≤ h := by
  have ha_bound : (53 * P) / 22 + 6 ≤ a := by
    by_contra hcon
    push Not at hcon
    have h22 : 22 * a ≤ 53 * P + 110 := by omega
    have ha2 : 2 ≤ a := by omega
    have hdle : d ≤ a - 2 := by omega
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
              rw [show 45 * 2 ^ a * 2 ^ (a - 2)
                    = 45 * (2 ^ a * 2 ^ (a - 2)) by ring, ← pow_add]
              congr 2; omega
      exact absurd hI (not_lt_of_ge (d_core P a hP ha2 h22))
  constructor
  · exact ha_bound
  · omega

end SiblingOppositeSlope53
