import Collatz.Community.Ledger.SRayOneGate
import Collatz.Community.Ledger.OneFamilyReduction

/-! # S ray: a second priced one-gate class, `t ≡ 5692 (mod 6561)`

Companion of `SRayOneGate` (which handles `t ≡ 796 (mod 2187)`). Fix `t` with `t % 6561 = 5692`,
put `N = 37 + 162 t`, `B = (2^N - 2)/27` and `c = (2^(N+12) - 38594)/177147`. The gate word of
`9 c - 1` is `OHOOOOOHOHHOOH` (14 steps, 9 odd), residue `1065` mod `2^14`, image `1282`.

* (i) `27 B + 2 = 2^N`, `177147 c + 38594 = 2^(N+12)`, `B % 144 = 10`, `c % 144 = 10`, `c < B`.
* (ii) `T^[14] (9 c - 1) = 2^(N-2) - 1 = T^[2] (9 B - 1)`.
* (iii) `1769481 * T^[87] c < B` and `1769481 * T^[97] B < B`, both endpoints positive.
* `one_gate` / `one_gate_below`: the gate comparison at `c` gives the (2;1,4) comparison at `B`.

Method is the one of `SRayOneGate`, whose `U`, `slope`, `U_iterate_affine` and `iff_iterate` are
imported rather than redefined. The 3-adic side uses that `2` has order `1062882 = 162 * 6561`
mod `3^13 = 1594323`, so `2^N ≡ 2^922141 ≡ 280694 (mod 1594323)` on the whole class, and by CRT the
class is exactly `2^(N-2) = 2^106 * (41501 + 1594323 w)`. The exact slopes are
`slope 14 1065 = 3^9`, `slope 87 r_c = 3^42` and
`slope 97 r_B = 3^48`, checked by the kernel.

Why this class and not others: `c = (2^(N-2+L) - D_W)/3^(a+2)` for a gate word `W` with `a` odd
steps forces `2^(N-2+L) ≡ D_W + 3^(a+2) (mod 3^(a+4))` (integrality of `c` together with
`c ≡ 1 mod 9`), which pins `t` to one class mod `3^(a-1)`, and `c < B` forces
`27 * 2^(L-2) < 3^(a+2)`. An exhaustive search over every word inside that budget for `a ≤ 9`
(and every meeting point `3^j 2^(N-2-j) - 1` on the forced orbit of `9B-1`, `j ≤ 7`) leaves
exactly two gates: `SRayOneGate`'s and this one.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace CollatzConjecture.SRayOneGateNine

open CollatzConjecture CollatzConjecture.SRayOneGate

/-! ## The three new residue words, checked by the kernel -/

theorem word_c9 : SRayOneGate.slope 14 1065 = 19683 ∧ U^[14] 1065 = 1282 := by decide +kernel

theorem word_c : SRayOneGate.slope 87 79464657441130137405356378 = 109418989131512359209 ∧
    U^[87] 79464657441130137405356378 = 56189748859950658591 := by decide +kernel

-- The B side needs no new word: B = -2 * 27^(-1) mod 2^m for every m, so its 97-step
-- residue, slope 3^48 and image are the same on every class of the ray. SRayOneGate's
-- word_B and word_B9 are reused verbatim below.

/-! ## The class in closed form -/

theorem core_B144 (w : ℕ) : (498809055384383984749176222590192602 + 19162496074976439789818579859007340544 * w) % 144 = 10 := by
  rw [show 498809055384383984749176222590192602 + 19162496074976439789818579859007340544 * w = 498809055384383984749176222590192602 + 144 * (133072889409558609651517915687550976 * w) by ring,
    Nat.add_mul_mod_self_left]

theorem core_c144 (w : ℕ) : (311404037624514068211038836721449306 + 11963051962064242856134263542523101184 * w) % 144 = 10 := by
  rw [show 311404037624514068211038836721449306 + 11963051962064242856134263542523101184 * w = 311404037624514068211038836721449306 + 144 * (83076749736557242056487941267521536 * w) by ring,
    Nat.add_mul_mod_self_left]

theorem core_cB (w : ℕ) : 311404037624514068211038836721449306 + 11963051962064242856134263542523101184 * w < 498809055384383984749176222590192602 + 19162496074976439789818579859007340544 * w :=
  add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul (by norm_num) le_rfl)

theorem core_i1 (w : ℕ) :
    U^[14] (9 * (311404037624514068211038836721449306 + 11963051962064242856134263542523101184 * w) - 1) = 2 ^ 106 * (41501 + 1594323 * w) - 1 := by
  have e : 9 * (311404037624514068211038836721449306 + 11963051962064242856134263542523101184 * w) - 1 =
      2 ^ 14 * (171059346839637854852255220367007 + 6571500711583141217358909416669184 * w) + 1065 := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [e, U_iterate_affine, word_c9.1, word_c9.2]
  apply Nat.eq_sub_of_add_eq; ring

theorem core_i2 (w : ℕ) :
    U^[2] (9 * (498809055384383984749176222590192602 + 19162496074976439789818579859007340544 * w) - 1) = 2 ^ 106 * (41501 + 1594323 * w) - 1 := by
  have e : 9 * (498809055384383984749176222590192602 + 19162496074976439789818579859007340544 * w) - 1 =
      2 ^ 2 * (1122320374614863965685646500827933354 + 43115616168696989527091804682766516224 * w) + 1 := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [e, U_iterate_affine, word_B9.1, word_B9.2]
  apply Nat.eq_sub_of_add_eq; ring

theorem core_i3 (w : ℕ) :
    0 < U^[87] (311404037624514068211038836721449306 + 11963051962064242856134263542523101184 * w) ∧
      1769481 * U^[87] (311404037624514068211038836721449306 + 11963051962064242856134263542523101184 * w) < 498809055384383984749176222590192602 + 19162496074976439789818579859007340544 * w := by
  have e : 311404037624514068211038836721449306 + 11963051962064242856134263542523101184 * w =
      2 ^ 87 * (2012401426 + 77309411328 * w) + 79464657441130137405356378 := by ring
  rw [e, U_iterate_affine, word_c.1, word_c.2]
  refine ⟨by positivity, ?_⟩
  rw [show 1769481 * (109418989131512359209 * (2012401426 + 77309411328 * w) + 56189748859950658591) =
      389630744605610523649962998597615625 + 14968247936961778918512323987622592512 * w by ring]
  exact add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul (by norm_num) le_rfl)

theorem core_i4 (w : ℕ) :
    0 < U^[97] (498809055384383984749176222590192602 + 19162496074976439789818579859007340544 * w) ∧
      1769481 * U^[97] (498809055384383984749176222590192602 + 19162496074976439789818579859007340544 * w) < 498809055384383984749176222590192602 + 19162496074976439789818579859007340544 * w := by
  have e : 498809055384383984749176222590192602 + 19162496074976439789818579859007340544 * w =
      2 ^ 97 * (3147927 + 120932352 * w) + 111506302797853512168691485658 := by ring
  rw [e, U_iterate_affine, word_B.1, word_B.2]
  refine ⟨by positivity, ?_⟩
  rw [show 1769481 * (79766443076872509863361 * (3147927 + 120932352 * w) + 56131941424465840274218) =
      444314902519119348690876930579757065 + 17069021670055900276207440316857157632 * w by ring]
  rw [← e]
  exact add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul (by norm_num) le_rfl)

/-! ## The class `t ≡ 5692 (mod 6561)` -/

theorem two_pow_mod (t : ℕ) (ht : t % 6561 = 5692) :
    2 ^ (37 + 162 * t) % 1594323 = 280694 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 5692 + 6561 * s := ⟨t / 6561, by omega⟩
  have e : 37 + 162 * (5692 + 6561 * s) = 922141 + 1062882 * s := by ring
  have h1 : 2 ^ 1062882 % 1594323 = 1 := by decide +kernel
  have h2 : 2 ^ 922141 % 1594323 = 280694 := by decide +kernel
  rw [e, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 1062882) s 1594323, h1, h2,
    one_pow]
  norm_num

theorem class_data (t : ℕ) (ht : t % 6561 = 5692) :
    ∃ Y, 0 < Y ∧ 2 ^ (37 + 162 * t - 2) = 2 ^ 106 * Y ∧
      2 ^ (37 + 162 * t) = 4 * 2 ^ (37 + 162 * t - 2) ∧
      2 ^ (37 + 162 * t + 12) = 4096 * 2 ^ (37 + 162 * t) := by
  refine ⟨2 ^ (37 + 162 * t - 108), by positivity, ?_, ?_, ?_⟩
  · rw [← pow_add]; congr 1; omega
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  · rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]; congr 1; omega

theorem class_w (t : ℕ) (ht : t % 6561 = 5692) :
    ∃ w, 2 ^ (37 + 162 * t - 2) = 2 ^ 106 * (41501 + 1594323 * w) := by
  obtain ⟨Y, -, hY, hX, -⟩ := class_data t ht
  have hm := two_pow_mod t ht
  rw [hX, hY] at hm
  clear hX
  have hA : (809596 * Y) % 1594323 = 280694 := by
    rw [← mul_assoc, Nat.mul_mod, show 4 * 2 ^ 106 % 1594323 = 809596 by norm_num] at hm
    rw [Nat.mul_mod, show 809596 % 1594323 = 809596 by norm_num]
    exact hm
  have hY3 : Y % 1594323 = 41501 := by
    calc Y % 1594323 = (63019 * (809596 * Y)) % 1594323 := by
          rw [show 63019 * (809596 * Y) = Y + 1594323 * (32001 * Y) by ring,
            Nat.add_mul_mod_self_left]
      _ = (63019 % 1594323 * ((809596 * Y) % 1594323)) % 1594323 := Nat.mul_mod _ _ _
      _ = 41501 := by rw [hA]
  refine ⟨Y / 1594323, ?_⟩
  rw [hY]
  congr 1
  clear hm hA hY
  have := Nat.mod_add_div Y 1594323
  omega

theorem B_closed (w : ℕ) :
    (4 * (2 ^ 106 * (41501 + 1594323 * w)) - 2) / 27 = 498809055384383984749176222590192602 + 19162496074976439789818579859007340544 * w := by
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  apply Nat.sub_eq_of_eq_add
  ring

theorem c_closed (w : ℕ) :
    (4096 * (4 * (2 ^ 106 * (41501 + 1594323 * w))) - 38594) / 177147 = 311404037624514068211038836721449306 + 11963051962064242856134263542523101184 * w := by
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  apply Nat.sub_eq_of_eq_add
  ring

/-- (i), (ii) and (iii) at every `t ≡ 5692 (mod 6561)`, for `T = shortcutStep`. -/
theorem sray_facts (t : ℕ) (ht : t % 6561 = 5692) :
    27 * ((2 ^ (37 + 162 * t) - 2) / 27) + 2 = 2 ^ (37 + 162 * t) ∧
    177147 * ((2 ^ (37 + 162 * t + 12) - 38594) / 177147) + 38594 = 2 ^ (37 + 162 * t + 12) ∧
    ((2 ^ (37 + 162 * t) - 2) / 27) % 144 = 10 ∧
    ((2 ^ (37 + 162 * t + 12) - 38594) / 177147) % 144 = 10 ∧
    ((2 ^ (37 + 162 * t + 12) - 38594) / 177147) < ((2 ^ (37 + 162 * t) - 2) / 27) ∧
    shortcutStep^[14] (9 * ((2 ^ (37 + 162 * t + 12) - 38594) / 177147) - 1) = 2 ^ (37 + 162 * t - 2) - 1 ∧
    shortcutStep^[2] (9 * ((2 ^ (37 + 162 * t) - 2) / 27) - 1) = 2 ^ (37 + 162 * t - 2) - 1 ∧
    0 < shortcutStep^[87] ((2 ^ (37 + 162 * t + 12) - 38594) / 177147) ∧
    1769481 * shortcutStep^[87] ((2 ^ (37 + 162 * t + 12) - 38594) / 177147) < ((2 ^ (37 + 162 * t) - 2) / 27) ∧
    0 < shortcutStep^[97] ((2 ^ (37 + 162 * t) - 2) / 27) ∧
    1769481 * shortcutStep^[97] ((2 ^ (37 + 162 * t) - 2) / 27) < ((2 ^ (37 + 162 * t) - 2) / 27) := by
  obtain ⟨Y, -, -, hX, hX12⟩ := class_data t ht
  obtain ⟨w, hw⟩ := class_w t ht
  rw [hX12, hX, hw, B_closed, c_closed, shortcutStep_eq_U_fun]
  exact ⟨by ring, by ring, core_B144 w, core_c144 w, core_cB w, core_i1 w,
    core_i2 w, (core_i3 w).1, (core_i3 w).2, (core_i4 w).1, (core_i4 w).2⟩

/-- The one-gate reduction on the class `t ≡ 5692 (mod 6561)`. -/
theorem one_gate (t : ℕ) (ht : t % 6561 = 5692) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hlab : ∀ x, 0 < x → 1769481 * x < ((2 ^ (37 + 162 * t) - 2) / 27) → (P x ↔ P 1)) :
    (P ((2 ^ (37 + 162 * t + 12) - 38594) / 177147) ↔ P (9 * ((2 ^ (37 + 162 * t + 12) - 38594) / 177147) - 1)) →
      (P ((2 ^ (37 + 162 * t) - 2) / 27) ↔ P (9 * ((2 ^ (37 + 162 * t) - 2) / 27) - 1)) := by
  intro hq
  obtain ⟨-, -, -, -, -, h13, h2, p86, l86, p97, l97⟩ := sray_facts t ht
  set B := ((2 ^ (37 + 162 * t) - 2) / 27)
  set c := ((2 ^ (37 + 162 * t + 12) - 38594) / 177147)
  have hB1 : P B ↔ P 1 := (iff_iterate hp 97 B).trans (hlab _ p97 l97)
  have hc1 : P c ↔ P 1 := (iff_iterate hp 87 c).trans (hlab _ p86 l86)
  have hmid : P (9 * c - 1) ↔ P (9 * B - 1) := by
    rw [iff_iterate hp 14 (9 * c - 1), iff_iterate hp 2 (9 * B - 1), h13, h2]
  exact hB1.trans (hc1.symm.trans (hq.trans hmid))

/-- On `t ≡ 5692 (mod 6561)`, the (2;1,4) comparisons at all parents below `B` give the
comparison at `B = (2^(37+162t) - 2)/27`. The labels come from
`OneFamilyReduction.invariant_below_of_profile214` at `N = B / 1769481`, which needs
comparisons only at parents below `196609 N ≤ B` since `196609 < 1769481`. -/
theorem one_gate_below (t : ℕ) (ht : t % 6561 = 5692) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hq : ∀ k, 10 + 144 * k < ((2 ^ (37 + 162 * t) - 2) / 27) →
      (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1))) :
    P ((2 ^ (37 + 162 * t) - 2) / 27) ↔ P (9 * ((2 ^ (37 + 162 * t) - 2) / 27) - 1) := by
  obtain ⟨-, -, -, hc144, hcB, -⟩ := sray_facts t ht
  set B := ((2 ^ (37 + 162 * t) - 2) / 27) with hBdef
  set c := ((2 ^ (37 + 162 * t + 12) - 38594) / 177147) with hcdef
  apply one_gate t ht hp
  · intro x hx hxB
    apply OneFamilyReduction.invariant_below_of_profile214 hp (B / 1769481) _ x hx (by omega)
    intro k hk
    exact hq k (by omega)
  · show P c ↔ P (9 * c - 1)
    obtain ⟨k, hk⟩ : ∃ k, c = 10 + 144 * k := ⟨c / 144, by omega⟩
    rw [hk]
    exact hq k (by omega)

/-- With `P = ReachesOne`. -/
theorem reachesOne_gate_below (t : ℕ) (ht : t % 6561 = 5692)
    (hq : ∀ k, 10 + 144 * k < ((2 ^ (37 + 162 * t) - 2) / 27) →
      (ReachesOne (10 + 144 * k) ↔ ReachesOne (9 * (10 + 144 * k) - 1))) :
    ReachesOne ((2 ^ (37 + 162 * t) - 2) / 27) ↔ ReachesOne (9 * ((2 ^ (37 + 162 * t) - 2) / 27) - 1) := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact one_gate_below t ht hp hq

#print axioms sray_facts
#print axioms one_gate
#print axioms one_gate_below
#print axioms reachesOne_gate_below

end CollatzConjecture.SRayOneGateNine
