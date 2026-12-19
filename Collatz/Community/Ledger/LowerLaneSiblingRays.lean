import Collatz.Community.Ledger.MersenneFiveWords

/-!
# Lower-lane sibling contacts on whole rays (affine replay)

@kelvinleung's four contact pairs (lean-0233c3fe3a69), checked on the whole rays rather than at
single exponents. Ray `i` has `X = X0 + M t`, gate `W = 243 X − 1430` and companion
`C = c0 + dc·t`, and for every `t` the two shortcut contacts hold exactly:
* rays 1, 3, 4: `T^a C = T^b W` and `T^a' (9C−1) = T^b' (9W−1)`;
* ray 2 (swapped): `T^38 C = T^23 (9W−1)` and `T^24 (9C−1) = T^9 W`.
`ray i` shows that every power `2^q` with `q` in the stated progression lies on the ray, and
`sibling i` assembles this for `w(q) = 243·2^q − 1430`. `row i` gives `C`'s row mod 1152
(667, 667, 955, 379) and `MersenneFiveWords.normal C`.

`replay` is the general affine word lemma: matching endpoints and slopes at one point give
the equality along the whole ray (`shortcutIterate_add_pow`).
-/

namespace CollatzConjecture.LowerLaneSiblingRays
open Function

set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

theorem replay (x0 dx y0 dy j l : ℕ)
    (h : decide (dx % 2 ^ j = 0 ∧ dy % 2 ^ l = 0 ∧ shortcutStep^[j] x0 = shortcutStep^[l] y0 ∧
      shortcutSlope j x0 * (dx / 2 ^ j) = shortcutSlope l y0 * (dy / 2 ^ l)) = true)
    (t : ℕ) : shortcutStep^[j] (x0 + dx * t) = shortcutStep^[l] (y0 + dy * t) := by
  obtain ⟨hx, hy, e, s⟩ := of_decide_eq_true h
  have tr (v0 dv i : ℕ) (hh : dv % 2 ^ i = 0) :
      shortcutStep^[i] (v0 + dv * t) = shortcutStep^[i] v0 + shortcutSlope i v0 * (dv / 2 ^ i) * t := by
    have ee := Nat.mod_add_div dv (2 ^ i)
    rw [hh, zero_add] at ee
    conv_lhs => rw [← ee, Nat.mul_assoc, shortcutIterate_add_pow]
    rw [Nat.mul_assoc]
  rw [tr x0 dx j hx, tr y0 dy l hy, e, s]

/-! ### Ray 1: `q ≡ 7767 (mod 13122)`, `C` on row 667 mod 1152 -/

def C1 (t : ℕ) : ℕ := 8436784487122459 + 40532396646334464 * t
def W1 (t : ℕ) : ℕ := 243 * (1126174784749568 + 5410421842378752 * t) - 1430

theorem lower1 (t : ℕ) : shortcutStep^[23] (C1 t) = shortcutStep^[9] (W1 t) := by
  have eW : W1 t = (243*1126174784749568-1430) + (243*5410421842378752) * t := by unfold W1; omega
  have e9W : 9 * W1 t - 1 = (9*(243*1126174784749568-1430)-1) + (9*(243*5410421842378752)) * t := by unfold W1; omega
  unfold C1; rw [eW]
  exact replay _ _ _ _ 23 9 (by decide +kernel) t

theorem upper1 (t : ℕ) : shortcutStep^[37] (9 * C1 t - 1) = shortcutStep^[23] (9 * W1 t - 1) := by
  have eW : W1 t = (243*1126174784749568-1430) + (243*5410421842378752) * t := by unfold W1; omega
  have e9W : 9 * W1 t - 1 = (9*(243*1126174784749568-1430)-1) + (9*(243*5410421842378752)) * t := by unfold W1; omega
  have e9C : 9 * C1 t - 1 = (9*8436784487122459-1) + (9*40532396646334464) * t := by unfold C1; omega
  rw [e9C, e9W]
  exact replay _ _ _ _ 37 23 (by decide +kernel) t

theorem row1 (t : ℕ) : C1 t % 1152 = 667 ∧ MersenneFiveWords.normal (C1 t) := by
  unfold C1 MersenneFiveWords.normal
  refine ⟨by omega, Or.inr ⟨by omega, ?_, by omega⟩⟩
  rintro ⟨m, hm⟩; omega

theorem ray1 (n : ℕ) : ∃ t, 2 ^ (7767 + 13122 * n) = 1126174784749568 + 5410421842378752 * t := by
  induction n with
  | zero =>
    refine ⟨2 ^ 7767 / 5410421842378752, ?_⟩
    have hm : 2 ^ 7767 % 5410421842378752 = 1126174784749568 := by decide +kernel
    have e := Nat.mod_add_div (2 ^ 7767) 5410421842378752
    rw [hm] at e
    rw [Nat.mul_zero, Nat.add_zero]; exact e.symm
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    have hm : (2 ^ 13122 * 1126174784749568) % 5410421842378752 = 1126174784749568 := by decide +kernel
    have hu := Nat.mod_add_div (2 ^ 13122 * 1126174784749568) 5410421842378752
    rw [hm] at hu
    generalize 2 ^ 13122 * 1126174784749568 / 5410421842378752 = v at hu
    refine ⟨v + 2 ^ 13122 * t, ?_⟩
    rw [show 7767 + 13122 * (n + 1) = 13122 + (7767 + 13122 * n) by ring, pow_add, ht, Nat.mul_add (2 ^ 13122), ← hu]
    generalize (2:ℕ) ^ 13122 = P
    ring

/-- Every `w(q) = 243·2^q − 1430` with `q ≡ 7767 (mod 13122)` is on ray 1, with both contacts. -/
theorem sibling1 (n : ℕ) : ∃ t, 243 * 2 ^ (7767 + 13122 * n) - 1430 = W1 t ∧
    (shortcutStep^[23] (C1 t) = shortcutStep^[9] (W1 t)) ∧ (shortcutStep^[37] (9 * C1 t - 1) = shortcutStep^[23] (9 * W1 t - 1)) := by
  obtain ⟨t, ht⟩ := ray1 n
  exact ⟨t, by unfold W1; rw [ht], lower1 t, upper1 t⟩

/-! ### Ray 2: `q ≡ 5175 (mod 13122)`, `C` on row 667 mod 1152 -/

def C2 (t : ℕ) : ℕ := 53903165910402331 + 81064793292668928 * t
def W2 (t : ℕ) : ℕ := 243 * (3597602046083072 + 5410421842378752 * t) - 1430

theorem lower2 (t : ℕ) : shortcutStep^[38] (C2 t) = shortcutStep^[23] (9 * W2 t - 1) := by
  have eW : W2 t = (243*3597602046083072-1430) + (243*5410421842378752) * t := by unfold W2; omega
  have e9W : 9 * W2 t - 1 = (9*(243*3597602046083072-1430)-1) + (9*(243*5410421842378752)) * t := by unfold W2; omega
  unfold C2; rw [e9W]
  exact replay _ _ _ _ 38 23 (by decide +kernel) t

theorem upper2 (t : ℕ) : shortcutStep^[24] (9 * C2 t - 1) = shortcutStep^[9] (W2 t) := by
  have eW : W2 t = (243*3597602046083072-1430) + (243*5410421842378752) * t := by unfold W2; omega
  have e9W : 9 * W2 t - 1 = (9*(243*3597602046083072-1430)-1) + (9*(243*5410421842378752)) * t := by unfold W2; omega
  have e9C : 9 * C2 t - 1 = (9*53903165910402331-1) + (9*81064793292668928) * t := by unfold C2; omega
  rw [e9C, eW]
  exact replay _ _ _ _ 24 9 (by decide +kernel) t

theorem row2 (t : ℕ) : C2 t % 1152 = 667 ∧ MersenneFiveWords.normal (C2 t) := by
  unfold C2 MersenneFiveWords.normal
  refine ⟨by omega, Or.inr ⟨by omega, ?_, by omega⟩⟩
  rintro ⟨m, hm⟩; omega

theorem ray2 (n : ℕ) : ∃ t, 2 ^ (5175 + 13122 * n) = 3597602046083072 + 5410421842378752 * t := by
  induction n with
  | zero =>
    refine ⟨2 ^ 5175 / 5410421842378752, ?_⟩
    have hm : 2 ^ 5175 % 5410421842378752 = 3597602046083072 := by decide +kernel
    have e := Nat.mod_add_div (2 ^ 5175) 5410421842378752
    rw [hm] at e
    rw [Nat.mul_zero, Nat.add_zero]; exact e.symm
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    have hm : (2 ^ 13122 * 3597602046083072) % 5410421842378752 = 3597602046083072 := by decide +kernel
    have hu := Nat.mod_add_div (2 ^ 13122 * 3597602046083072) 5410421842378752
    rw [hm] at hu
    generalize 2 ^ 13122 * 3597602046083072 / 5410421842378752 = v at hu
    refine ⟨v + 2 ^ 13122 * t, ?_⟩
    rw [show 5175 + 13122 * (n + 1) = 13122 + (5175 + 13122 * n) by ring, pow_add, ht, Nat.mul_add (2 ^ 13122), ← hu]
    generalize (2:ℕ) ^ 13122 = P
    ring

/-- Every `w(q) = 243·2^q − 1430` with `q ≡ 5175 (mod 13122)` is on ray 2, with both contacts. -/
theorem sibling2 (n : ℕ) : ∃ t, 243 * 2 ^ (5175 + 13122 * n) - 1430 = W2 t ∧
    (shortcutStep^[38] (C2 t) = shortcutStep^[23] (9 * W2 t - 1)) ∧ (shortcutStep^[24] (9 * C2 t - 1) = shortcutStep^[9] (W2 t)) := by
  obtain ⟨t, ht⟩ := ray2 n
  exact ⟨t, by unfold W2; rw [ht], lower2 t, upper2 t⟩

/-! ### Ray 3: `q ≡ 7227 (mod 13122)`, `C` on row 955 mod 1152 -/

def C3 (t : ℕ) : ℕ := 48231966379639483 + 81064793292668928 * t
def W3 (t : ℕ) : ℕ := 243 * (3219095168221184 + 5410421842378752 * t) - 1430

theorem lower3 (t : ℕ) : shortcutStep^[24] (C3 t) = shortcutStep^[9] (W3 t) := by
  have eW : W3 t = (243*3219095168221184-1430) + (243*5410421842378752) * t := by unfold W3; omega
  have e9W : 9 * W3 t - 1 = (9*(243*3219095168221184-1430)-1) + (9*(243*5410421842378752)) * t := by unfold W3; omega
  unfold C3; rw [eW]
  exact replay _ _ _ _ 24 9 (by decide +kernel) t

theorem upper3 (t : ℕ) : shortcutStep^[38] (9 * C3 t - 1) = shortcutStep^[23] (9 * W3 t - 1) := by
  have eW : W3 t = (243*3219095168221184-1430) + (243*5410421842378752) * t := by unfold W3; omega
  have e9W : 9 * W3 t - 1 = (9*(243*3219095168221184-1430)-1) + (9*(243*5410421842378752)) * t := by unfold W3; omega
  have e9C : 9 * C3 t - 1 = (9*48231966379639483-1) + (9*81064793292668928) * t := by unfold C3; omega
  rw [e9C, e9W]
  exact replay _ _ _ _ 38 23 (by decide +kernel) t

theorem row3 (t : ℕ) : C3 t % 1152 = 955 ∧ MersenneFiveWords.normal (C3 t) := by
  unfold C3 MersenneFiveWords.normal
  refine ⟨by omega, Or.inr ⟨by omega, ?_, by omega⟩⟩
  rintro ⟨m, hm⟩; omega

theorem ray3 (n : ℕ) : ∃ t, 2 ^ (7227 + 13122 * n) = 3219095168221184 + 5410421842378752 * t := by
  induction n with
  | zero =>
    refine ⟨2 ^ 7227 / 5410421842378752, ?_⟩
    have hm : 2 ^ 7227 % 5410421842378752 = 3219095168221184 := by decide +kernel
    have e := Nat.mod_add_div (2 ^ 7227) 5410421842378752
    rw [hm] at e
    rw [Nat.mul_zero, Nat.add_zero]; exact e.symm
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    have hm : (2 ^ 13122 * 3219095168221184) % 5410421842378752 = 3219095168221184 := by decide +kernel
    have hu := Nat.mod_add_div (2 ^ 13122 * 3219095168221184) 5410421842378752
    rw [hm] at hu
    generalize 2 ^ 13122 * 3219095168221184 / 5410421842378752 = v at hu
    refine ⟨v + 2 ^ 13122 * t, ?_⟩
    rw [show 7227 + 13122 * (n + 1) = 13122 + (7227 + 13122 * n) by ring, pow_add, ht, Nat.mul_add (2 ^ 13122), ← hu]
    generalize (2:ℕ) ^ 13122 = P
    ring

/-- Every `w(q) = 243·2^q − 1430` with `q ≡ 7227 (mod 13122)` is on ray 3, with both contacts. -/
theorem sibling3 (n : ℕ) : ∃ t, 243 * 2 ^ (7227 + 13122 * n) - 1430 = W3 t ∧
    (shortcutStep^[24] (C3 t) = shortcutStep^[9] (W3 t)) ∧ (shortcutStep^[38] (9 * C3 t - 1) = shortcutStep^[23] (9 * W3 t - 1)) := by
  obtain ⟨t, ht⟩ := ray3 n
  exact ⟨t, by unfold W3; rw [ht], lower3 t, upper3 t⟩

/-! ### Ray 4: `q ≡ 35723 (mod 118098)`, `C` on row 379 mod 1152 -/

def C4 (t : ℕ) : ℕ := 32754117454521211 + 81064793292668928 * t
def W4 (t : ℕ) : ℕ := 243 * (19674661067423744 + 48693796581408768 * t) - 1430

theorem lower4 (t : ℕ) : shortcutStep^[24] (C4 t) = shortcutStep^[9] (W4 t) := by
  have eW : W4 t = (243*19674661067423744-1430) + (243*48693796581408768) * t := by unfold W4; omega
  have e9W : 9 * W4 t - 1 = (9*(243*19674661067423744-1430)-1) + (9*(243*48693796581408768)) * t := by unfold W4; omega
  unfold C4; rw [eW]
  exact replay _ _ _ _ 24 9 (by decide +kernel) t

theorem upper4 (t : ℕ) : shortcutStep^[38] (9 * C4 t - 1) = shortcutStep^[23] (9 * W4 t - 1) := by
  have eW : W4 t = (243*19674661067423744-1430) + (243*48693796581408768) * t := by unfold W4; omega
  have e9W : 9 * W4 t - 1 = (9*(243*19674661067423744-1430)-1) + (9*(243*48693796581408768)) * t := by unfold W4; omega
  have e9C : 9 * C4 t - 1 = (9*32754117454521211-1) + (9*81064793292668928) * t := by unfold C4; omega
  rw [e9C, e9W]
  exact replay _ _ _ _ 38 23 (by decide +kernel) t

theorem row4 (t : ℕ) : C4 t % 1152 = 379 ∧ MersenneFiveWords.normal (C4 t) := by
  unfold C4 MersenneFiveWords.normal
  refine ⟨by omega, Or.inr ⟨by omega, ?_, by omega⟩⟩
  rintro ⟨m, hm⟩; omega

theorem ray4 (n : ℕ) : ∃ t, 2 ^ (35723 + 118098 * n) = 19674661067423744 + 48693796581408768 * t := by
  induction n with
  | zero =>
    refine ⟨2 ^ 35723 / 48693796581408768, ?_⟩
    have hm : 2 ^ 35723 % 48693796581408768 = 19674661067423744 := by decide +kernel
    have e := Nat.mod_add_div (2 ^ 35723) 48693796581408768
    rw [hm] at e
    rw [Nat.mul_zero, Nat.add_zero]; exact e.symm
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    have hm : (2 ^ 118098 * 19674661067423744) % 48693796581408768 = 19674661067423744 := by decide +kernel
    have hu := Nat.mod_add_div (2 ^ 118098 * 19674661067423744) 48693796581408768
    rw [hm] at hu
    generalize 2 ^ 118098 * 19674661067423744 / 48693796581408768 = v at hu
    refine ⟨v + 2 ^ 118098 * t, ?_⟩
    rw [show 35723 + 118098 * (n + 1) = 118098 + (35723 + 118098 * n) by ring, pow_add, ht, Nat.mul_add (2 ^ 118098), ← hu]
    generalize (2:ℕ) ^ 118098 = P
    ring

/-- Every `w(q) = 243·2^q − 1430` with `q ≡ 35723 (mod 118098)` is on ray 4, with both contacts. -/
theorem sibling4 (n : ℕ) : ∃ t, 243 * 2 ^ (35723 + 118098 * n) - 1430 = W4 t ∧
    (shortcutStep^[24] (C4 t) = shortcutStep^[9] (W4 t)) ∧ (shortcutStep^[38] (9 * C4 t - 1) = shortcutStep^[23] (9 * W4 t - 1)) := by
  obtain ⟨t, ht⟩ := ray4 n
  exact ⟨t, by unfold W4; rw [ht], lower4 t, upper4 t⟩

#print axioms replay
#print axioms sibling1
#print axioms sibling2
#print axioms sibling3
#print axioms sibling4
#print axioms row3

end CollatzConjecture.LowerLaneSiblingRays
