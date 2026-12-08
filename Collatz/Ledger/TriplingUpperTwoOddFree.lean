import Collatz.Ledger.TriplingUpperTwoOddShallow
import Collatz.Ledger.TriplingUpperPrefixZero

namespace CollatzConjecture

open Function

private def twoOddFreeBefore : ℕ → Option (ℕ × ℕ)
  | 2 | 3 => some (9, 0)
  | 4 | 5 => some (11, 0)
  | 8 | 9 => some (20, 1)
  | 10 | 11 | 13 | 15 => some (31, 0)
  | 20 | 21 => some (49, 0)
  | 30 | 31 | 32 | 33 | 37 => some (73, 0)
  | 42 => some (103, 0)
  | _ => none

private def twoOddFreeAfter : ℕ → Option (ℕ × ℕ)
  | 2 => some (5, 0)
  | 3 => some (10, 0)
  | 5 => some (15, 0)
  | 6 => some (16, 1)
  | 7 | 8 => some (23, 0)
  | 10 => some (21, 0)
  | 12 => some (36, 0)
  | 13 => some (33, 0)
  | 14 => some (35, 0)
  | 16 => some (44, 0)
  | 17 => some (39, 0)
  | 19 | 20 => some (42, 0)
  | 21 => some (45, 0)
  | 26 => some (52, 1)
  | 31 => some (75, 0)
  | 32 => some (73, 0)
  | 38 => some (83, 0)
  | 41 => some (89, 0)
  | 42 => some (103, 0)
  | _ => none

private def twoOddFreeRow (D g : ℕ) : Option (ℕ × ℕ) :=
  if g = 2 then twoOddFreeBefore D
  else if g = triplingSecondaryUpperFirstDepth D + 1 then twoOddFreeAfter D else none

private def twoOddFreeClock (p : ℕ × ℕ) : ℕ :=
  if p.2 = 0 then p.1 + 2 else p.1

/-- The exact total clock for a free two-odd return, when the shallow reference has one. -/
def triplingTwoOddShallowFreeTotalClock (D g : ℕ) : Option ℕ :=
  (twoOddFreeRow D g).map twoOddFreeClock

private def twoOddFreeSeed (C A : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let s := twoOddFreeSeed C A n
    if ((C * s + A) / 2 ^ n) % 2 = 0 then s else s + 2 ^ n

private def twoOddFreeValid (D g t E : ℕ) : Prop :=
  let A := triplingTwoOddShallowOffset g
  let C := 3 ^ (D + 2)
  let s := twoOddFreeSeed C A t
  let o := (C * s + A) / 2 ^ t
  2 ≤ g ∧ g + 2 ≤ twoOddFreeClock (t, E) ∧ (E = 0 ∨ E = 1) ∧ s < 2 ^ t ∧
    C * s + A = 2 ^ t * o ∧ shortcutStep^[t] s = 1 + 3 ^ E * o ∧
    shortcutSlope t s = 3 ^ (D + 2 + E)

private instance (D g t E : ℕ) : Decidable (twoOddFreeValid D g t E) := by
  unfold twoOddFreeValid
  infer_instance

private def twoOddFreeValidRow (D g : ℕ) (row : Option (ℕ × ℕ)) : Prop :=
  match row with
  | none => True
  | some (t, E) => twoOddFreeValid D g t E

private instance (D g : ℕ) (row : Option (ℕ × ℕ)) : Decidable (twoOddFreeValidRow D g row) := by
  cases row with
  | none => exact isTrue trivial
  | some p => exact inferInstanceAs (Decidable (twoOddFreeValid D g p.1 p.2))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem twoOddFreeBefore_valid : ∀ D : Fin 43, twoOddFreeValidRow D.val 2 (twoOddFreeBefore D.val) := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem twoOddFreeAfter_valid : ∀ D : Fin 43, twoOddFreeValidRow D.val
    (triplingSecondaryUpperFirstDepth D.val + 1) (twoOddFreeAfter D.val) := by
  decide

/-- The selected clock gives a certified positive landing with the exact free-merge parity. -/
theorem triplingTwoOddShallowFree_profile {D g G : ℕ} (hD : D ≤ 42)
    (hclock : triplingTwoOddShallowFreeTotalClock D g = some G) :
    ∃ p : TriplingShiftedPositiveLanding (D + 2) ((2 : ℤ) ^ g * (5 : ℕ) - 3 ^ 2),
      2 ≤ g ∧ g + 2 ≤ G ∧ ((p.excess = 0 ∧ G = p.clock + 2) ∨ (p.excess = 1 ∧ G = p.clock)) := by
  let j : Fin 43 := ⟨D, by omega⟩
  have hvalid : twoOddFreeValidRow D g (twoOddFreeRow D g) := by
    by_cases hbefore : g = 2
    · subst g
      simpa only [twoOddFreeRow, ite_true] using twoOddFreeBefore_valid j
    · by_cases hafter : g = triplingSecondaryUpperFirstDepth D + 1
      · rw [twoOddFreeRow, ite_eq_right hbefore, ite_eq_left hafter, hafter]
        exact twoOddFreeAfter_valid j
      · simp [twoOddFreeRow, hbefore, hafter, twoOddFreeValidRow]
  cases hrow : twoOddFreeRow D g with
  | none => simp [triplingTwoOddShallowFreeTotalClock, hrow] at hclock
  | some p =>
    obtain ⟨t, E⟩ := p
    rw [hrow] at hvalid
    have ht : twoOddFreeClock (t, E) = G := by
      simpa [triplingTwoOddShallowFreeTotalClock, hrow] using hclock
    rcases hvalid with ⟨hg, hgG, hE, hseed, hres, hdest, hslope⟩
    let A := triplingTwoOddShallowOffset g
    let C := 3 ^ (D + 2)
    let s := twoOddFreeSeed C A t
    let o := (C * s + A) / 2 ^ t
    have h2 : 4 ≤ (2 : ℕ) ^ g := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hg
    have hA : (A : ℤ) = (2 : ℤ) ^ g * (5 : ℕ) - 3 ^ 2 := by
      dsimp [A, triplingTwoOddShallowOffset]
      rw [Int.ofNat_sub (by omega)]
      push_cast
      ring
    refine ⟨⟨t, E, s, o, hseed, ?_, ?_, hslope⟩, hg, ht ▸ hgG, ?_⟩
    · rw [← hA]
      exact_mod_cast hres
    · exact_mod_cast hdest
    · rcases hE with rfl | rfl
      · exact Or.inl ⟨rfl, ht.symm⟩
      · exact Or.inr ⟨rfl, ht.symm⟩

private theorem twoOddFree_twiceOdd {n : ℕ} (hn : Odd n) : 2 * shortcutStep n = 3 * n + 1 := by
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  have := Nat.odd_iff.mp hn
  omega

/-- The two-odd affine shape and an exact reference clock give ordinary agreement. -/
theorem triplingAgreement_of_twoOddShallowFreeClock {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b d D u g v G X : ℕ}
    (hD : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v) (hx : Odd X)
    (hZ : 3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X)
    (hclock : triplingTwoOddShallowFreeTotalClock D g = some G) : P b ↔ P (9 * b - 1) := by
  obtain ⟨p, hg, hG, hfree⟩ := triplingTwoOddShallowFree_profile hD hclock
  let H := G - (g + 2)
  let Y := 2 ^ H * X
  have hlen : g + 2 + H = G := by dsimp [H]; omega
  have hcoef : triplingTwoOddShallowOffset g + 9 = 2 ^ g * 5 := by
    have h2 : 4 ≤ (2 : ℕ) ^ g := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hg
    unfold triplingTwoOddShallowOffset
    omega
  have hfac : 2 ^ G * X = 2 ^ g * (4 * Y) := by
    rw [← hlen, pow_add (2 : ℕ) (g + 2) H, pow_add (2 : ℕ) g 2]
    dsimp [Y]
    ring
  have hA : 3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ g * (9 * v + 5) := by
    calc
      _ = 9 * (1 + 2 ^ g * v) + triplingTwoOddShallowOffset g := by
        rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide,
          show (3 : ℕ) ^ D * 9 * u = 9 * (3 ^ D * u) by ring, hu]
      _ = 9 * (2 ^ g * v) + (triplingTwoOddShallowOffset g + 9) := by ring
      _ = _ := by rw [hcoef]; ring
  have heq : 9 * v + 5 = 4 * Y := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ g)
    (hA.symm.trans (hZ.trans hfac))
  have hv4 : v % 4 = 3 := by have := Nat.mod_add_div v 4; omega
  have hvOdd : Odd v := Nat.odd_iff.mpr (by omega)
  have h1 := twoOddFree_twiceOdd hvOdd
  have h2 := twoOddFree_twiceOdd (n := shortcutStep v) (Nat.odd_iff.mpr (by omega))
  have hr : shortcutStep^[2] v = Y := by change shortcutStep (shortcutStep v) = Y; omega
  exact triplingAgreement_of_upperPrefixPositiveClock hp p hphase hb hg hu hx hr
    (show 2 ^ 2 * Y = 3 ^ 2 * v + 5 by omega) (show Y = 2 ^ H * X by rfl) (by rw [hlen]; exact hfree)

/-- Exact joint-split families on which two odd upper steps pay for an ordinary merger. -/
def TriplingTwoOddShallowFreeCovered (b : ℕ) : Prop :=
  ∃ d D u g v G X : ℕ, d ≤ 39 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    3 ^ D * u = 1 + 2 ^ g * v ∧ triplingTwoOddShallowFreeTotalClock D g = some G ∧ Odd X ∧
    3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X

theorem triplingAgreement_of_twoOddShallowFreeCovered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (h : TriplingTwoOddShallowFreeCovered b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, g, v, G, X, hd, hphase, hb, hu, hclock, hx, hZ⟩ := h
  exact triplingAgreement_of_twoOddShallowFreeClock hp (by omega) hphase hb hu hx hZ hclock

#print axioms triplingTwoOddShallowFree_profile
#print axioms triplingAgreement_of_twoOddShallowFreeClock
#print axioms triplingAgreement_of_twoOddShallowFreeCovered

end CollatzConjecture
