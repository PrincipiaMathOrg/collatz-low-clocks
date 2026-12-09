import Collatz.Ledger.TriplingClockTwoThreeShortGap
import Collatz.Ledger.TriplingClockTwoOddCycleAdjacentOpposite

namespace CollatzConjecture

open Function

private theorem sixGapLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i x y : ℕ} (h : shortcutStep^[i] x = y) : P x ↔ P y := by
  subst y
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem sixGapAddTwoStep (m : ℕ) (hm : 0 < m) :
    shortcutStep^[3] (8 * m - 7) = 9 * m - 7 ∧
      shortcutStep^[3] (8 * m - 5) = 9 * m - 5 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  constructor
  · rw [show 8 * (k + 1) - 7 = 1 + 2 ^ 3 * k by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[3] 1 = 2 by decide,
      show shortcutSlope 3 1 = 9 by decide]
    omega
  · rw [show 8 * (k + 1) - 5 = 3 + 2 ^ 3 * k by norm_num; omega,
      shortcutIterate_add_pow, show shortcutStep^[3] 3 = 4 by decide,
      show shortcutSlope 3 3 = 9 by decide]
    omega

/-- Fold an additive gap of two about the reference −7 at arbitrary precision. -/
theorem triplingAgreement_iff_additiveTwoFold {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (P (8 ^ j * m - 7) ↔ P (8 ^ j * m - 5)) ↔
      (P (9 ^ j * m - 7) ↔ P (9 ^ j * m - 5)) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
      obtain ⟨hl, hr⟩ := sixGapAddTwoStep (8 ^ j * m) (by positivity)
      have step := iff_congr (sixGapLabel hp hl) (sixGapLabel hp hr)
      rw [show 8 * (8 ^ j * m) = 8 ^ (j + 1) * m by ring,
        show 9 * (8 ^ j * m) = 8 ^ j * (9 * m) by ring] at step
      have rest := ih (m := 9 * m) (by positivity)
      rw [show 9 ^ j * (9 * m) = 9 ^ (j + 1) * m by ring] at rest
      exact step.trans rest

private theorem sixGapAdjacentStep (a : ℕ) :
    shortcutStep^[2] (1 + 4 * a) = 1 + 3 * a ∧
      shortcutStep^[2] (2 + 4 * a) = 2 + 3 * a := by
  constructor
  · simpa only [show (2 : ℕ) ^ 2 = 4 by decide, show shortcutStep^[2] 1 = 1 by decide,
      show shortcutSlope 2 1 = 3 by decide] using shortcutIterate_add_pow 2 1 a
  · simpa only [show (2 : ℕ) ^ 2 = 4 by decide, show shortcutStep^[2] 2 = 2 by decide,
      show shortcutSlope 2 2 = 3 by decide] using shortcutIterate_add_pow 2 2 a

/-- Contract an adjacent pair about the reference 1 for any number of folds. -/
theorem triplingAgreement_iff_adjacentPositiveFold {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (p a : ℕ) :
    (P (1 + 4 ^ p * a) ↔ P (2 + 4 ^ p * a)) ↔
      (P (1 + 3 ^ p * a) ↔ P (2 + 3 ^ p * a)) := by
  induction p generalizing a with
  | zero => simp
  | succ p ih =>
      obtain ⟨hl, hr⟩ := sixGapAdjacentStep (4 ^ p * a)
      have step := iff_congr (sixGapLabel hp hl) (sixGapLabel hp hr)
      rw [show 4 * (4 ^ p * a) = 4 ^ (p + 1) * a by ring,
        show 3 * (4 ^ p * a) = 4 ^ p * (3 * a) by ring] at step
      have rest := ih (3 * a)
      rw [show 3 ^ p * (3 * a) = 3 ^ (p + 1) * a by ring] at rest
      exact step.trans rest

/-- The even additive exit reaches the contracted adjacent pair. Any proof of
its terminal agreement can retain the induction budget of the original pair. -/
theorem triplingAgreement_iff_additiveTwoFoldedAdjacent {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {j m p a : ℕ} (hm : 0 < m)
    (heven : 9 ^ j * m = 2 * (1 + 4 ^ p * a) + 7) :
    (P (8 ^ j * m - 7) ↔ P (8 ^ j * m - 5)) ↔
      (P (1 + 3 ^ p * a) ↔ P (2 + 3 ^ p * a)) := by
  let n := 1 + 4 ^ p * a
  have hl : 9 ^ j * m - 7 = 2 ^ 1 * n := by
    change 9 ^ j * m = 2 * n + 7 at heven
    norm_num
    omega
  have hr : 9 ^ j * m - 5 = 2 ^ 1 * (n + 1) := by
    change 9 ^ j * m = 2 * n + 7 at heven
    norm_num
    omega
  have lower : P (9 ^ j * m - 7) ↔ P n :=
    sixGapLabel hp (by rw [hl]; exact shortcutFork_halvings 1 n)
  have upper : P (9 ^ j * m - 5) ↔ P (n + 1) :=
    sixGapLabel hp (by rw [hr]; exact shortcutFork_halvings 1 (n + 1))
  have adjacent : (P n ↔ P (n + 1)) ↔ (P (1 + 3 ^ p * a) ↔ P (2 + 3 ^ p * a)) := by
    dsimp only [n]
    simpa only [show ∀ x : ℕ, 1 + x + 1 = 2 + x by intro x; omega] using
      triplingAgreement_iff_adjacentPositiveFold hp p a
  exact (triplingAgreement_iff_additiveTwoFold hp hm j).trans ((iff_congr lower upper).trans adjacent)

/-- The favorable even adjacent phase gives a free merger at arbitrary odd-run length. -/
theorem triplingAgreement_of_additiveTwoAdjacentMerge {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {j m p a s o : ℕ} (hm : 0 < m)
    (heven : 9 ^ j * m = 2 * (1 + 4 ^ p * a) + 7)
    (hexit : 1 + 3 ^ p * a = 2 * (2 ^ s * o - 1))
    (ho : Odd o) (hphase : (3 ^ s * o) % 4 = 3) :
    P (8 ^ j * m - 7) ↔ P (8 ^ j * m - 5) := by
  obtain ⟨left, right⟩ := triplingAdjacentEvenOddRun_merge ho hphase
  have merge := (sixGapLabel hp left).trans (sixGapLabel hp right).symm
  have terminal : P (1 + 3 ^ p * a) ↔ P (2 + 3 ^ p * a) := by
    rw [show 2 + 3 ^ p * a = (1 + 3 ^ p * a) + 1 by omega, hexit]
    exact merge
  exact (triplingAgreement_iff_additiveTwoFoldedAdjacent hp hm heven).mpr terminal

def TriplingSixGapAdjacentCovered (b : ℕ) : Prop :=
  ∃ r j m p a s o : ℕ, b = 31 + 256 * r ∧ 0 < m ∧ 96 + 729 * r = 8 ^ j * m ∧
    9 ^ j * m = 2 * (1 + 4 ^ p * a) + 7 ∧ 1 + 3 ^ p * a = 2 * (2 ^ s * o - 1) ∧
    Odd o ∧ ((3 ^ s * o) % 4 = 3 ∨ ((3 ^ s * o) % 4 = 1 ∧
      TriplingGapTwoEvenAdjacentChain (fun _ => False) ((3 ^ s * o - 1) / 4)))

theorem triplingAgreement_of_sixGapAdjacentCovered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hc : TriplingSixGapAdjacentCovered b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨r, j, m, p, a, s, o, rfl, hm, hpow, heven, hexit, ho, hphase⟩ := hc
  have h : P (8 ^ j * m - 7) ↔ P (8 ^ j * m - 5) := by
    rcases hphase with hfree | ⟨hopp, hchain⟩
    · exact triplingAgreement_of_additiveTwoAdjacentMerge hp hm heven hexit ho hfree
    · have ht := triplingAgreement_of_gapTwoEvenAdjacentChain hp (fun _ h => False.elim h) hchain
      have hadj := (triplingAgreement_iff_adjacentEvenOddRunGap hp ho hopp).mpr ht
      apply (triplingAgreement_iff_additiveTwoFoldedAdjacent hp hm heven).mpr
      simpa only [show 2 + 3 ^ p * a = (1 + 3 ^ p * a) + 1 by omega, hexit] using hadj
  rw [← hpow, show 96 + 729 * r - 7 = 89 + 729 * r by omega,
    show 96 + 729 * r - 5 = 91 + 729 * r by omega] at h
  rw [show 9 * (31 + 256 * r) - 1 = 278 + 2304 * r by omega]
  exact (triplingClockTwoThree_iff_addTwo hp r).mpr h

#print axioms triplingAgreement_iff_additiveTwoFold
#print axioms triplingAgreement_iff_adjacentPositiveFold
#print axioms triplingAgreement_iff_additiveTwoFoldedAdjacent
#print axioms triplingAgreement_of_additiveTwoAdjacentMerge
#print axioms triplingAgreement_of_sixGapAdjacentCovered

end CollatzConjecture
