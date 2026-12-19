import Collatz.Community.Ledger.TriplingLow0PredecessorSix

/-! # Whole physical binary family k = 6 (mod 16)

The pre-existing PhysicalBinaryWindow certificate leaf BBAPPababbbpBBjA
applies to the entire missing ray. Its actual three prices are below the
original caller; its terminal is paid by the existing label interval.
No new word search or binary/ternary partition is used. This removes the
short-tail restriction of the intervening contracting-return theorems.
-/

namespace CollatzConjecture.TriplingLow0PredecessorSixteen

open private walk walk_sound from Collatz.Community.Ledger.PhysicalBinaryWindow
open private F atIndex from Collatz.Community.Ledger.DeepTowerBinaryBudget

private theorem existing_leaf {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (earlier : SparseBinaryDiagonal.Earlier P (10085+18432*j)) :
    P (12763+23328*j) ↔ P (8509+15552*j) := by
  have bank : PhysicalBinaryWindow.Window P 1 (18432*j+10084) := by
    intro q qp price
    exact earlier q qp (by omega)
  have path := walk_sound hp "BBAPPababbbpBBjA".toList 1
    (18432,10084) (23328,12764) (15552,8510) (by decide +kernel) j bank
  change P (23328*j+12764-1) ↔ P (15552*j+8510-1) at path
  rw [show 23328*j+12764-1=12763+23328*j by omega,
    show 15552*j+8510-1=8509+15552*j by omega] at path
  exact path

private theorem physical_paths (j : ℕ) :
    shortcutStep^[5] (20170+36864*j)=1891+3456*j ∧
      shortcutStep^[5] (9*(20170+36864*j)-1)=81*(1891+3456*j)-5 := by
  have lo := shortcutIterate_add_pow 5 10 (630+1152*j)
  rw [show shortcutStep^[5] 10=1 by decide, show shortcutSlope 5 10=3 by decide] at lo
  have hi := shortcutIterate_add_pow 5 25 (5672+10368*j)
  rw [show shortcutStep^[5] 25=22 by decide, show shortcutSlope 5 25=27 by decide] at hi
  constructor
  · rw [show 20170+36864*j=10+2^5*(630+1152*j) by omega,lo]
    omega
  · rw [show 9*(20170+36864*j)-1=25+2^5*(5672+10368*j) by omega,hi]
    omega

private theorem edge_on_missing_ray {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (earlier : SparseBinaryDiagonal.Earlier P (10085+18432*j)) :
    PhysicalBinaryWindow.Edge P (10085+18432*j) := by
  let u := 10085+18432*j
  let t := 1891+3456*j
  let b := 3191+5832*j
  let N := 8509+15552*j
  change SparseBinaryDiagonal.Earlier P u at earlier
  have bp : 0<b := by dsimp [b]; omega
  have eb := earlier b bp (by dsimp [b,u]; omega)
  have e3 := earlier (3*b) (by omega) (by dsimp [b,u]; omega)
  unfold PhysicalBinaryWindow.Edge at eb e3
  simp only [← Nat.mul_assoc] at e3
  have middle := inv (8*b-1)
  rw [show shortcutStep (8*b-1)=12*b-1 by
    rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega] at middle
  have upper := inv (81*t-5)
  rw [show shortcutStep (81*t-5)=24*b-1 by
    rw [TowerJumpIsCollatz.ss_even _ (by dsimp [t]; omega)]
    dsimp [b,t]; omega] at upper
  have chain : P (4*b-1) ↔ P (81*t-5) :=
    eb.trans (middle.trans (e3.trans upper.symm))
  have margin : 8*(N+1)<9*u := by dsimp [N,u]; omega
  have bank : PhysicalBinaryWindow.Window P 9 (8*(N+1)) :=
    fun q qp cost => earlier q qp (by omega)
  have paid := PhysicalBinaryWindow.labels_through inv N bank
  have common : P t ↔ P N :=
    (paid t (by dsimp [t]; omega) (by dsimp [t,N]; omega)).trans
      (paid N (by dsimp [N]; omega) le_rfl).symm
  have last : P (4*b-1) ↔ P N := by
    change P (4*(3191+5832*j)-1) ↔ P (8509+15552*j)
    rw [show 4*(3191+5832*j)-1=12763+23328*j by omega]
    exact existing_leaf inv j earlier
  obtain ⟨lo,hi⟩ := physical_paths j
  have lower := TrivialCycleLadder.label_iterate inv 5 (20170+36864*j)
  have higher := TrivialCycleLadder.label_iterate inv 5 (9*(20170+36864*j)-1)
  rw [lo] at lower
  rw [hi] at higher
  apply (PhysicalBinaryRank.physical_substitution inv (by dsimp [u]; omega : u%72=5) earlier).mp
  change P (2*u) ↔ P (9*(2*u)-1)
  rw [show 2*u=20170+36864*j by dsimp [u]; omega]
  exact lower.trans (common.trans (last.symm.trans (chain.trans higher.symm)))

/-- The whole progression u=869+2304j is recoverable at the original cap.
Every hard unit outside covered and this progression retains its test. -/
theorem window_of_predecessor_sixteen
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨ (∃ j : ℕ, u = 869 + 2304 * j))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n
      simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply TriplingLow0PredecessorSix.window_of_predecessor_six hp d cap
    (fun u => covered u ∨ ∃ j : ℕ, u=10085+18432*j)
  · intro u positive price branch earlier
    rcases branch with old | ⟨j,rfl⟩
    · exact recover u positive price old earlier
    · exact edge_on_missing_ray inv j earlier
  · intro s w odd unit crest price uncovered
    apply test s w odd unit crest price
    intro branch
    apply uncovered
    rcases branch with old | ⟨j,hj⟩
    · exact Or.inl (Or.inl old)
    · by_cases one : j%2=1
      · exact Or.inr (Or.inl ⟨j/2,by omega⟩)
      · by_cases two : j%4=2
        · exact Or.inr (Or.inr (Or.inl ⟨j/4,by omega⟩))
        · by_cases zero : j%8=0
          · exact Or.inr (Or.inr (Or.inr ⟨j/8,by omega⟩))
          · exact Or.inl (Or.inr ⟨j/8,by omega⟩)

#print axioms window_of_predecessor_sixteen

end CollatzConjecture.TriplingLow0PredecessorSixteen
