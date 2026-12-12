import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilyThirdAnchorResidual4
open TriplingFullHorizonResidual
open private HasWalletLabel labels_of_old label_of_search from Collatz.Community.Ledger.TriplingFullHorizonResidual

private theorem small_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {z : ℕ}
    (below : ∀ u : ℕ, 0<u → u<z → u%3≠0 → (P u ↔ P 1)) :
    ∀ y : ℕ, 0<y → 3*y+1<2*z → (P y ↔ P 1) := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro pos paid
    by_cases even : Even y
    · have eq : shortcutStep y=y/2 := by simp [shortcutStep,even]
      have parity := Nat.even_iff.mp even
      have step := hp y
      rw [eq] at step
      exact step.trans (ih (y/2) (by omega) (by omega) (by omega))
    · have parity : y%2=1 := by
        by_contra h
        exact even (Nat.even_iff.mpr (by omega))
      have eq : shortcutStep y=(3*y+1)/2 := by simp [shortcutStep,even]
      have hu : (3*y+1)/2%3≠0 := by omega
      have yes := below ((3*y+1)/2) (by omega) (by omega) hu
      rw [←eq] at yes
      exact (hp y).trans yes

/-- A successful full-horizon test pays the two labels using the smaller-unit
    induction at the physical source whenever the original wallet fits there. -/
theorem wallet_source_step {P : ℕ → Prop} (hp : ∀ t, P t ↔ P (shortcutStep t)) (n B : ℕ)
    (profile : B%144=10) (tariff : 3*B+196609<2*196609*n)
    (below : ∀ u : ℕ, 0<u → u<n → u%3≠0 → (P u ↔ P 1))
    (outside : ¬TriplingFullHorizonResidual.Residual4 B) :
    TriplingOneFamilySparseRequests.Q P B := by
  let k:=B/144
  have address : B=10+144*k := by dsimp [k]; omega
  have yes : test4 k=true := by
    cases flag : test4 k with
    | true => rfl
    | false => exact False.elim (outside flag)
  have both : HasWalletLabel P B B ∧ HasWalletLabel P B (9*B-1) := by
    rw [address]
    obtain old|pair := Bool.or_eq_true_iff.mp yes
    · exact labels_of_old hp old
    · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp pair
      exact ⟨label_of_search hp lo,label_of_search hp hi⟩
  have buy (x : ℕ) (h : HasWalletLabel P B x) : P x ↔ P 1 := by
    obtain ⟨y,py,cash,lab⟩ := h
    have budget : 3*y+1<2*n := by omega
    exact lab.trans (small_label hp below y py budget)
  exact (buy B both.1).trans (buy (9*B-1) both.2).symm

/-- The twelve remaining anchor progressions have this common literal parent.
    The conclusion holds on every parameter at which that parent passes the test. -/
theorem source_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : ∀ u : ℕ, 0<u → u<83619938584277113228935+94538006609626678356576*m →
      u%3≠0 → (P u ↔ P 1))
    (outside : ¬TriplingFullHorizonResidual.Residual4
      (512*(83619938584277113228935+94538006609626678356576*m)+394)) :
    TriplingOneFamilySparseRequests.Q P
      (512*(83619938584277113228935+94538006609626678356576*m)+394) :=
  wallet_source_step hp _ _ (by omega) (by omega) below outside

#print axioms wallet_source_step
#print axioms source_step
end CollatzConjecture.OneFamilyThirdAnchorResidual4
