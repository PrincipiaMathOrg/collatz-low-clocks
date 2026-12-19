import Collatz.Community.Ledger.OneFamilySparseWeightThreeFlanks

namespace CollatzConjecture.OneFamilySparse18717WeightThree
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseWeightThreeFlanks (selected label)
open HeightOneWeightThreeDivisors (G H)
open private row move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

def degree (j : ℕ) : ℕ := 3282035916+6973568802*j

/-- The actual weight-three coefficient reading purchases the original guarded buyer. -/
theorem original (j : ℕ) (charge : (H (degree j) / G (degree j))%5=1)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (22412235390346+21134460321792*(14+32*j))) :
    Q P (22412235390346+21134460321792*(14+32*j)) := by
  let t := 14+32*j
  let b := 22412235390346+21134460321792*t
  change P b ↔ P (9*b-1)
  have low : P b ↔ P 1 :=
    (move inv ((row 22412235390346 21134460321792 24 324617219 306110016 t (by decide) (by decide +kernel)).trans
      (row 96182879 90699264 3 324617219 306110016 t (by decide) (by decide +kernel)).symm)).trans
      (price inv below (by omega) (by dsimp [t]; omega))
  have first : P (9*b-1) ↔ P (degree j-1) := by
    rw [show 9*b-1=2864652119058905+6086724572676096*j by dsimp [b,t]; omega,
        show degree j-1=3282035915+6973568802*j by dsimp [degree]; omega]
    exact move inv ((row 2864652119058905 6086724572676096 34 3282035915 6973568802 j (by decide) (by decide +kernel)).trans
      (row 3282035915 6973568802 0 3282035915 6973568802 j (by decide) (by decide +kernel)).symm)
  have sel : selected (degree j)=1641017957+3486784401*j := by
    rw [selected,if_neg (show degree j%2≠1 by dsimp [degree]; omega),
        if_neg (show (H (degree j) / G (degree j))%5≠4 by omega)]
    dsimp [degree]; omega
  have second := label (degree j) (by dsimp [degree]; omega) inv
  rw [sel] at second
  apply low.trans
  apply Iff.symm
  exact (first.trans second).trans ((move inv
    ((row 1641017957 3486784401 0 1641017957 3486784401 j (by decide) (by decide +kernel)).trans
      (row 1094011971 2324522934 1 1641017957 3486784401 j (by decide) (by decide +kernel)).symm)).trans
    (price inv below (by omega) (by omega)))

#print axioms original
end CollatzConjecture.OneFamilySparse18717WeightThree
