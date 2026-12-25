import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

namespace CollatzConjecture.Row314EightPlusSevenCriterion

private theorem line (h c k u a d : ℕ)
    (first : shortcutStep^[h] c = a) (increment : shortcutSlope h c * k = d) :
    shortcutStep^[h] (c + (2^h*k)*u) = a + d*u := by
  rw [Nat.mul_assoc, shortcutIterate_add_pow, first, ←Nat.mul_assoc, increment]

/-- Comparing x to 8x+7 in the forward direction suffices up to this finite index. -/
theorem interval {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (one : P 1) (N : ℕ)
    (next : ∀ x, 0 < x → 4*x+3 ≤ N → P x → P (8*x+7)) :
    ∀ n, 0 < n → n ≤ N → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos small
    by_cases base : n = 1
    · simpa only [base] using one
    by_cases even : n % 2 = 0
    · let j := (n-2)/2
      have de : n=2+2*j := by dsimp [j]; omega
      have hit := line 1 2 1 j 1 1 (by decide +kernel) (by decide +kernel)
      have id : shortcutStep^[1] n=1+j := by simpa [de] using hit
      exact (OneFamilyChainEndToEnd.label_iterate inv 1 n).mpr
        (id ▸ ih (1+j) (by omega) (by omega) (by omega))
    by_cases first : n % 4 = 1
    · let j := (n-5)/4
      have de : n=5+4*j := by dsimp [j]; omega
      have h := line 2 5 1 j 4 3 (by decide +kernel) (by decide +kernel)
      have id : shortcutStep^[2] n=4+3*j := by rw [de]; exact h
      exact (OneFamilyChainEndToEnd.label_iterate inv 2 n).mpr
        (id ▸ ih (4+3*j) (by omega) (by omega) (by omega))
    by_cases three : n % 16 = 3
    · let j := n/16
      have de : n=3+16*j := by dsimp [j]; omega
      have h := line 4 3 1 j 2 9 (by decide +kernel) (by decide +kernel)
      have id : shortcutStep^[4] n=2+9*j := by rw [de]; exact h
      exact (OneFamilyChainEndToEnd.label_iterate inv 4 n).mpr
        (id ▸ ih (2+9*j) (by omega) (by omega) (by omega))
    by_cases eleven : n % 16 = 11
    · let j := n/16
      have de : n=11+16*j := by dsimp [j]; omega
      have a := line 4 11 1 j 20 27 (by decide +kernel) (by decide +kernel)
      have b := line 5 23 1 j 20 27 (by decide +kernel) (by decide +kernel)
      have id : shortcutStep^[4] n = shortcutStep^[5] (8*(4*j+2)+7) := by
        rw [de,show 8*(4*j+2)+7=23+32*j by omega]; exact a.trans b.symm
      have low := ih (4*j+2) (by omega) (by omega) (by omega)
      have good := next (4*j+2) (by omega) (by omega) low
      exact (OneFamilyChainEndToEnd.label_iterate inv 4 n).mpr
        (id ▸ (OneFamilyChainEndToEnd.label_iterate inv 5 _).mp good)
    by_cases seven : n=7
    · have reach : shortcutStep^[11] 7=1 := by decide +kernel
      exact seven ▸ (OneFamilyChainEndToEnd.label_iterate inv 11 7).mpr (reach ▸ one)
    let j := n/8
    have de : n=8*j+7 := by dsimp [j]; omega
    have good := next j (by omega) (by omega) (ih j (by omega) (by omega) (by omega))
    rwa [←de] at good

/-- The representative is unguarded and one-way for ReachesOne. -/
theorem goals_iff : Row314RayFirstFailureCriteria.Goals ↔
    ∀ x, 0 < x → ReachesOne x → ReachesOne (8*x+7) := by
  rw [Row314RayFirstFailureCriteria.goals_iff]
  constructor
  · exact fun all x _ _ => all _ (by omega)
  · intro all n pos
    exact interval OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
      ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩) n (fun x hx _ => all x hx) n pos (by omega)

/-- On this entire original k=5 tube the two labels are exactly the representative pair.
    Any fixed predicate and any hypotheses held at the starting buyer can be retained. -/
theorem physical {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    (P (1178002+4718592*j) ↔ P (9*(1178002+4718592*j)-1)) ↔
        (P (5823+23328*j) ↔ P (8*(5823+23328*j)+7)) := by
  let B := 1178002+4718592*j
  let x := 5823+23328*j
  have lo : shortcutStep^[11] B = 8*x+7 := calc
    _ = 46591+186624*j := line 11 1178002 2304 j _ _ (by decide +kernel) (by decide +kernel)
    _ = _ := by dsimp only [x]; omega
  have hi : shortcutStep^[19] (9*B-1) = shortcutStep^[5] x := calc
    _ = shortcutStep^[19] (10602017+42467328*j) := by congr 1; dsimp only [B]; omega
    _ = 44225+177147*j := line 19 10602017 81 j _ _ (by decide +kernel) (by decide +kernel)
    _ = _ := (line 5 5823 729 j 44225 177147 (by decide +kernel) (by decide +kernel)).symm
  have left := (OneFamilyChainEndToEnd.label_iterate inv 11 B).trans (iff_of_eq (congrArg P lo))
  have right := ((OneFamilyChainEndToEnd.label_iterate inv 19 (9*B-1)).trans
      (iff_of_eq (congrArg P hi))).trans (OneFamilyChainEndToEnd.label_iterate inv 5 x).symm
  change (P B ↔ P (9*B-1)) ↔ (P x ↔ P (8*x+7))
  rw [left,right]
  exact iff_comm

#print axioms interval
#print axioms goals_iff
#print axioms physical
end CollatzConjecture.Row314EightPlusSevenCriterion
