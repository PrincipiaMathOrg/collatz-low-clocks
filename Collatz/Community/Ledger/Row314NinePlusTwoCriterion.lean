import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

namespace CollatzConjecture.Row314NinePlusTwoCriterion

private theorem evenStep (k : ℕ) : shortcutStep (2*k) = k := by
  simp only [shortcutStep,Nat.even_iff]
  split <;> omega

private theorem oddStep (k : ℕ) : shortcutStep (2*k+1) = 3*k+2 := by
  simp only [shortcutStep,Nat.even_iff]
  split <;> omega

/-- A finite physical interval follows from one-way comparisons up to two thirds
of its upper endpoint. The predicate is arbitrary and the starting label is explicit. -/
theorem interval {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (one : P 1) (N : ℕ)
    (step : ∀ x, 0<x → 3*x ≤ 2*N → P x → P (9*x+2)) :
    ∀ n, 0<n → n≤N → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos small
    by_cases base : n=1
    · simpa only [base] using one
    by_cases ev : n%2=0
    · have e : shortcutStep n = n/2 := by
        have copy := evenStep (n/2)
        rwa [show 2*(n/2)=n by omega] at copy
      exact (inv n).mpr (e ▸ ih (n/2) (by omega) (by omega) (by omega))
    let k := n/6
    by_cases first : n%3=1
    · have input : n=2*(3*k)+1 := by dsimp [k]; omega
      have e : shortcutStep n=9*k+2 := by rw [input,oddStep]; omega
      apply (inv n).mpr
      rw [e]
      exact step k (by dsimp [k]; omega) (by dsimp [k]; omega)
        (ih k (by dsimp [k]; omega) (by dsimp [k]; omega) (by dsimp [k]; omega))
    by_cases middle : n%3=0
    · have input : n=2*(3*k+1)+1 := by dsimp [k]; omega
      have e : shortcutStep n=9*k+5 := by rw [input,oddStep]; omega
      have px : P (4*k+2) := ih (4*k+2) (by dsimp [k]; omega) (by omega)
        (by dsimp [k]; omega)
      have paid := step (4*k+2) (by omega) (by dsimp [k]; omega) px
      rw [show 9*(4*k+2)+2=2*(2*(9*k+5)) by omega] at paid
      have left := (inv _).mp paid
      rw [evenStep] at left
      have right := (inv _).mp left
      rw [evenStep] at right
      exact (inv n).mpr (e ▸ right)
    · have e : shortcutStep (4*k+3)=n := by
        rw [show 4*k+3=2*(2*k+1)+1 by omega,oddStep]
        dsimp [k]
        omega
      rw [←e]
      exact (inv _).mp (ih (4*k+3) (by dsimp [k]; omega) (by omega)
        (by dsimp [k]; omega))

/-- This form allows the same fixed external hypothesis to supply every
comparison, even when the invariant predicate is false at 1. -/
theorem interval_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (N : ℕ) (step : ∀ x, 0<x → 3*x ≤ 2*N → (P x ↔ P (9*x+2)))
    {n : ℕ} (pos : 0<n) (small : n≤N) : P n ↔ P 1 := by
  constructor
  · intro pn
    by_contra no
    exact (interval (P := fun y => ¬ P y) (fun y => not_congr (inv y)) no N
      (fun x hx hN => (not_congr (step x hx hN)).mp) n pos small) pn
  · intro one
    exact interval inv one N (fun x hx hN => (step x hx hN).mp) n pos small

/-- Any failed lower ray-29 buyer forces a one-way failure at a bounded
physical index. This uses the actual ordinary 17/21 contact. -/
theorem from_ray_failure {t : ℕ} (bad : ¬ ReachesOne (Row314Ray29Ordinary.ray29 t)) :
    ∃ x, 0<x ∧ 3*x ≤ 2*Row314Ray29FiniteCut.small t ∧
      ReachesOne x ∧ ¬ ReachesOne (9*x+2) := by
  by_contra none
  push Not at none
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  have good := interval inv ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)
    (Row314Ray29FiniteCut.small t) none (Row314Ray29FiniteCut.small t)
    (by unfold Row314Ray29FiniteCut.small; omega) (by omega)
  have reached := (OneFamilyChainEndToEnd.label_iterate inv 21 _).mp good
  rw [Row314Ray29FiniteCut.contact] at reached
  exact bad ((OneFamilyChainEndToEnd.label_iterate inv 17 _).mpr reached)

/-- One unguarded, one-way representative is sufficient for both original goals. -/
theorem goals_iff :
    Row314RayFirstFailureCriteria.Goals ↔
      ∀ x, 0<x → ReachesOne x → ReachesOne (9*x+2) := by
  rw [Row314RayFirstFailureCriteria.goals_iff]
  constructor
  · exact fun all x _ _ => all _ (by omega)
  · intro step n pos
    exact interval OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
      ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩) n (fun x hx _ => step x hx)
      n pos (by omega)

/-- A pair of five-step words puts the two negative phases on this representative. -/
theorem five (n : ℕ) :
    shortcutStep^[5] (30+32*n) = 80+81*n ∧
    shortcutStep^[5] (9*(30+32*n)+2) = 26+27*n := by
  have lo : 30+32*n=30+2^5*n := by omega
  rw [lo,show 9*(30+2^5*n)+2=272+2^5*(9*n) by omega,shortcutIterate_add_pow,
    shortcutIterate_add_pow]
  have a : shortcutStep^[5] 30 = 80 := by decide +kernel
  have b : shortcutStep^[5] 272 = 26 := by decide +kernel
  have c : shortcutSlope 5 30 = 81 := by decide +kernel
  have d : shortcutSlope 5 272 = 3 := by decide +kernel
  rw [a,b,c,d]
  exact ⟨rfl,by omega⟩

#print axioms interval
#print axioms interval_iff
#print axioms from_ray_failure
#print axioms goals_iff
#print axioms five
end CollatzConjecture.Row314NinePlusTwoCriterion
