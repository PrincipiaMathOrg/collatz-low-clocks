import Collatz.Community.Ledger.Row314MarkedIssuerSparseCut

namespace CollatzConjecture.Row314BoardB18EqualPhysical

open private segment labels from Collatz.Community.Ledger.Row314MarkedIssuerSparseCut

theorem upper2143 (t : ℕ) :
    shortcutStep^[7] (9*(541234+1119744*t)-1) = shortcutStep (684999+1417176*t) := by
  rw [show 9*(541234+1119744*t)-1=4871105+10077696*t by omega]
  have a := segment 7 4871105 10077696 78732 1027499 2125764 t (by decide) (by decide) (by decide)
  have b := segment 1 684999 1417176 708588 1027499 2125764 t (by decide) (by decide) (by decide)
  simpa only [Function.iterate_one] using a.trans b.symm

theorem lower2526 (t : ℕ) :
    shortcutStep^[3] (21597490+35831808*t) = 8099059+13436928*t :=
  segment 3 21597490 35831808 4478976 8099059 13436928 t (by decide) (by decide) (by decide)

theorem upper2526 (t : ℕ) :
    shortcutStep^[13] (9*(21597490+35831808*t)-1) = 5765834+9565938*t := by
  rw [show 9*(21597490+35831808*t)-1=194377409+322486272*t by omega]
  exact segment 13 194377409 322486272 39366 5765834 9565938 t (by decide) (by decide) (by decide)

theorem rooted2143 (t : ℕ)
    (funded : ∀ n : ℕ, 0<n → 196609*n≤189174935314+391378894848*t → ReachesOne n) :
    ReachesOne (541234+1119744*t) ∧ ReachesOne (9*(541234+1119744*t)-1) := by
  refine ⟨funded _ (by omega) (by omega), (labels 7 _).mpr ?_⟩
  rw [upper2143]
  exact (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant _).mp
    (funded _ (by omega) (by omega))

theorem rooted2526 (t : ℕ)
    (funded : ∀ n : ℕ, 0<n → 196609*n≤1791382286098+2972033482752*t → ReachesOne n) :
    ReachesOne (21597490+35831808*t) ∧ ReachesOne (9*(21597490+35831808*t)-1) := by
  constructor
  · apply (labels 3 _).mpr
    rw [lower2526]
    apply funded <;> omega
  · apply (labels 13 _).mpr
    rw [upper2526]
    apply funded <;> omega

#print axioms rooted2143
#print axioms rooted2526
end CollatzConjecture.Row314BoardB18EqualPhysical
