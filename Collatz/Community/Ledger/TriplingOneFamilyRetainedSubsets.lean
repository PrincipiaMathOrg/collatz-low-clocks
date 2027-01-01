import Collatz.Community.Ledger.TriplingTowerForkRoute

/-! A source-relative comparison list for the physical profile 214.
The displayed examples use only listed comparisons at the original cofactor. -/
namespace CollatzConjecture.TriplingOneFamilyRetainedSubsets
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

def Smaller (P : ℕ → Prop) (n : ℕ) : Prop := ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y)
def Compare (P : ℕ → Prop) (c : ℕ) : Prop := P c ↔ P (9*c-1)

theorem retained_word {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ)
    (x y : Form) (allowed : List Form) (w : String)
    (purchases : ∀ c ∈ allowed, Compare P (value c i))
    (word : follow (fun c => decide (c ∈ allowed)) x (digits w) = some y)
    (order : 0 < y.1 ∧ y.1 < x.1 ∧ y.2 ≤ x.2) : Smaller P (value x i) := by
  have lab := walk_label hp (k:=i) (afford:=fun c => decide (c ∈ allowed))
    (fun c _ _ hc => purchases c (of_decide_eq_true hc)) (digits w) x y word
  obtain ⟨hpos,hlt,hs⟩ := order
  have hmul := Nat.mul_le_mul_right i hs
  refine ⟨value y i,?_,?_,lab⟩ <;> unfold value <;> omega

/-- One fixed reduced use list is chosen for each integer. Whenever any listed
comparison belongs to an excluded class, a zero-purchase witness suffices for
that entire source. Consequently all the exclusions may be used together. -/
theorem simultaneous {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop} {excluded : ℕ → Prop}
    (descent : ∀ n, 1<n → (∀ c, useAt n c → Compare P c) → Smaller P n)
    (zero : ∀ n c, 1<n → useAt n c → excluded c → Smaller P n)
    (n : ℕ) (hn : 1<n)
    (retained : ∀ c, useAt n c → ¬excluded c → Compare P c) : Smaller P n := by
  classical
  by_cases h : ∃ c, useAt n c ∧ excluded c
  · obtain ⟨c,hu,he⟩ := h
    exact zero n c hn hu he
  · apply descent n hn
    exact fun c hu => retained c hu (fun he => h ⟨c,hu,he⟩)

theorem row1256 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (first : Compare P (10187722+9437184*t)) : Smaller P (537243+497664*t) := by
  apply retained_word hp t (537243,497664) (382471,354294) [(10187722,9437184)]
    "OOHODDIIIDIIDDDIDGOHOOHHOOHHHHOOHHHHH"
  · simpa [value] using first
  · decide +kernel
  · decide +kernel

theorem row9021 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (first : Compare P (400167082+301989888*t))
    (second : Compare P (800334154+603979776*t)) : Smaller P (659455+497664*t) := by
  apply retained_word hp t (659455,497664) (469475,354294)
    [(400167082,301989888),(800334154,603979776)]
    "ODDIIDIDDDDDDDIDGOHOOHOOHOHHOOHHHHOOOHHIDIIIDDDIDDIIDDDIDDIIDIRHOHHHOOOOOHOHHOOHHHHHOHHHHI"
  · intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact first
    · exact second
  · decide +kernel
  · decide +kernel

theorem row12068_phase0_mod4 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
    (first : Compare P (32830422922+123834728448*u)) : Smaller P (113994523+429981696*u) := by
  apply retained_word hp u (113994523,429981696) (102710917,387420489) [(32830422922,123834728448)]
    "OOHOODDDDIDDDIDGOHOOHHHHHHHHOHOHHOHHH"
  · simpa [value] using first
  · decide +kernel
  · decide +kernel

theorem row12176_phase10_mod32 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
    (first : Compare P (4193670397834+11888133931008*u)) : Smaller P (14561355547+41278242816*u) := by
  apply retained_word hp u (14561355547,41278242816) (11070014983,31381059609) [(4193670397834,11888133931008)]
    "OOHOODDDDIDDDIDGOHOOHHHHHHHHOHOOHOHOOHHHHH"
  · simpa [value] using first
  · decide +kernel
  · decide +kernel

#print axioms retained_word
#print axioms simultaneous
#print axioms row1256
#print axioms row9021
#print axioms row12068_phase0_mod4
#print axioms row12176_phase10_mod32
end CollatzConjecture.TriplingOneFamilyRetainedSubsets
