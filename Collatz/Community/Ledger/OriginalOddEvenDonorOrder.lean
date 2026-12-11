import Collatz.Community.Ledger.OriginalOddEvenDonorMinimum

/-! # The order of ordinary odd-block donors on a common lift

At a positive center `b`, the inverse slope of a route from `v` is
`(v+1-(2/3)^n)/b`. The integral source orders these slopes first.
For equal sources the number of initial odd steps orders them.
-/
namespace CollatzConjecture.OriginalOddEvenDonorOrder

open OriginalPositiveCenterTwoBlock (word)
open OriginalPositiveCenterTwoBlockBarrier (block_iff)
open TriplingPhysicalBitHorizonWords (Route)

def slope (n m : ℕ) : ℚ := 2^m*((2:ℚ)/3)^n

private theorem affine {n m c X : ℕ} (path : Route (word n m) c X) :
    (c:ℚ)+1 = slope n m*X+((2:ℚ)/3)^n := by
  obtain ⟨u, _, src, tgt⟩ := block_iff.mp path
  have source : (c:ℚ)+1 = 2^n*(u:ℚ) := by exact_mod_cast src
  have target : (3:ℚ)^n*u = 2^m*(X:ℚ)+1 := by exact_mod_cast tgt
  calc
    _ = ((2:ℚ)/3)^n*((3:ℚ)^n*u) := by
      rw [← mul_assoc, ← mul_pow, show (2:ℚ)/3*3 = 2 by norm_num]
      exact source
    _ = _ := by rw [target]; unfold slope; ring

theorem center_slope {b v n m : ℕ} (bp : 0<b) (center : Route (word n m) v b) :
    slope n m = ((v:ℚ)+1-((2:ℚ)/3)^n)/b := by
  apply (eq_div_iff (by exact_mod_cast bp.ne' : (b:ℚ) ≠ 0)).mpr
  linarith only [affine center]

private theorem slope_strict {b v₀ v n₀ m₀ n m : ℕ} (bp : 0<b)
    (center₀ : Route (word n₀ m₀) v₀ b) (center : Route (word n m) v b)
    (lex : v₀<v ∨ (v₀=v ∧ n₀<n)) : slope n₀ m₀ < slope n m := by
  rw [center_slope bp center₀, center_slope bp center]
  apply (div_lt_div_iff_of_pos_right (by exact_mod_cast bp : 0<(b:ℚ))).mpr
  rcases lex with less | ⟨equal, fewer⟩
  · have gap : (v₀:ℚ)+1 ≤ v := by exact_mod_cast Nat.succ_le_of_lt less
    have positive : 0<((2:ℚ)/3)^n₀ := by positivity
    have bound : ((2:ℚ)/3)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · rw [equal]
    have drop : ((2:ℚ)/3)^n < ((2:ℚ)/3)^n₀ :=
      pow_right_strictAnti₀ (by norm_num) (by norm_num) fewer
    linarith

/-- The complete slope order at any positive center. -/
theorem slope_order {b v₀ v n₀ m₀ n m : ℕ} (bp : 0<b)
    (center₀ : Route (word n₀ m₀) v₀ b) (center : Route (word n m) v b) :
    slope n₀ m₀ ≤ slope n m ↔ v₀<v ∨ (v₀=v ∧ n₀≤n) := by
  constructor
  · intro cmp
    rcases lt_trichotomy v₀ v with lt | eq | gt
    · exact .inl lt
    · refine .inr ⟨eq, ?_⟩
      by_contra! more
      exact (slope_strict bp center center₀ (.inr ⟨eq.symm,more⟩)).not_ge cmp
    · exact ((slope_strict bp center center₀ (.inl gt)).not_ge cmp).elim
  · rintro (lt | ⟨eq, le⟩)
    · exact (slope_strict bp center₀ center (.inl lt)).le
    · rcases lt_or_eq_of_le le with lt | same
      · exact (slope_strict bp center₀ center (.inr ⟨eq,lt⟩)).le
      · rw [center_slope bp center₀, center_slope bp center, eq, same]

private theorem lift_source {b X v c n m : ℕ}
    (center : Route (word n m) v b) (physical : Route (word n m) c X) :
    (c:ℚ) = (v:ℚ)+slope n m*((X:ℚ)-b) := by
  nlinarith only [affine center, affine physical]

/-- On every common lift at or above the center, the lexicographically
first centered candidate has the smaller or equal physical source. -/
theorem order {b X v₀ v c₀ c n₀ m₀ n m : ℕ} (bp : 0<b) (scope : b≤X)
    (center₀ : Route (word n₀ m₀) v₀ b) (physical₀ : Route (word n₀ m₀) c₀ X)
    (center : Route (word n m) v b) (physical : Route (word n m) c X)
    (lex : v₀<v ∨ (v₀=v ∧ n₀≤n)) : c₀≤c := by
  have base : v₀≤v := lex.elim Nat.le_of_lt (fun e => e.1.le)
  have lower : (v₀:ℚ)≤v := by exact_mod_cast base
  have spread : 0≤(X:ℚ)-b := sub_nonneg.mpr (by exact_mod_cast scope)
  have result : (c₀:ℚ)≤c := calc
    _ = _ := lift_source center₀ physical₀
    _ ≤ _ := add_le_add lower (mul_le_mul_of_nonneg_right ((slope_order bp center₀ center).mpr lex) spread)
    _ = _ := (lift_source center physical).symm
  exact_mod_cast result

/-- Strictly above the center, comparing the physical sources recovers
the entire centered order, including the odd-count tie break. -/
theorem order_iff {b X v₀ v c₀ c n₀ m₀ n m : ℕ} (bp : 0<b) (higher : b<X)
    (center₀ : Route (word n₀ m₀) v₀ b) (physical₀ : Route (word n₀ m₀) c₀ X)
    (center : Route (word n m) v b) (physical : Route (word n m) c X) :
    c₀≤c ↔ v₀<v ∨ (v₀=v ∧ n₀≤n) := by
  constructor
  · intro le
    apply (slope_order bp center₀ center).mp
    by_contra! larger
    have back := (slope_order bp center center₀).mp larger.le
    have base : v≤v₀ := back.elim Nat.le_of_lt (fun e => e.1.le)
    have low : (v:ℚ)≤v₀ := by exact_mod_cast base
    have gap : 0<(X:ℚ)-b := sub_pos.mpr (by exact_mod_cast higher)
    have strict : (c:ℚ)<c₀ := calc
      _ = _ := lift_source center physical
      _ < _ := add_lt_add_of_le_of_lt low (mul_lt_mul_of_pos_right larger gap)
      _ = _ := (lift_source center₀ physical₀).symm
    exact strict.not_ge (by exact_mod_cast le)
  · exact order bp higher.le center₀ physical₀ center physical

/-- Every positive center admits a positive one-block source minimizing
first its value and then its odd count. The empty word bounds its value. -/
theorem optimal {b : ℕ} (bp : 0<b) :
    ∃ v n m, 0<v ∧ v≤b ∧ Route (word n m) v b ∧
      ∀ {u i j}, 0 < u → Route (word i j) u b → v < u ∨ (v = u ∧ n ≤ i) := by
  classical
  let eligible (v : ℕ) := 0<v ∧ ∃ n m, Route (word n m) v b
  have self : eligible b := ⟨bp,0,0,rfl⟩
  have existsV : ∃ v, eligible v := ⟨b,self⟩
  let v := Nat.find existsV
  have winner : eligible v := Nat.find_spec existsV
  have existsN : ∃ n m, Route (word n m) v b := winner.2
  let n := Nat.find existsN
  obtain ⟨m, path⟩ := Nat.find_spec existsN
  refine ⟨v,n,m,winner.1,Nat.find_min' existsV self,path,?_⟩
  intro u i j pos other
  have first : v≤u := Nat.find_min' existsV ⟨pos,i,j,other⟩
  rcases lt_or_eq_of_le first with lt | eq
  · exact .inl lt
  · subst u
    exact .inr ⟨rfl,Nat.find_min' existsN ⟨j,other⟩⟩

#print axioms center_slope
#print axioms slope_order
#print axioms order
#print axioms order_iff
#print axioms optimal
end CollatzConjecture.OriginalOddEvenDonorOrder
