import Collatz.Ledger.HLScopeDenseGate

/-!
# A ternary column subshift with frequent changes in both directions

A column g is g odd departures followed by one even departure.
The permitted one-sided infinite strings over 1,2,3 avoid 11, 12
and 1321. There is no condition on the first symbol or on the
number or spacing of the permitted changes.
-/

namespace CollatzConjecture.HLScopeDense

open Function HLScopeScore

variable {g X : Stream} {x y z w d : ℕ}

/-- The cleared input identity for g ones and one zero. -/
def Column (g x y : ℕ) : Prop := 2^(g+1)*y+2^g=3^g*(x+1)

structure Subshift (g : Stream) : Prop where
  digit : ∀ i, g i=1 ∨ g i=2 ∨ g i=3
  follower : ∀ i, g i=1 → g (i+1)=3
  separate : ∀ i, g i=1 → g (i+1)=3 → g (i+2)=2 → g (i+3)≠1

def chart (d : ℕ) := if d=1 then 10 else if d=2 then 0 else 4

theorem two (u : Column 2 x y) (v : d=1 ∨ d=2 ∨ d=3) :
    Path 4 (chart 2) 4 (chart d) x y := by
  have eq : 2^3*y=3^2*x+5 := by norm_num [Column] at u ⊢; omega
  rcases v with rfl|rfl|rfl
  · exact Path.step Gate.twoOne eq
  · exact Path.step Gate.twoTwo eq
  · exact Path.step Gate.twoThree eq

theorem three (u : Column 3 x y) (v : d=1 ∨ d=2 ∨ d=3) :
    Path 4 (chart 3) 4 (chart d) x y := by
  have eq : 2^4*y=3^3*x+19 := by norm_num [Column] at u ⊢; omega
  rcases v with rfl|rfl|rfl
  · exact Path.step Gate.threeOne eq
  · exact Path.step Gate.threeTwo eq
  · exact Path.step Gate.threeThree eq

theorem pair (u : Column 1 x y) (v : Column 3 y z) (h : d=1 ∨ d=3) :
    Path 4 (chart 1) 4 (chart d) x z := by
  have eq : 2^6*z=3^4*x+103 := by norm_num [Column] at u v ⊢; omega
  rcases h with rfl|rfl
  · exact Path.step Gate.pairOne eq
  · exact Path.step Gate.pairThree eq

theorem triple (u : Column 1 x y) (v : Column 3 y z) (t : Column 2 z w)
    (h : d=2 ∨ d=3) : Path 4 (chart 1) 4 (chart d) x w := by
  have eq : 2^9*w=3^6*x+1247 := by norm_num [Column] at u v t ⊢; omega
  rcases h with rfl|rfl
  · exact Path.step Gate.tripleTwo eq
  · exact Path.step Gate.tripleThree eq

theorem Subshift.advance (s : Subshift g)
    (row : ∀ i, Column (g i) (X i) (X (i+1))) (i : ℕ) :
    ∃ j, i < j ∧ j ≤ i + 3 ∧ Path 4 (chart (g i)) 4 (chart (g j)) (X i) (X j) := by
  have u := row i
  rcases s.digit i with h|h|h
  · have h' := s.follower i h
    have v := row (i+1)
    rw [h] at u ⊢
    rw [h'] at v
    by_cases r : g (i+2)=2
    · have t := row (i+2)
      rw [r] at t
      refine ⟨i+3,by omega,le_rfl,triple u v t ?_⟩
      exact (s.digit _).resolve_left (s.separate i h h' r)
    refine ⟨i+2,by omega,by omega,pair u v ?_⟩
    have := s.digit (i+2)
    omega
  · rw [h] at u ⊢
    exact ⟨i+1,by omega,by omega,two u (s.digit _)⟩
  · rw [h] at u ⊢
    exact ⟨i+1,by omega,by omega,three u (s.digit _)⟩

theorem Subshift.descent (s : Subshift g)
    (row : ∀ i, Column (g i) (X i) (X (i+1))) (u : HasUnboundedOrbit (X 0)) :
    Paid (X 0) := by
  choose next hn using s.advance row
  let F (i : ℕ) := next^[i] 0
  have path (i : ℕ) :
      Path 4 (chart (g (F i))) 4 (chart (g (F (i+1)))) (X (F i)) (X (F (i+1))) := by
    rw [show F (i+1)=next (F i) from iterate_succ_apply' next i 0]
    exact (hn _).2.2
  exact Path.descent (X:=fun i => X (F i)) (C:=fun i => chart (g (F i))) u path

theorem Subshift.exclude (s : Subshift g)
    (row : ∀ i, Column (g i) (X i) (X (i+1))) : ¬ Least (X 0) :=
  fun p => (s.descent row p.escapes).exclude p

#print axioms two
#print axioms three
#print axioms pair
#print axioms triple
#print axioms Subshift.advance
#print axioms Subshift.descent
#print axioms Subshift.exclude

end CollatzConjecture.HLScopeDense
