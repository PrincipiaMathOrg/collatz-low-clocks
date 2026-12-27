import Collatz.Ledger.PowerPairedFiveReturn

/-!
# Strict growth at the actual failures in all three panel positions
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}


theorem FirstFive.rung (g : FirstFive s r n) (d : U s) (f : FirstColumn s t k)
    (a₀ : r < toll t ∨ (r=toll t ∧ n≤ k)) (o : 0< v) (l : 0< h)
    (e : 2^h*v+1=3^n*r) (m : 2*i≤ h)
    (b₀ : ¬s.P (3*(3^i*v)) ∨ ¬s.P (6*(3^i*v)+1)) :
    toll t≤ weight (3^i*v) ∧ r< weight (3^i*v) := by
  have p : 0< 3^i*v:=by positivity
  obtain ⟨_,j,w⟩:=weight_spec (3^i*v)
  have y : 6*(3^i*v)+1+1=2^(j+1)*weight (3^i*v) := by
    rw [pow_succ',mul_assoc,←w]
    omega
  have small : toll t≤ weight (3^i*v) := by
    rcases b₀ with b|b
    · exact f.toLowest.twos d (by omega) b w
    exact f.toLowest.twos d (by omega) b y
  refine ⟨small,lt_of_le_of_ne (by omega) ?_⟩
  intro eq
  have t₀ : r=toll t := by omega
  rw [←eq] at w y
  have c : n≤ j := by
    rw [t₀] at w y
    rcases b₀ with b|b
    · have := f.first _ j (by omega) b w
      omega
    have := f.first _ (j+1) (by omega) b y
    omega
  have hi:=g.floor
  have pr:=g.odd
  exact FiveDifference.no_return (by omega) c o (by omega) l m e
    (by rw [pow_succ',mul_assoc];exact w)

theorem FirstFive.strict_fold (g : FirstFive s r n) (d : U s) (f : FirstColumn s t k)
    (a₀ : r < toll t ∨ (r=toll t ∧ n≤ k)) (o : 0< v) (l : 0< h)
    (e : 2^h*v+1=3^n*r) (c : j≤ h) (z₀ : FiveFold s v j (toll t)) :
    r< weight (3^(j/2)*v) ∧ ∃ i a, i≤ j/2 ∧ Break s a ∧
      (a=3^i*v ∨ (i=j/2 ∧ a=4*(3^i*v)+1)) ∧
      weight a=weight (3^i*v) ∧ r< weight a ∧ 2*weight a≤ 3*(3^(j/2)*v)+1 := by
  have fin : r< weight (3^(j/2)*v) := by
    apply (g.rung d f a₀ o l e (i:=j/2) (by omega) ?_).2
    rcases z₀.high with ⟨_,b⟩|⟨_,b⟩
    · exact .inr b
    exact .inl b
  obtain ⟨i,a,b,p,m,w,_,cap⟩:=z₀.trit
  refine ⟨fin,i,a,b,p,m,w,?_,cap⟩
  rw [w]
  rcases m with rfl|⟨rfl,_⟩
  · exact (g.rung d f a₀ o l e (by omega) (.inl p.high)).2
  exact fin

theorem FirstFive.raised_trit (g : FirstFive s r n) (d : U s) (f : FirstColumn s t k)
    (a₀ : r < toll t ∨ (r=toll t ∧ n≤ k))
    (o : v%2=1) (e : 3^n*r-1=2^h*v) :
    ∃ a, Break s a ∧ ¬Grant s a ∧ toll t≤ weight a ∧ r< weight a ∧
      (weight a=v ∨ ∃ i, 2*i≤ h ∧ weight a=weight (3^i*v) ∧
        (a=3^i*v ∨ a=4*(3^i*v)+1)) := by
  have w:=g.row d f a₀
  have bits:=w.odd
  have size:=w.size
  have p : 0< h := by
    by_contra! z
    rw [show h=0 by omega,pow_zero,one_mul] at e
    omega
  have u : 2^h*v+1=3^n*r := by omega
  have last (j : ℕ) (c : j≤ h) (z : FiveFold s v j (toll t)) :
      ∃ a, Break s a ∧ ¬Grant s a ∧ toll t≤ weight a ∧ r< weight a ∧
        (weight a=v ∨ ∃ i, 2*i≤ h ∧ weight a=weight (3^i*v) ∧
          (a=3^i*v ∨ a=4*(3^i*v)+1)) := by
    obtain ⟨_,i,a,b,t₀,m,l,lt,_⟩:=g.strict_fold d f a₀ (by omega) p u c z
    exact ⟨a,t₀,t₀.block d,f.toLowest.bound d t₀,lt,.inr
      ⟨i,by omega,l,m.imp_right And.right⟩⟩
  rcases w.prices d f.toLowest o e with y|y|y
  · obtain ⟨a,b,c⟩:=y.blocked
    have ph:=g.floor
    have eq : r≠v := fun h₀ =>
      FiveDifference.lower (a:=h) (b:=n) (r:=r) (n:=1) (by omega) (.inl rfl)
        (by rw [←u,←h₀])
    have r₀:=y.price
    exact ⟨a,b,b.block d,f.toLowest.bound d b,by omega,.inl c⟩
  · exact last _ le_rfl y
  exact last _ (by omega : h-1≤ h) y

#print axioms FirstFive.rung
#print axioms FirstFive.strict_fold
#print axioms FirstFive.raised_trit
end CollatzConjecture.PowerPairedPropagation
