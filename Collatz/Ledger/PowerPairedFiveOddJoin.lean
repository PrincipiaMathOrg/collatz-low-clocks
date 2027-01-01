import Collatz.Ledger.PowerPairedFiveOdd

/-!
# An exact blocked join at the odd end of the first panel

The two small panels are paid at their own heights. The last required
pure label is at height n+3, and needs no comparison of that height to m.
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


theorem FirstFive.odd_panel (g : FirstFive s r n) (d : U s) (f : FirstColumn s t k)
    (a : r < toll t ∨ (r=toll t ∧ n≤k))
    (p : s.P (9*(3^n*r)-7)) (b : ¬s.P (9*(3^n*r)-5)) : OddPanel s.P (3^n*r) := by
  have q:=g.row d f a
  have h:=g.floor
  have e:=g.before (n-2) (by omega) (by omega)
  have w:=g.before (n-1) (by omega) (by omega)
  unfold FivePanel at e w
  rw [show 9*(3^(n-2)*r)=3^n*r by
    rw [←mul_assoc,show (9:ℕ)=3^2 by decide,←pow_add,show 2+(n-2)=n by omega]] at e
  rw [show 9*(3^(n-1)*r)=3*(3^n*r) by
    rw [show (9:ℕ)=3*3 by decide,mul_assoc,←mul_assoc _ (3^(n-1)),
      ←pow_succ',show n-1+1=n by omega]] at w
  exact ⟨q.odd,q.div,q.size,q.base,e.2.2,e.2.1,w.2.2,p,b⟩

def OddJoin (s : Data) (X w : ℕ) :=
  Missing s.P w ∧ ¬Earlier s.m s.w s.u s.c w ∧
    (X=2*w+1 ∨ (3*X=8*w+3 ∧ ¬s.P (2*(9*X)-5)))

theorem OddPanel.join (g : OddPanel s.P X) (p : s.P (9*X-1))
    (b : s.P (27*X-1)) : ∃ w, OddJoin s X w := by
  have stop (w : ℕ) (h : Missing s.P w) : ¬Earlier s.m s.w s.u s.c w :=
    fun t₀ => h.middle (.join h.odd t₀ h.start h.last)
  rcases g.shape inv p b with h|⟨h,z⟩
  · have a:=g.first inv (v:=X/2) (by omega) (by omega)
    exact ⟨_,a,stop _ a,.inl (by omega)⟩
  have a:=g.third_fold inv (v:=X/8) (by omega) (by omega) p
  exact ⟨_,a,stop _ a,.inr ⟨by omega,z⟩⟩

theorem FirstFive.odd_join (g : FirstFive s r n) (d : U s) (f : FirstColumn s t k)
    (a : r < toll t ∨ (r=toll t ∧ n+3≤k))
    (p : s.P (9*(3^n*r)-7)) (b : ¬s.P (9*(3^n*r)-5)) :
    ∃ w, OddJoin s (3^n*r) w := by
  have o:=g.odd
  have j:=g.odd_panel d f (by omega) p b
  apply j.join
  · rw [show 9*(3^n*r)=3^(n+2)*r by ring]
    exact f.line d (by omega) (by omega) (by omega)
  rw [show 27*(3^n*r)=3^(n+3)*r by ring]
  exact f.line d (by omega) (by omega) (by omega)

theorem FirstFive.split_join (g : FirstFive s r n) (d : U s) (f : FirstColumn s t k)
    (a : r < toll t ∨ (r=toll t ∧ n+3≤k)) :
    ¬s.P (4*(3^n*r)-5) ∨ ¬s.P (6*(3^n*r)-5) ∨ ∃ w, OddJoin s (3^n*r) w := by
  have j:=g.row d f (by omega)
  have z:=j.size
  by_cases p : s.P (4*(3^n*r)-5)
  · by_cases q₀ : s.P (6*(3^n*r)-5)
    · have l:=(seven_clock d.frame.inv (by omega : 3≤3^n*r)).mp q₀
      exact .inr (.inr (g.odd_join d f a l
        (fun b => j.bad ⟨(ten_clock d.frame.inv (by omega)).mp p,l,b⟩)))
    exact .inr (.inl q₀)
  exact .inl p

#print axioms FirstFive.odd_panel
#print axioms OddPanel.join
#print axioms FirstFive.odd_join
#print axioms FirstFive.split_join
end CollatzConjecture.PowerPairedPropagation
