import Collatz.Ledger.PowerPairedFoldEscape

/-!
# A child different from the caller at arbitrary binary fold height

If a failed trit can occur again on its own ladder, the earlier cut
P(9a) enables a new start two rungs later. Multiples of three also
have a four-step mate, on the same upper trajectory.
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

set_option maxHeartbeats 1700000
set_option maxRecDepth 11000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


open PowerPairedGaps (Price Affordable Arrives Common)
open PowerCofactorJoins (C right second_iff)
open PowerTradedPrice (factor)
open PowerPairedControls (Fwd)

variable {p n c : ℕ}


inductive Child : ℕ → ℕ → Prop where
  | ladder {v l u i : ℕ} (o : u%2=1) (e : v=4^l*u ∨ v=2*4^l*u) (j₀ : i≤l) : Child v (3^i*u)
  | lift {v l u : ℕ} (o : u%2=1) (e : v=4^l*u) : Child v (4*(3^l*u)+1)
  | meet {v x : ℕ} (e : Common (3*x) (6*v+1)) : Child v x

theorem two_folds (f : Loss s.P (4^2*t)) (p : s.P (9*t)) :
    Loss s.P (9*t) := by
  have j₀:=f.pos
  have b₀:=f.high
  rw [iterate (P:=s.P) inv (2*2),fold] at b₀
  exact ⟨by omega,p,b₀⟩

theorem skip_two (f : Loss s.P v) (o : a%2=1) (p : s.P (9*a))
    (w₀ : v=4^2*t) (e : t=4^l*a ∨ t=2*4^l*a) :
    ∃ x, Break s x ∧ a<x ∧ Child v x := by
  have j₀ : 9*t=4^l*(9*a) ∨ 9*t=2*4^l*(9*a) := by
    rcases e with h₀|h₀
    · left; rw [h₀];ring
    right; rw [h₀];ring
  have i₀ : Inv s.P:=inv
  have b₀ : s.P (9*t) := by
    rcases j₀ with h₀|h₀
    · rwa [h₀,show 4^l=2^(2*l) by rw [pow_mul];rfl,zero_line i₀]
    rwa [h₀,mul_assoc,halves i₀,show 4^l=2^(2*l) by rw [pow_mul];rfl,zero_line i₀]
  have g:=two_folds (s:=s) (t:=t) (by rwa [← w₀]) b₀
  have r₀ : v=4^(l+2)*a ∨ v=2*4^(l+2)*a := by
    rcases e with h₀|h₀
    · left;rw [w₀,h₀];ring
    right;rw [w₀,h₀];ring
  rcases g.force (by omega : 9*a%2=1) j₀ with ⟨i,h,b⟩|⟨h,_,b⟩
  · have l₀:=Nat.le_mul_of_pos_left (9*a) (show 0<3^i by positivity)
    refine ⟨_,b,by omega,?_⟩
    rw [show 3^i*(9*a)=3^(i+2)*a by ring]
    exact .ladder o r₀ (by omega)
  have l₀:=Nat.le_mul_of_pos_left (9*a) (show 0<3^l by positivity)
  refine ⟨_,b,by omega,?_⟩
  rw [show 3^l*(9*a)=3^(l+2)*a by ring]
  have z₀ : t=4^l*a:=by rw [mul_left_comm] at h;omega
  exact .lift o (by rw [w₀,z₀];ring)

theorem Restart.skip (f : Restart s a v) (g : Break s a)
    (e : v=4^l*a ∨ v=2*4^l*a) (p : s.P (9*a)) :
    ∃ x, Break s x ∧ a<x ∧ Child v x := by
  have l₀ : 2≤l:=by
    have r₀:=f.avoid g
    by_contra! h₀
    interval_cases l <;> norm_num at e <;> omega
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l₀
  rcases e with h₀|h₀
  · exact skip_two (l:=j) (t:=4^j*a) f.loss g.odd p (by rw [h₀];ring) (.inl rfl)
  exact skip_two (l:=j) (t:=2*4^j*a) f.loss g.odd p (by rw [h₀];ring) (.inr rfl)

/-- The only extra payment used at a unit is two triplings away,
    and only if the direct candidate is exactly the caller. -/
theorem Restart.child (f : Restart s a v) (g : Break s a)
    (p : 3∣a ∨ s.P (9*a)) :
    ∃ x, Break s x ∧ a≠x ∧ Child v x := by
  obtain ⟨l,u,o,e⟩:=norm f.loss.pos
  rcases f.loss.force o e with ⟨i,h,b⟩|⟨e₀,r₀,b⟩
  · by_cases z₀ : a=3^i*u
    · by_cases c₀ : 3∣a
      · obtain ⟨r,p₀⟩:=c₀
        obtain ⟨d₀,x,w₀⟩:=f.mate g p₀
        exact ⟨_,x,d₀.ne,.meet w₀⟩
      have q : i=0:=by
        cases i with
        | zero => rfl
        | succ j =>
          rw [pow_succ',mul_assoc] at z₀
          exact False.elim (c₀ ⟨_,z₀⟩)
      rw [q,pow_zero,one_mul] at z₀
      obtain ⟨x,c,d₀,k₀⟩:=f.skip g (l:=l) (by rwa [z₀]) (p.resolve_left c₀)
      exact ⟨x,c,d₀.ne,k₀⟩
    exact ⟨_,b,z₀,.ladder o e h⟩
  exact ⟨_,b,f.not_lift r₀,.lift o e₀⟩

theorem Restart.first_child (f : Restart s a v) (d : U s) (e : s.m=3*a) :
    ∃ x, Break s x ∧ a<x ∧ Child v x := by
  have p:=(PowerTriplingBand.at_first d.frame.inv d.frame.first).paid
  rw [show 3*s.m=9*a by omega] at p
  obtain ⟨x,c,b₀,h₀⟩:=f.child (at_minimum d e).1 (.inr p)
  have q:=(c.cost d).1
  exact ⟨x,c,by omega,h₀⟩

#print axioms two_folds
#print axioms skip_two
#print axioms Restart.skip
#print axioms Restart.child
#print axioms Restart.first_child
end CollatzConjecture.PowerPairedPropagation
