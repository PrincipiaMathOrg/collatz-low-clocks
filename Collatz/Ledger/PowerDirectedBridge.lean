import Collatz.Ledger.PowerDirectedPrice

/-!
# Cutting at the largest new trit step

In a derivation using a newly allowed x several times, keep the
part before its first use and the part after its last use. The
two parts are strictly cheaper. Repeating the construction is
well-founded on the cost of the ordered pair.
-/
namespace CollatzConjecture.PowerDirectedPrice
open PowerTritFirst (Gap Prior)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open PowerTradedRank (rank)
set_option maxHeartbeats 3700000
set_option maxRecDepth 65000
variable {d b a k x y c : ℕ} {P : ℕ → Prop}

theorem cut (w : Reach d b a (k+1) y) :
    Reach d b a k y ∨
    ((k+1)%2=1 ∧ Reach d b a k (9*(k+1)) ∧ Reach d b (27*(k+1)) k y) := by
  induction w with
  | one => exact .inl .one
  | seed => exact .inl .seed
  | hop _ ih => exact ih.imp Reach.hop (fun h => ⟨h.1,h.2.1,.hop h.2.2⟩)
  | back _ ih => exact ih.imp Reach.back (fun h => ⟨h.1,h.2.1,.back h.2.2⟩)
  | left f _ ih => exact ih.imp (Reach.left f) (fun h => ⟨h.1,h.2.1,.left f h.2.2⟩)
  | right f _ ih => exact ih.imp (Reach.right f) (fun h => ⟨h.1,h.2.1,.right f h.2.2⟩)
  | @trit t o e _ ih =>
    by_cases lt : t ≤ k
    · exact ih.imp (Reach.trit o lt) (fun h => ⟨h.1,h.2.1,.trit o lt h.2.2⟩)
    have r : t=k+1 := by omega
    subst t
    exact .inr ⟨o,ih.elim id (fun h => h.2.1),.seed⟩

structure Bridge (d b a y x : ℕ) : Prop where
  odd : x%2=1
  at_cost : cost d b a y=x
  head : cost d b a (9*x) < x
  tail : cost d b (27*x) y < x
  missing : cost d b a (27*x)=x

theorem bridge (p : 0<y) (e : cost d b a y=x) (t : 0<x) : Bridge d b a y x := by
  obtain ⟨k,rfl⟩:∃ k, x=k+1 := ⟨x-1,by omega⟩
  have w:=purchase d b a p
  rw [e] at w
  rcases cut w with v|⟨o,h,r⟩
  · have f:=minimal v
    omega
  have l:=minimal h
  have j:=minimal r
  refine ⟨o,e,by omega,by omega,le_antisymm ?_ ?_⟩
  · exact minimal (.trit o le_rfl (h.mono (by omega)))
  have s:=triangle d b a (by omega : 0<27*(k+1)) p
  omega

theorem Bridge.gap (h : Bridge d b a y x) :
    Gap (Reach d b a (x-1)) x ∧ Prior (Reach d b a (x-1)) x := by
  have o:=h.odd
  have t:=h.head
  have r:=h.missing
  exact ⟨⟨o,(cost_iff (by omega)).mp (by omega),fun z => by have := minimal z;omega⟩,
    fun _ g b => .trit b (by omega)⟩

theorem Bridge.out (h : Bridge d b a y x) : ¬Reach d b a (x-1) y := by
  intro w
  have t:=h.at_cost
  have o:=h.odd
  have l:=minimal w
  omega

theorem Bridge.before (h : Bridge d b a y x) (p : 0<y) :
    Reach d b a (x-1) (9*x) ∧ Reach d b (27*x) (x-1) y :=
  ⟨h.gap.1.2.1,(cost_iff p).mp (Nat.le_sub_one_of_lt h.tail)⟩

theorem Bridge.no_alternative (h : Bridge d b a y x) (p : 0<y) :
    ¬Reach d b (9*x) (x-1) (27*x) := by
  intro v
  obtain ⟨a₁,a₂⟩:=h.before p
  exact h.out ((a₁.trans v).trans a₂)

theorem Bridge.reduce (h : Bridge d b a y x) (p : 0<y) (g : Closed d b (x-1) P)
    (s : P a) (t : P (9*x) → P (27*x)) : P y := by
  obtain ⟨a₁,a₂⟩:=h.before p
  exact a₂.sound g (t (a₁.sound g s))

/-- For every positive cost there are just two smaller subproblems and one trit call. -/
theorem by_cost (d b : ℕ) (F : ℕ → ℕ → Prop)
    (base : ∀ a y, 0<y → Reach d b a 0 y → F a y)
    (step : ∀ a y x, 0<y → Bridge d b a y x → F a (9*x) → F (27*x) y → F a y)
    (a y : ℕ) (p : 0<y) : F a y := by
  suffices ∀ k a y, 0<y → cost d b a y=k → F a y from this _ a y p rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a y z e
    by_cases r : k=0
    · exact base _ _ z ((cost_iff z).mp (by omega))
    have h:=bridge z e (by omega)
    exact step _ _ _ z h (ih _ h.head _ _ (by omega) rfl) (ih _ h.tail _ _ z rfl)

#print axioms cut
#print axioms bridge
#print axioms Bridge.gap
#print axioms Bridge.out
#print axioms Bridge.before
#print axioms Bridge.no_alternative
#print axioms Bridge.reduce
#print axioms by_cost
end CollatzConjecture.PowerDirectedPrice
