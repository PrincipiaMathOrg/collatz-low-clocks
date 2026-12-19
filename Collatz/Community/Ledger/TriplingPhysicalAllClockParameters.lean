import Collatz.Community.Ledger.TriplingPhysicalUnboundedExcursion
import Collatz.Community.Ledger.TriplingPhysicalExcursionCard

namespace CollatzConjecture.TriplingPhysicalAllClockParameters
open Function Finset TriplingPhysicalUnboundedExcursion

def parent (k : ℕ) := 10+144*k

def endpoint (a k : ℕ) := a*parent k-1

def Pays (strict : Bool) (a k : ℕ) : Prop :=
  ∃ y m : ℕ, 0 < y ∧ Price strict (parent k) y ∧ shortcutStep^[m] y=endpoint a k

def PaysShort (strict : Bool) (a k : ℕ) : Prop :=
  ∃ y m : ℕ, 0 < y ∧ Price strict (parent k) y ∧ m ≤ (parent k).log2+1 ∧
    shortcutStep^[m] y=endpoint a k

noncomputable def exceptional (strict : Bool) (a X : ℕ) : Finset ℕ := by
  classical exact (Ico X (2*X)).filter fun k => Pays strict a k ∧ ¬PaysShort strict a k

noncomputable def slowInputs (X : ℕ) : Finset ℕ := by
  classical exact (range (3000*X+1)).filter fun x => Slow X X.log2 x

theorem mem_slow {X x : ℕ} (h : Slow X X.log2 x) : x ∈ slowInputs X := by
  classical
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.1),h⟩

/-- Both original upper operands; the arbitrary-time surplus is charged
to at most (floor(log2 X)+1) times the same finite slow set. -/
theorem original_unbounded_card (strict : Bool) (a X : ℕ) (aa : a=6 ∨ a=9) (large : K ≤ X) :
    (exceptional strict a X).card ≤ (X.log2+1)*(slowInputs X).card := by
  classical
  have injective : Function.Injective (endpoint a) := by
    intro k l eqn
    rcases aa with rfl|rfl <;> unfold endpoint parent at eqn <;> omega
  apply TriplingPhysicalExcursionCard.parameter_card (endpoint a) injective
    (fun z m => shortcutStep^[m] z) (firstDrop shortcutStep)
  intro k hk
  obtain ⟨range,mixed⟩ := Finset.mem_filter.mp hk
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp range
  obtain ⟨⟨y,L,_yp,paid,walk⟩,no⟩ := mixed
  have bp : X ≤ parent k := by unfold parent;omega
  have low : 144*X ≤ parent k := by unfold parent;omega
  have high : parent k ≤ 298*X := by unfold parent K at *;omega
  have cap : endpoint a k ≤ 3000*X := by
    rcases aa with rfl|rfl <;> unfold endpoint <;> omega
  have noPrice : ¬Price strict (parent k) (endpoint a k) := by
    rcases aa with rfl|rfl <;> cases strict <;> simp [Price,endpoint,parent,K] <;> omega
  have horizon : X.log2 ≤ (parent k).log2+1 := by
    simp only [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right bp).trans (Nat.le_succ _)
  obtain ⟨z,m,sz,_,_,hit,sl|window⟩ :=
    all_clock_bridge large low high cap noPrice horizon paid walk
      (fun n j np price time h => no ⟨n,j,np,price,time,h⟩)
  · exact Or.inl (mem_slow sl)
  · exact Or.inr ⟨z,mem_slow sz,m,hit,window⟩

#print axioms original_unbounded_card
end CollatzConjecture.TriplingPhysicalAllClockParameters
