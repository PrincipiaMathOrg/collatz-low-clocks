import Collatz.Community.Ledger.OneFamilyReductionCore

/-! Zero-cofactor ordinary descent for the concrete one-family source rule.
This module depends only on the accepted one-family checker Core.

All numeric computation uses our own explicitly defined ordinary shortcut
step, and soundness is with respect to the actual Core `Laws P`. Thus local
checking does not import any of the sparse rank or interval modules. The final
canonical adapter supplies these Laws from shortcut invariance.
-/
namespace CollatzConjecture.OneFamilySparseBaseStandalone

open OneFamilyReduction

/-- Pure natural-number shortcut step. The odd branch writes `n=2k+1`
and returns `3k+2`; no external Collatz definition is copied or shadowed. -/
def step (n : ℕ) : ℕ :=
  if n%2=0 then n/2 else 3*(n/2)+2

/-- The actual one-family Core Laws justify each computed ordinary step. -/
theorem step_sound {P : ℕ → Prop} (L : Laws P) (n : ℕ) :
    P n ↔ P (step n) := by
  have coordinate := Nat.mod_add_div n 2
  have remainder : n%2<2 := Nat.mod_lt n (by decide)
  unfold step
  split
  · rename_i even
    have eq : 2*(n/2)=n := by omega
    simpa only [eq] using L.even (n/2)
  · rename_i odd
    have eq : 2*(n/2)+1=n := by omega
    simpa only [eq] using L.odd (n/2)

/-- The final permitted iterate is also tested for positive strict descent. -/
def drops (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0<x ∧ x<n)
  | f+1, x => decide (0<x ∧ x<n) || drops n f (step x)

theorem drops_sound {P : ℕ → Prop} (L : Laws P)
    (n : ℕ) : ∀ f x, drops n f x=true →
      ∃ y, 0<y ∧ y<n ∧ (P x ↔ P y)
  | 0, x, h => by
      have h' : 0<x ∧ x<n := by simpa [drops] using h
      exact ⟨x,h'.1,h'.2,Iff.rfl⟩
  | f+1, x, h => by
      simp only [drops,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with h | h
      · exact ⟨x,h.1,h.2,Iff.rfl⟩
      · obtain ⟨y,py,lt,lab⟩ := drops_sound L n f _ h
        exact ⟨y,py,lt,(step_sound L x).trans lab⟩

/-- Exact finite first-descent fuel for all12,188 raw zero-cofactor bases. -/
def baseFuel : ℕ := 178

/-- Test the actual zero-cofactor source, without paid comparisons. -/
def baseOK (r : ℕ) : Bool :=
  drops (4*r+3) baseFuel (4*r+3)

theorem baseOK_sound {P : ℕ → Prop} (L : Laws P) {r : ℕ}
    (checked : baseOK r=true) :
    ∃ y, 0<y ∧ y<4*r+3 ∧ (P (4*r+3) ↔ P y) := by
  exact drops_sound L (4*r+3) baseFuel (4*r+3) checked

/-- Check the residue projection of the actual concrete row table. -/
def basesOK {Row : Type} (residue : Row → ℕ) (rows : List Row) : Bool :=
  rows.all (fun row => baseOK (residue row))

theorem basesOK_sound {Row : Type} (residue : Row → ℕ)
    {rows : List Row} (checked : basesOK residue rows=true)
    {P : ℕ → Prop} (L : Laws P) {row : Row} (mem : row∈rows) :
    ∃ y, 0<y ∧ y<4*residue row+3 ∧ (P (4*residue row+3) ↔ P y) := by
  exact baseOK_sound L (List.all_eq_true.mp checked row mem)

theorem base_source_sound {P : ℕ → Prop} (L : Laws P) {r n : ℕ}
    (coordinate : n=4*r+3) (checked : baseOK r=true) :
    ∃ y, 0<y ∧ y<n ∧ (P n ↔ P y) := by
  subst n
  exact baseOK_sound L checked

#print axioms step_sound
#print axioms drops_sound
#print axioms baseOK_sound
#print axioms basesOK_sound
#print axioms base_source_sound

end CollatzConjecture.OneFamilySparseBaseStandalone
