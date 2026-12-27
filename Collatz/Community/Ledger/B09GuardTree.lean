import Collatz.Community.Ledger.B09NestedFork

/-! Count the allowed failure residues and prove the induction step everywhere else.
There is no reliance on a prior census or on a bound for a finite sample. -/
namespace CollatzConjecture.B09GuardTree
open AdjacentSmoothTransport B09BottomDescent B09NestedFork
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def J (t : ℕ) := 5867 + 65536*t

def Fails (t : ℕ) : Prop :=
  ∃ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) ∧ Paid P (b9 (J t)) ∧ ¬Q P (b9 (J t))

def Bound (N a m s : ℕ) : Prop :=
  ∃ E : Finset ℕ, E.card ≤ s ∧
    ∀ i : ℕ, Fails (a+2^m*i) → (a+2^m*i)%2^N ∈ E

theorem divide {N a m l r : ℕ}
    (lo : Bound N a (m+1) l) (hi : Bound N (a+2^m) (m+1) r) :
    Bound N a m (l+r) := by
  obtain ⟨L,b,p⟩ := lo
  obtain ⟨R,c,q⟩ := hi
  refine ⟨L ∪ R, (Finset.card_union_le _ _).trans (Nat.add_le_add b c), ?_⟩
  intro i
  by_cases even : i%2=0
  · rw [show a+2^m*i=a+2^(m+1)*(i/2) from by
          rw [pow_succ, mul_assoc, show 2*(i/2)=i by omega]]
    exact fun h => Finset.mem_union_left _ (p _ h)
  rw [show a+2^m*i=a+2^m+2^(m+1)*(i/2) from by
        rw [pow_succ,mul_assoc,add_assoc,←show 2^m*(1+2*(i/2))=2^m+2^m*(2*(i/2)) by ring,show 1+2*(i/2)=i by omega]]
  exact fun h => Finset.mem_union_right _ (q _ h)

inductive Tree where
  | gap
  | leaf (p : Proof)
  | both (l r : Tree)

def check (N : ℕ) : Tree → ℕ → ℕ → Option ℕ
  | .gap, _, m => if m=N then some 1 else none
  | .leaf p, a, m => if test ⟨J a,m+16,0,p⟩ then some 0 else none
  | .both l r, a, m => do
      let x ← check N l a (m+1)
      let y ← check N r (a+2^m) (m+1)
      return x+y

theorem verifies {N a m s : ℕ} (T : Tree) (ok : check N T a m=some s) :
    Bound N a m s := by
  induction T generalizing a m s with
  | gap =>
    simp only [check] at ok
    split at ok
    · rename_i e
      subst m
      refine ⟨{a%2^N},by simp_all,fun i _ => ?_⟩
      simp
    contradiction
  | leaf p =>
    simp only [check] at ok
    split at ok
    · rename_i h
      refine ⟨∅,by simp,?_⟩
      rintro i ⟨P,inv,paid,bad⟩
      have e : J (a+2^m*i) = J a + 2^(m+16)*3^0*i := by unfold J; rw [pow_add];ring
      rw [e] at paid bad
      exact False.elim (bad (B09NestedFork.one inv ⟨J a,m+16,0,p⟩ h i paid))
    contradiction
  | both l r il ir =>
    simp only [check] at ok
    cases el : check N l a (m+1) with
    | none => simp [el] at ok
    | some u =>
      cases er : check N r (a+2^m) (m+1) with
      | none => simp [el,er] at ok
      | some v =>
        have eq : u+v=s := by simpa [el,er] using ok
        subst s
        exact divide (il el) (ir er)

theorem exceptions {N s : ℕ} (h : Bound N 0 0 s) :
    ∃ E : Finset ℕ, E.card ≤ s ∧ ∀ t, t%2^N ∉ E →
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        Paid P (b9 (J t)) → Q P (b9 (J t)) := by
  obtain ⟨E,p,h⟩ := h
  refine ⟨E,p,?_⟩
  intro t outside P inv paid
  by_contra bad
  exact outside (by simpa using h t (by simpa using (show Fails t from ⟨P,inv,paid,bad⟩)))

end CollatzConjecture.B09GuardTree
