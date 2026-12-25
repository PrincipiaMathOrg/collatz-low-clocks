import Collatz.Community.Ledger.B09GuardTree

/-! A ternary bound independent of any binary partition. -/
namespace CollatzConjecture.B09TritBound
open AdjacentSmoothTransport B09BottomDescent B09NestedFork
open B09GuardTree (Fails J)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def Bound (N a m s : ℕ) : Prop :=
  ∃ E : Finset ℕ, E.card ≤ s ∧
    ∀ i : ℕ, Fails (a+3^m*i) → (a+3^m*i)%3^N ∈ E

theorem omitBranch {N a m : ℕ} (h : m ≤ N) : Bound N a m (3^(N-m)) := by
  let f := fun i => (a+3^m*i)%3^N
  refine ⟨(Finset.range (3^(N-m))).image f,
    Finset.card_image_le.trans (by simp),fun i _ => ?_⟩
  refine Finset.mem_image.mpr ⟨i%3^(N-m),Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  have e : a+3^m*i=a+3^m*(i%3^(N-m))+3^N*(i/3^(N-m)) := by
    conv => lhs; rhs; rhs; rw [← Nat.mod_add_div i (3^(N-m))]
    rw [mul_add,←mul_assoc (3^m) (3^(N-m)),←pow_add,Nat.add_sub_of_le h,add_assoc]
  unfold f
  conv => rhs; rw [e,Nat.add_mul_mod_self_left]

theorem divide {N a m x y z : ℕ}
    (lo : Bound N a (m+1) x) (mid : Bound N (a+3^m) (m+1) y)
    (hi : Bound N (a+3^m*2) (m+1) z) : Bound N a m (x+y+z) := by
  obtain ⟨L,b,p⟩ := lo
  obtain ⟨M,c,q⟩ := mid
  obtain ⟨R,d,r⟩ := hi
  refine ⟨L ∪ M ∪ R, (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add b c)) d), ?_⟩
  intro i
  rcases (show i=3*(i/3) ∨ i=1+3*(i/3) ∨ i=2+3*(i/3) by omega) with h|h|h
  · rw [show a+3^m*i=a+3^(m+1)*(i/3) by rw [pow_succ,mul_assoc,←h]]
    exact fun t => Finset.mem_union_left _ (Finset.mem_union_left _ (p _ t))
  · rw [show a+3^m*i=a+3^m+3^(m+1)*(i/3) by
          conv => lhs; rhs; rhs; rw [h]
          rw [pow_succ];ring]
    exact fun t => Finset.mem_union_left _ (Finset.mem_union_right _ (q _ t))
  · rw [show a+3^m*i=a+3^m*2+3^(m+1)*(i/3) by
          conv => lhs; rhs; rhs; rw [h]
          rw [pow_succ];ring]
    exact fun t => Finset.mem_union_right _ (r _ t)

inductive Tree where
  | gap
  | leaf (p : Proof)
  | tri (l m r : Tree)

def check (N : ℕ) : Tree → ℕ → ℕ → Option ℕ
  | .gap, _, m => if m≤N then some (3^(N-m)) else none
  | .leaf p, a, m => if test ⟨J a,16,m,p⟩ then some 0 else none
  | .tri l b r, a, m => do
      let x ← check N l a (m+1)
      let y ← check N b (a+3^m) (m+1)
      let z ← check N r (a+3^m*2) (m+1)
      return x+y+z

theorem verifies {N a m s : ℕ} (T : Tree) (ok : check N T a m=some s) :
    Bound N a m s := by
  induction T generalizing a m s with
  | gap =>
    simp only [check] at ok
    split at ok
    · obtain rfl := Option.some.inj ok
      exact omitBranch (by assumption)
    contradiction
  | leaf p =>
    simp only [check] at ok
    split at ok
    · rename_i h
      have e : 0=s := Option.some.inj ok
      subst s
      refine ⟨∅,by simp,?_⟩
      rintro i ⟨P,inv,paid,bad⟩
      have he : J (a+3^m*i) = J a + 2^16*3^m*i := by unfold J;ring
      rw [he] at paid bad
      exact False.elim (bad (B09NestedFork.one inv ⟨J a,16,m,p⟩ h i paid))
    contradiction
  | tri l b r il ib ir =>
    simp only [check] at ok
    cases el : check N l a (m+1) with
    | none => simp [el] at ok
    | some u =>
      cases eb : check N b (a+3^m) (m+1) with
      | none => simp [el,eb] at ok
      | some v =>
        cases er : check N r (a+3^m*2) (m+1) with
        | none => simp [el,eb,er] at ok
        | some w =>
          have eq : u+v+w=s := by simpa [el,eb,er] using ok
          subst s
          exact divide (il el) (ib eb) (ir er)

theorem exceptions {N s : ℕ} (h : Bound N 0 0 s) :
    ∃ E : Finset ℕ, E.card ≤ s ∧ ∀ t, t%3^N ∉ E →
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        Paid P (b9 (J t)) → Q P (b9 (J t)) := by
  obtain ⟨E,p,h⟩ := h
  refine ⟨E,p,?_⟩
  intro t outside P inv paid
  by_contra bad
  exact outside (by simpa using h t (by simpa using (show Fails t from ⟨P,inv,paid,bad⟩)))

end CollatzConjecture.B09TritBound
