import Collatz.Community.Ledger.B09RankInterval

/-! Pointwise selection via the invariant predicate of representability.
A zero index means that the input already agrees with 1. -/
namespace CollatzConjecture.B09Pick
open AdjacentSmoothTransport B09BottomDescent B09RankInterval
set_option autoImplicit false
set_option maxHeartbeats 800000
def atV (v : ℕ) := if v=0 then 1 else 3*v
def Valid (v : ℕ) := v=0 ∨ v%8=5
def Represents (V n : ℕ) :=
  ∃ v, Valid v ∧ v≤V ∧
    ∀ (Q : ℕ → Prop), (∀ a, Q a ↔ Q (shortcutStep a)) → (Q n ↔ Q (atV v))

theorem universal {V n : ℕ} (pos : 0<n) (fee : 3*n+3<4*(V+1) ∨
    (n%3=1 ∧ 2*n+1<3*(V+1)) ∨ (n%24=15 ∧ n≤3*V)) : Represents V n := by
  have inv : ∀ i, Represents V i ↔ Represents V (shortcutStep i) := by
    intro i
    constructor
    · rintro ⟨v,g,l,h⟩
      exact ⟨v,g,l,fun Q j => (j i).symm.trans (h Q j)⟩
    · rintro ⟨v,g,l,h⟩
      exact ⟨v,g,l,fun Q j => (j i).trans (h Q j)⟩
  have one : Represents V 1 := ⟨0,Or.inl rfl,by omega,fun Q j => Iff.rfl⟩
  have triple (v : ℕ) (b : v%8=5) (l : v≤V) : Represents V (3*v) :=
    ⟨v,Or.inr b,l,fun Q j => by rw [atV,if_neg (by omega)]⟩
  have t : Through (Represents V) V := by
    by_contra no
    obtain ⟨v,h,l,_,_,_,_,_,bad⟩ := first inv no
    exact bad (iff_of_true (triple v h l) one)
  by_cases direct : n%24=15 ∧ n≤3*V
  · rw [show n=3*(n/3) by omega]
    exact triple _ (by omega) (by omega)
  exact (interval inv t pos (by omega)).mpr one

#print axioms universal
end CollatzConjecture.B09Pick
