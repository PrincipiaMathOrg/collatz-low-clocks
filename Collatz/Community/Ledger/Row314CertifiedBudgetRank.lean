-- Community port of Collatz/Ledger/Row314CertifiedBudgetRank.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314PrepaidFrontier

namespace CollatzConjecture.Row314CertifiedBudgetRank
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

/-- The proof of the comparison at x may request any eligible comparison
    whose old cost is strictly below the specified absolute budget. -/
def Supports (W : ℕ → ℕ) (x k : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    (∀ y, 0<y → y%9=1 → W y<k → Q P y) → Q P x

theorem mono {W : ℕ → ℕ} {x i j : ℕ} (support : Supports W x i) (up : i≤j) :
    Supports W x j := fun P inv below => support P inv
      (fun y yp yu fee => below y yp yu (fee.trans_le up))

private def Candidate (W : ℕ → ℕ) (M : ℕ → Prop) (x k : ℕ) : Prop :=
  k=W x ∨ M x ∧ Supports W x k

private theorem inhabited (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) :
    ∃ k, Candidate W M x k := ⟨W x,Or.inl rfl⟩

noncomputable def budget (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) : ℕ := by
  classical exact Nat.find (inhabited W M x)

private theorem attained (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) :
    Candidate W M x (budget W M x) := by classical exact Nat.find_spec (inhabited W M x)

private theorem least {W : ℕ → ℕ} {M : ℕ → Prop} {x k : ℕ} (h : Candidate W M x k) :
    budget W M x≤k := by classical exact Nat.find_min' (inhabited W M x) h

def Discounted (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) : Prop :=
  M x ∧ Supports W x (budget W M x)

/-- The even value records a proved comparison. An unchanged caller at
    the same budget has odd value, so it can buy that discharged comparison. -/
noncomputable def weight (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) : ℕ := by
  classical exact if Discounted W M x then 2*budget W M x else 2*W x+1

theorem at_protected {W : ℕ → ℕ} {M : ℕ → Prop} {b : ℕ} (outside : ¬M b) :
    weight W M b=2*W b+1 := by classical simp [weight,Discounted,outside]

theorem ceiling (W : ℕ → ℕ) (M : ℕ → Prop) (b : ℕ) : weight W M b≤2*W b+1 := by
  classical
  have h : budget W M b ≤ W b := least (Or.inl rfl)
  unfold weight
  split <;> omega

/-- Exact purchase criterion for every previously unaffordable helper in
    the repriced set at every protected original caller, including equal budgets. -/
theorem purchase_iff {W : ℕ → ℕ} {M : ℕ → Prop} {b c : ℕ}
    (caller : ¬M b) (helper : M c) (denied : ¬W c<W b) :
    weight W M c<weight W M b ↔ Supports W c (W b) := by
  classical
  rw [at_protected caller]
  by_cases disc : Discounted W M c
  · have eq : weight W M c=2*budget W M c := by simp [weight,disc]
    rw [eq]
    constructor
    · intro h
      exact mono disc.2 (by omega)
    · intro cert
      have := least (W:=W) (M:=M) (Or.inr ⟨helper,cert⟩)
      omega
  · rw [show weight W M c=2*W c+1 by simp [weight,disc]]
    constructor
    · omega
    · intro cert
      have minEq : budget W M c=W c := (attained W M c).resolve_right disc
      have small : budget W M c≤W b := least (Or.inr ⟨helper,cert⟩)
      have eq : W b=budget W M c := by omega
      exact (disc ⟨helper,eq ▸ cert⟩).elim

/-- All predecessor induction cases survive. Inlining a discounted helper
    uses only old requests strictly below its certified budget. -/
theorem step_iff {W : ℕ → ℕ} {M : ℕ → Prop} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (b : ℕ) :
    (Below W P b → Q P b) ↔ (Below (weight W M) P b → Q P b) := by
  classical
  constructor
  · intro prior below
    by_cases disc : Discounted W M b
    · apply disc.2 P inv
      intro c cp cu fee
      have cap := ceiling W M c
      have eq : weight W M b=2*budget W M b := by simp [weight,disc]
      exact below c cp cu (by omega)
    · apply prior
      intro c cp cu fee
      have cap := ceiling W M c
      have eq : weight W M b=2*W b+1 := by simp [weight,disc]
      exact below c cp cu (by omega)
  · intro next old
    apply next
    intro c cp cu fee
    have cap := ceiling W M b
    by_cases disc : Discounted W M c
    · have eq : weight W M c=2*budget W M c := by simp [weight,disc]
      exact disc.2 P inv (fun y yp yu fit => old y yp yu (by omega))
    · have eq : weight W M c=2*W c+1 := by simp [weight,disc]
      exact old c cp cu (by omega)

#print axioms ceiling
#print axioms purchase_iff
#print axioms at_protected
#print axioms step_iff
end CollatzConjecture.Row314CertifiedBudgetRank
