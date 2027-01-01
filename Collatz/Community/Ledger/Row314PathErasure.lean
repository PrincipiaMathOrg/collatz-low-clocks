import Collatz.Community.Ledger.Row314PathResidual
import Collatz.Community.Ledger.Row314OriginalWallet

/-! # Erasing already supported comparisons from a funded path

The characterization is at every pair of endpoints and every absolute
budget. Expansions may themselves mention the erased pool, since their
budgets strictly decrease. The current residual uses the unchanged
previous price of its actual buyer, even when the graph is expanded
all the way to the old weight. -/
namespace CollatzConjecture.Row314PathErasure
open Relation (EqvGen)
open TriplingReceiverUnionGraph (Edge)
open Row314FundedBasin (Path supports_iff_path)
open Row314CertifiedBudgetRank (Supports)
open Row314CommonRank (Below)
open Row314ResidualBuyerRank (Live rank)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open ThreeLowPairRank (Q)
open private price from Collatz.Community.Ledger.Row314FundedBasin

def Avoid (W : ℕ → ℕ) (D : ℕ → Prop) (k x y : ℕ) : Prop :=
  EqvGen (Edge (price W k) 0 (fun c => ¬ D c)) x y

def Removable (W : ℕ → ℕ) (D : ℕ → Prop) : Prop :=
  ∀ c, D c → 0<c → c%9=1 → Supports W c (W c)

variable {W : ℕ → ℕ} {D : ℕ → Prop} {k x y : ℕ}

theorem forget (h : Avoid W D k x y) : Path W k x y := by
  unfold Avoid at h
  induction h with
  | rel a b e =>
    rcases e with h | ⟨_,p,u,lt,eq⟩
    · exact EqvGen.rel _ _ (Or.inl h)
    · exact EqvGen.rel _ _ (Or.inr ⟨trivial,p,u,lt,eq⟩)
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ h₁ h₂ => exact EqvGen.trans _ _ _ h₁ h₂

private theorem extend (pool : Removable W D) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (rest : ∀ c, ¬D c → 0<c → c%9=1 → W c<k → Q P c) :
    ∀ c, 0<c → c%9=1 → W c<k → Q P c := by
  have aux (n : ℕ) : ∀ c, W c=n → 0<c → c%9=1 → W c<k → Q P c := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c eq p u lt
      by_cases removed : D c
      · apply pool c removed p u P inv
        intro y yp yu cheaper
        exact ih (W y) (cheaper.trans_eq eq) y rfl yp yu (cheaper.trans lt)
      · exact rest c removed p u lt
  exact fun c => aux (W c) c rfl

theorem erase_iff (pool : Removable W D) : Path W k x y ↔ Avoid W D k x y := by
  refine ⟨?_,forget⟩
  intro path
  let E := Edge (price W k) 0 (fun c => ¬ D c)
  let P := EqvGen E x
  have move {a b : ℕ} (step : E a b) : P a ↔ P b := by
    have go := EqvGen.rel _ _ step
    exact ⟨fun p => EqvGen.trans _ _ _ p go,fun p => EqvGen.trans _ _ _ p (EqvGen.symm _ _ go)⟩
  have inv : ∀ n, P n ↔ P (shortcutStep n) := fun _ => move (Or.inl rfl)
  have rest : ∀ c, ¬D c → 0<c → c%9=1 → W c<k → Q P c := by
    intro c ok cp cu lt
    exact move (Or.inr ⟨ok,cp,cu,by simpa [price,cp.ne'] using lt,rfl⟩)
  exact (Row314FundedBasin.label inv (extend pool inv rest) path).mp (EqvGen.refl x)

/-- All comparisons admitting strictly cheaper support can be removed simultaneously.
Equal-price alternatives require separate treatment. -/
theorem erase_supported : Path W k x y ↔
    Avoid W (fun c => Supports W c (W c)) k x y :=
  erase_iff (fun _ support _ _ => support)

theorem previous_iff (pool : Removable old D) (b k : ℕ) :
    Path previous k b (9*b-1) ↔ Avoid old D k b (9*b-1) := by
  rw [← supports_iff_path,← erase_iff pool,← supports_iff_path]
  exact Row314OriginalWallet.supports_iff

theorem current_iff (pool : Removable old D) {b : ℕ} (live : Live b) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Below rank P b → Q P b) ↔
    Avoid old D (previous b) b (9*b-1) :=
  (Row314PathResidual.payable_iff live).trans (previous_iff pool b _)

#print axioms erase_iff
#print axioms erase_supported
#print axioms current_iff
end CollatzConjecture.Row314PathErasure
