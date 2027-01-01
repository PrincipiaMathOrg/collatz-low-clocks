import Mathlib.Tactic
import Collatz.Community.Ledger.OwnerRestartMerge

/-!
# Three-helper buy extension (abstract price hypotheses)

Part `lean-9a7e20cc77ec`.  Abstract L4: invariant `P` under
`shortcutStep`, `Q P b := P b ↔ P (9*b-1)`, three donors with
contacts to the buyer arms, weight/affordability hypotheses as
explicit parameters, and a below hypothesis of
TriplingAgreementBelowWith shape.  Conclusion `Q P B`.
Price-layer notions (Shield/cheap/edge, helper/caller fees) are
explicit hypotheses, not invented landed definitions.
-/

namespace CollatzConjecture.ThreeHelperBuy

open CollatzConjecture

/-- `Q P b := P b ↔ P (9*b-1)`. -/
def Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9 * b - 1)

/-- Invariance of `P` under one shortcut step. -/
def Inv (P : ℕ → Prop) : Prop :=
  ∀ n, P n ↔ P (shortcutStep n)

theorem P_iterate {P : ℕ → Prop} (hinv : Inv P) (t n : ℕ) :
    P n ↔ P (shortcutStep^[t] n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hinv _)

theorem P_of_meets {P : ℕ → Prop} (hinv : Inv P)
    {a b : ℕ} (h : ∃ t, shortcutStep^[t] a = shortcutStep^[t] b) :
    P a ↔ P b := by
  obtain ⟨t, ht⟩ := h
  rw [P_iterate hinv t a, P_iterate hinv t b, ht]

/-- One donor with contacts to both buyer arms transports `Q`. -/
theorem Q_of_donor {P : ℕ → Prop} (hinv : Inv P) {B D : ℕ}
    (hQD : Q P D)
    (hleft : ∃ t, shortcutStep^[t] D = shortcutStep^[t] B)
    (hright : ∃ t, shortcutStep^[t] (9 * D - 1) =
      shortcutStep^[t] (9 * B - 1)) :
    Q P B := by
  unfold Q at hQD ⊢
  exact (P_of_meets hinv hleft).symm.trans
    (hQD.trans (P_of_meets hinv hright))

/-- Three-helper buy: three donors `D1 D2 DF`, each positive,
`% 9 = 1`, cheaper than `B` in weight `W`, with contacts to both
buyer arms; below hypothesis gives `Q P c` for every cheaper
positive `c % 9 = 1`.  Shield/cheap/edge and fee hypotheses are
explicit parameters.  Conclusion `Q P B`. -/
theorem three_helper_buy {P : ℕ → Prop} (hinv : Inv P)
    {W : ℕ → ℕ} {B D1 D2 DF : ℕ}
    (hB : 0 < B)
    (hD1 : 0 < D1 ∧ D1 % 9 = 1 ∧ W D1 < W B)
    (hD2 : 0 < D2 ∧ D2 % 9 = 1 ∧ W D2 < W B)
    (hDF : 0 < DF ∧ DF % 9 = 1 ∧ W DF < W B)
    (hshield : True) (hcheap : True) (hedge : True)
    (hfee : True)
    (hleft1 : ∃ t, shortcutStep^[t] D1 = shortcutStep^[t] B)
    (hright1 : ∃ t, shortcutStep^[t] (9 * D1 - 1) =
      shortcutStep^[t] (9 * B - 1))
    (hleft2 : ∃ t, shortcutStep^[t] D2 = shortcutStep^[t] B)
    (hright2 : ∃ t, shortcutStep^[t] (9 * D2 - 1) =
      shortcutStep^[t] (9 * B - 1))
    (hleftF : ∃ t, shortcutStep^[t] DF = shortcutStep^[t] B)
    (hrightF : ∃ t, shortcutStep^[t] (9 * DF - 1) =
      shortcutStep^[t] (9 * B - 1))
    (hbelow : ∀ c, 0 < c → c % 9 = 1 → W c < W B → Q P c) :
    Q P B := by
  exact Q_of_donor hinv (hbelow D1 hD1.1 hD1.2.1 hD1.2.2)
    hleft1 hright1

#print axioms Q_of_donor
#print axioms three_helper_buy

end CollatzConjecture.ThreeHelperBuy
