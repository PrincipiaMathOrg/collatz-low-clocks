import Collatz.Community.Ledger.Row314CostlyTerminalLift

namespace CollatzConjecture.Row314DescendingDiscounts

open ThreeLowPairRank (Q)
open Row314CommonRank (parent Guard Below)
open Row314OwnTwoLift (OwnOne Admissible subsetWeight)
open Row314CostlyTerminalLift (Costly)
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift

/-- The least discount set containing the initial costly donors and each
protected-safe smaller donor required by a selected repair in that set. -/
inductive Closure (seed repair : ℕ → Prop) (uses : ℕ → ℕ → Prop) : ℕ → Prop where
  | start {b} : seed b → Closure seed repair uses b
  | next {b c} : Closure seed repair uses b → repair b → uses b c → OwnOne c → c < b →
      Closure seed repair uses c

theorem least {seed repair closed : ℕ → Prop} {uses : ℕ → ℕ → Prop}
    (initial : ∀ b, seed b → closed b)
    (stable : ∀ b c, closed b → repair b → uses b c → OwnOne c → c < b → closed c)
    {c} (mem : Closure seed repair uses c) : closed c := by
  induction mem with
  | start s => exact initial _ s
  | next _ eligible purchase one lt ih => exact stable _ _ ih eligible purchase one lt

abbrev Frontier (remaining closed repair : ℕ → Prop) (h : ℕ) : Prop :=
  ((remaining h ∧ OwnOne (parent h)) ∨ closed (parent h)) ∧
    ¬(closed (parent h) ∧ repair (parent h))

/-- Discounting a smaller donor can reopen its previous proof. Keep just
the unrepaired boundary of the closure, and retain old H1 outside it. -/
theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {remaining repair : ℕ → Prop} {terminal uses : ℕ → ℕ → Prop}
    {L C D K : ℕ} {fee : ℕ → ℕ}
    [DecidablePred (Closure (Costly (ThreeRow314Price.weight L fee C) remaining terminal) repair uses)]
    (lp : 0 < L) (cp : 0 < C) (margin : D < K)
    (bound : ∀ c, fee c ≤ C) (positive : ∀ h, Guard h → 0 < fee (parent h))
    (settled224 : ∀ k, Below (Row224FourHeights.weight L) P (244+288*k) → Q P (244+288*k))
    (oldPaid : ∀ h, Guard h → ¬remaining h →
      Below (ThreeRow314Price.weight L fee C) P (parent h) → Q P (parent h))
    (classify : ∀ h, Guard h → remaining h → OwnOne (parent h) ∨ h % 8 = 7)
    (five : ∀ h, Guard h → remaining h → h % 8 = 7 →
      (∀ c, terminal h c → OwnOne c → c ≤ D*parent h → Q P c) → Q P (parent h))
    (smaller : ∀ b, repair b → (∀ c, uses b c → OwnOne c → c < b → Q P c) → Q P b) :
    let closed := Closure (Costly (ThreeRow314Price.weight L fee C) remaining terminal) repair uses
    (∀ n, 0 < n → n % 9 = 1 → Q P n) ↔ ∀ h, Guard h → Frontier remaining closed repair h →
      Below (subsetWeight closed L fee C K) P (parent h) → Q P (parent h) := by
  classical
  dsimp only
  let old := ThreeRow314Price.weight L fee C
  let closed := Closure (Costly old remaining terminal) repair uses
  change _ ↔ ∀ h, Guard h → Frontier remaining closed repair h →
    Below (subsetWeight closed L fee C K) P (parent h) → Q P (parent h)
  have admissible : Admissible closed := by
    intro b hit
    cases hit with
    | start seed => exact ownOne_admissible _ seed.1
    | next _ _ _ one _ => exact ownOne_admissible _ one
  constructor
  · intro all h _ _ _
    exact all _ (by unfold parent; omega) (by unfold parent; omega)
  intro left
  apply (Row314OwnTwoLift.subset_criterion (D:=D) inv
    (remaining:=fun h => remaining h ∨ closed (parent h)) lp cp margin bound positive
    admissible (fun _ mem => Or.inr mem) settled224
    (fun h guard outside => oldPaid h guard (fun r => outside (Or.inl r))) ?_).mpr
  · intro h guard hit below
    by_cases useIt : repair (parent h)
    · apply smaller _ useIt
      intro c used one lt
      have atC : closed c := .next hit useIt used one lt
      obtain ⟨k,eq,_⟩ := ownOne_admissible c one
      apply below c (by rw [eq]; unfold parent; omega) (by rw [eq]; unfold parent; omega)
      rw [Row314OwnTwoLift.subset_at_cheap admissible atC,Row314OwnTwoLift.subset_at_cheap admissible hit]
      exact lt
    · exact left h guard ⟨Or.inr hit,fun both => useIt both.2⟩ below
  · intro h guard inside outside below buy
    have res := inside.resolve_right outside
    rcases classify h guard res with one | comp
    · exact left h guard ⟨Or.inl ⟨res,one⟩,fun both => outside both.1⟩ below
    · apply five h guard res comp
      intro c terminalHit one size
      by_cases affordable : old c < old (parent h)
      · obtain ⟨k,eq,_⟩ := ownOne_admissible c one
        exact Row314OwnTwoLift.subset_old_below admissible (by omega) positive outside below c
          (by rw [eq]; unfold parent; omega) (by rw [eq]; unfold parent; omega) affordable
      · exact buy c (.start ⟨one,h,guard,res,comp,terminalHit,Nat.le_of_not_gt affordable⟩) size

#print axioms least
#print axioms criterion
end CollatzConjecture.Row314DescendingDiscounts
