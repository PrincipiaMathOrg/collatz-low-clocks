import Collatz.Community.Ledger.Row314EnvelopeFootprintCover

namespace CollatzConjecture.Row314EnvelopeSelector

open Row314EnvelopePaths (Claim)
open Row314EnvelopeFootprint (PaidAt)
open Row314EnvelopeFootprintCover (Fits sub restrict binary ternary)

/-- Paid claims indexed in the same order as the header cited by the certificate. -/
abbrev Header := ℕ → Option Claim

abbrev HeaderPaid (S P : ℕ → Prop) (header : Header) : Prop :=
  ∀ i d, header i = some d → PaidAt S P d

abbrev IndexedPaid (S P : ℕ → Prop) (claims : Array Claim) : Prop :=
  HeaderPaid S P (fun i => claims[i]?)

/-- Earlier subtree roots can be cited without inlining their certificates. -/
inductive Tree where
  | leaf (index : ℕ)
  | prior (index : ℕ)
  | two (low high : Tree)
  | three (low middle high : Tree)

private def check (header : Header) (i : ℕ) (target : Claim) : Bool :=
  match header i with
  | some d => decide (Fits d target)
  | none => false

def Valid (header : Header) (prior : Array Claim) : Tree → Claim → Bool
  | .leaf i, n => check header i n
  | .prior i, n => check (fun j => prior[j]?) i n
  | .two lo hi, n => Valid header prior lo (sub n 0 2) && Valid header prior hi (sub n 1 2)
  | .three lo mid hi, n => (Valid header prior lo (sub n 0 3) && Valid header prior mid (sub n 1 3)) &&
      Valid header prior hi (sub n 2 3)

private theorem check_paid {S P : ℕ → Prop} {header : Header} {i : ℕ} {n : Claim}
    (ok : check header i n = true) (paid : HeaderPaid S P header) : PaidAt S P n := by
  unfold check at ok
  cases eq : header i with
  | none => simp [eq] at ok
  | some d =>
    rw [eq] at ok
    exact restrict (of_decide_eq_true ok) (paid i d eq)

/-- A single soundness proof handles every branch in every checked selector page. -/
theorem pay {S P : ℕ → Prop} {header : Header} {prior : Array Claim} {tree : Tree} {n : Claim}
    (ok : Valid header prior tree n = true)
    (leaves : HeaderPaid S P header) (previous : IndexedPaid S P prior) : PaidAt S P n := by
  induction tree generalizing n with
  | leaf i => exact check_paid ok leaves
  | prior i => exact check_paid ok previous
  | two lo hi low high =>
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp ok
    exact binary (low l) (high h)
  | three lo mid hi low middle high =>
    obtain ⟨lm,h⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp lm
    exact ternary (low l) (middle m) (high h)

theorem empty {S P : ℕ → Prop} : IndexedPaid S P #[] := by
  intro i d eq
  simp at eq

/-- Build each small array of previously paid subtree roots by pushing their proofs. -/
theorem push {S P : ℕ → Prop} {claims : Array Claim} {d : Claim}
    (before : IndexedPaid S P claims) (last : PaidAt S P d) :
    IndexedPaid S P (claims.push d) := by
  intro i n eq
  change (claims.push d)[i]? = some n at eq
  rw [Array.getElem?_push] at eq
  split at eq
  · exact (Option.some.inj eq) ▸ last
  · exact before i n eq

#print axioms pay
#print axioms push
end CollatzConjecture.Row314EnvelopeSelector
