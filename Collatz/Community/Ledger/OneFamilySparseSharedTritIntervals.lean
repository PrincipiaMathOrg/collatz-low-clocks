import Collatz.Community.Ledger.OneFamilySparse15280Intervals

namespace CollatzConjecture.OneFamilySparseSharedTritIntervals
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open private paid_arm from Collatz.Community.Ledger.OneFamilySparse15280Intervals
open private coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
set_option maxRecDepth 8192

structure Anchor where
  first : ℕ
  stride : ℕ
  clock : ℕ
  deriving DecidableEq

structure Chart where
  residue : ℕ
  depth : ℕ
  lower : Anchor
  upper : Anchor
  deriving DecidableEq

def base (c : Chart) := 10+72*c.residue
def step (c : Chart) := 72*3^c.depth
def buyer (c : Chart) (j : ℕ) := base c + step c*j

private def affordable (b s a d : ℕ) (x : Anchor) (target slope : ℕ) : Prop :=
  0 < x.first ∧ 196609*x.first ≤ b ∧ 196609*x.stride ≤ s ∧
  2^3 ∣ d ∧ coeff a d 3=(target,slope) ∧
  2^x.clock ∣ x.stride ∧ coeff x.first x.stride x.clock=(target,slope)
instance (b s a d : ℕ) (x : Anchor) (t u : ℕ) : Decidable (affordable b s a d x t u) := by
  unfold affordable; infer_instance

def valid (c : Chart) : Bool := decide (
  affordable (base c) (step c) (base c) (step c) c.lower (4+27*c.residue) (27*3^c.depth) ∧
  affordable (base c) (step c) (9*base c-1) (9*step c) c.upper (101+729*c.residue) (729*3^c.depth))

theorem original (c : Chart) (ok : valid c = true) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer c j)) : Q P (buyer c j) := by
  have cert := of_decide_eq_true ok
  change affordable _ _ _ _ _ _ _ ∧ affordable _ _ _ _ _ _ _ at cert
  have low := paid_arm inv (base c) (step c) (base c) (step c) 3
    c.lower.first c.lower.stride c.lower.clock (4+27*c.residue) (27*3^c.depth) j below cert.1
  have high := paid_arm inv (base c) (step c) (9*base c-1) (9*step c) 3
    c.upper.first c.upper.stride c.upper.clock (101+729*c.residue) (729*3^c.depth) j below cert.2
  have positive : 0<base c := by unfold base; omega
  change P (base c+step c*j) ↔ P (9*(base c+step c*j)-1)
  rw [Nat.mul_add,←Nat.mul_assoc]
  have u : 9*base c+(9*step c)*j-1=9*base c-1+(9*step c)*j := by omega
  rw [u]
  exact low.trans high.symm

def centre35 : Chart := ⟨255043618571072725,37,⟨19928648253439,35184372088832,45⟩,⟨79714593013759,140737488355328,47⟩⟩

theorem centre35_original {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer centre35 j)) : Q P (buyer centre35 j) :=
  original centre35 (by decide +kernel) inv j below

def centre141 : Chart := ⟨787557104932398708,39,⟨54700703481855,281474976710656,48⟩,⟨218802813927423,1125899906842624,50⟩⟩

theorem centre141_original {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer centre141 j)) : Q P (buyer centre141 j) :=
  original centre141 (by decide +kernel) inv j below

#print axioms original
#print axioms centre35_original
#print axioms centre141_original
end CollatzConjecture.OneFamilySparseSharedTritIntervals
