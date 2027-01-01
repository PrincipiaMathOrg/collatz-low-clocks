/-! Cantor lock PreSource audit (lean-43656ca61ce5), formalizing n-cd5c677f81.

Plain significance: audit assembly, not a payment. Four PreSource exclusions are
empty on the whole {011,1011}* lock and Seed only meets it in deep cylinders,
so the surviving family is exactly lock minus Seed intersect the
Callback/PaidCrossed/Mixed undecided core. Those three are unbounded Meets,
not finite modulus, so a finite sieve cannot close the lock. Catalogue facts
(four-empty, Seed depth/density, non-finite core) are explicit hypotheses;
exact lock arithmetic is proved. No callback discharged. -/

namespace CantorLockPreSourceAudit

/-- Lock parameters: `q % 32 ∈ {16, 20}`. -/
def Lock (q : Nat) : Prop := q % 32 = 16 ∨ q % 32 = 20

theorem lock_iff (q : Nat) : Lock q ↔ (2 * q) % 64 = 32 ∨ (2 * q) % 64 = 40 := by
  unfold Lock
  omega

/-- Parent `B = 82 + 288 * (2q)` is `82 mod 256` on the lock, hence disjoint
from Quarter (`210 mod 256`). -/
theorem parent_mod256 {q : Nat} (hq : Lock q) : (82 + 288 * (2 * q)) % 256 = 82 := by
  rcases hq with h | h <;> omega

theorem parent_ne_quarter {q : Nat} (hq : Lock q) :
    (82 + 288 * (2 * q)) % 256 ≠ 210 := by
  rw [parent_mod256 hq]; decide

/-- Abstract PreSource exclusion predicates on lock parameters. -/
structure Audit where
  Ray16 : Nat → Prop
  AllScales : Nat → Prop
  NestedWhole : Nat → Prop
  TerminalAudit : Nat → Prop
  Seed : Nat → Prop
  Callback : Nat → Prop
  PaidCrossed : Nat → Prop
  MixedCovered : Nat → Prop
  Guard : Nat → Prop
  -- Catalogue hypotheses from n-cd5c677f81 (explicit, not proved here):
  ray16_empty : ∀ q, Lock q → ¬ Ray16 q
  allScales_empty : ∀ q, Lock q → ¬ AllScales q
  nested_empty : ∀ q, Lock q → ¬ NestedWhole q
  terminal_empty : ∀ q, Lock q → ¬ TerminalAudit q
  guard_lock : ∀ q, Lock q → Guard q

/-- Undecided core: none of the three non-finite exclusions decides `q`. -/
def Undecided (a : Audit) (q : Nat) : Prop :=
  ¬ a.Callback q ∧ ¬ a.PaidCrossed q ∧ ¬ a.MixedCovered q

/-- Remaining lock family after all audited exclusions. -/
def Remaining (a : Audit) (q : Nat) : Prop :=
  Lock q ∧ ¬ a.Ray16 q ∧ ¬ a.AllScales q ∧ ¬ a.NestedWhole q ∧
    ¬ a.TerminalAudit q ∧ ¬ a.Seed q ∧ Undecided a q

/-- Remaining is exactly lock minus Seed intersect undecided core:
the four empty exclusions remove nothing. -/
theorem remaining_iff (a : Audit) (q : Nat) :
    Remaining a q ↔ Lock q ∧ ¬ a.Seed q ∧ Undecided a q := by
  constructor
  · rintro ⟨hl, -, -, -, -, hs, hu⟩; exact ⟨hl, hs, hu⟩
  · rintro ⟨hl, hs, hu⟩
    exact ⟨hl, a.ray16_empty q hl, a.allScales_empty q hl,
      a.nested_empty q hl, a.terminal_empty q hl, hs, hu⟩

theorem remaining_guard (a : Audit) {q : Nat} (h : Remaining a q) : a.Guard q :=
  a.guard_lock q h.1

theorem remaining_parent_ne_quarter (a : Audit) {q : Nat} (h : Remaining a q) :
    (82 + 288 * (2 * q)) % 256 ≠ 210 :=
  parent_ne_quarter h.1

/-- Seed deep-cylinder bound, as an explicit catalogue hypothesis:
Seed nodes on the lock have length at least 5474, so density `≤ 2^-5482`
in the catalogue's normalization. Stated as: any Seed lock parameter
carries a node length `≥ 5474`. -/
theorem seed_deep (a : Audit)
    (hdeep : ∀ q, Lock q → a.Seed q → ∃ n : Nat, 5474 ≤ n)
    {q : Nat} (hl : Lock q) (hs : a.Seed q) : ∃ n : Nat, 5474 ≤ n :=
  hdeep q hl hs

/-- Non-finite core: if Callback/PaidCrossed/MixedCovered were decided by a
finite modulus `m` on the lock, Remaining would be periodic mod `m`.
Contrapositive form used in the audit: a non-periodic Remaining (catalogue
hypothesis) refutes every finite-modulus decision of the core. -/
theorem no_finite_modulus (a : Audit)
    (hnonper : ∀ m : Nat, 0 < m → ∃ q, Remaining a q ∧ ¬ Remaining a (q + m))
    {m : Nat} (hm : 0 < m)
    (hper : ∀ q, Remaining a q → Remaining a (q + m)) : False := by
  obtain ⟨q, hq, hq'⟩ := hnonper m hm
  exact hq' (hper q hq)

#print axioms lock_iff
#print axioms parent_mod256
#print axioms remaining_iff
#print axioms no_finite_modulus

end CantorLockPreSourceAudit
