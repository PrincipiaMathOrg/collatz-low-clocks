import Collatz.Community.Ledger.LeastGateStockCore

/- Least gate, budget rational slice
   (lean-8cf5e0562693).  Distinct from
   LeastGateStockCore (gate c < 0.351 a, least
   minimality): the improved original budget 256/729
   compared exactly with the 0.351 gate, and the
   integer form of the budget inequality.  Kstock
   instantiation and ticket interval remain explicit
   unproved inputs; remainder released. -/

namespace LeastGateBudgetCore

/-- Exact comparison: `351/1000 < 256/729 < 352/1000`,
    since `351 * 729 = 255879 < 256000 = 256 * 1000`
    and `256 * 1000 = 256000 < 256608 = 352 * 729`.
    So the 256/729 budget is strictly weaker than the
    0.351 gate but stronger than 0.352. -/
theorem budget_band :
    (351 : Rat) / 1000 < 256 / 729 ∧
    (256 : Rat) / 729 < 352 / 1000 := by
  norm_num

/-- Integer budget form: `729 * c < 256 * a` iff
    `c / a < 256 / 729` for positive `a` (cross
    multiplication, no division). -/
theorem budget_int_iff {a c : Nat} (ha : 0 < a) :
    729 * c < 256 * a ↔ (c : Rat) / a < 256 / 729 := by
  have ha' : (0 : Rat) < a := by exact_mod_cast ha
  constructor
  · intro h
    rw [div_lt_iff₀ ha']
    have h' : (729 : Rat) * c < 256 * a := by exact_mod_cast h
    linarith
  · intro h
    rw [div_lt_iff₀ ha'] at h
    have h' : (729 : Rat) * c < 256 * a := by linarith
    exact_mod_cast h'

/-- Gate implies budget: `1000 * c < 351 * a` (the
    0.351 gate in integers) implies `729 * c < 256 * a`
    whenever `a > 0`, because the gate constant is
    smaller.  Contrapositive: budget failure implies
    gate failure. -/
theorem gate_implies_budget {a c : Nat} (ha : 0 < a)
    (h : 1000 * c < 351 * a) : 729 * c < 256 * a := by
  nlinarith [h, ha]

theorem budget_failure_implies_gate_failure
    {a c : Nat} (ha : 0 < a)
    (h : ¬ 729 * c < 256 * a) :
    ¬ 1000 * c < 351 * a :=
  fun hg => h (gate_implies_budget ha hg)

/-- Assembly with Kstock/ticket inputs explicit. -/
theorem package
    (kstock ticketInterval : Prop)
    (hk : kstock) (ht : ticketInterval)
    {a c : Nat} (ha : 0 < a)
    (h : 1000 * c < 351 * a) :
    kstock ∧ ticketInterval ∧ 729 * c < 256 * a :=
  ⟨hk, ht, gate_implies_budget ha h⟩

end LeastGateBudgetCore
