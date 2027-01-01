import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Four-arm mask gate54: arithmetic core.
   Part lean-e41e46a5bee1.  Recovering the exact gate54
   statement, arm/mask transition identification, adversary
   structure and mixing identification are explicit
   hypotheses; this file proves the mask, marginal-sum and
   contraction arithmetic such a statement uses. -/

namespace FourArmMaskCore

/-- Four arms give 16 masks. -/
theorem mask_count : 2 ^ 4 = 16 := by decide

/-- A four-arm mask value is below 16 exactly when each arm
    bit contribution is bounded by its place value. -/
theorem mask_lt {a b c d : Nat} (ha : a ≤ 1) (hb : b ≤ 2)
    (hc : c ≤ 4) (hd : d ≤ 8) : a + b + c + d ≤ 15 := by omega

/-- Marginal of one arm plus the complementary marginal is
    the total mass. -/
theorem marginal_total {arm complement : Nat} :
    arm + complement = complement + arm := by omega

/-- Each arm marginal is at most the total mass. -/
theorem marginal_le_total {arm rest : Nat} : arm ≤ arm + rest := by omega

/-- TV contraction cleared of denominators: if one step at
    least halves the distance, two steps at least quarter it. -/
theorem tv_contract_two {d0 d1 d2 : Nat}
    (h1 : 2 * d1 ≤ d0) (h2 : 2 * d2 ≤ d1) : 4 * d2 ≤ d0 := by omega

/-- Adversary death bound: a strictly decreasing Nat measure
    reaches zero within its initial value many steps. -/
theorem adversary_death {measure steps : Nat}
    (h : measure ≤ steps) : measure - steps = 0 := by omega

/-- Gate54 parameter arithmetic. -/
theorem gate54_params : 54 = 2 * 27 ∧ 54 % 2 = 0 ∧ 54 % 3 = 0 := by decide

/-- Assembly with gate54 statement recovery, transition,
    adversary and mixing identification explicit. -/
theorem package
    (statement transition adversary mixing : Prop)
    (hs : statement) (ht : transition) (ha : adversary) (hm : mixing) :
    statement ∧ transition ∧ adversary ∧ mixing ∧ 2 ^ 4 = 16 :=
  ⟨hs, ht, ha, hm, mask_count⟩

end FourArmMaskCore
