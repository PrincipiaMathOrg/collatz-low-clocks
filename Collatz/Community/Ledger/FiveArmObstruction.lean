import Collatz.Community.Ledger.OriginalGate54Balanced
namespace CollatzConjecture.FiveArmObstruction
open MixedParityEnergy Function OriginalGate54Balanced
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

instance goodDecidable (h x : ℕ) : Decidable (Good h x) :=
  inferInstanceAs (Decidable ((∀ k≤h, |score k x|≤3) ∧ |score h x|≤2))

private theorem fin_obs : ∀ t : Fin 4096,
    ¬(Good 12 (0+1*t.val) ∧ Good 12 (4+1*t.val) ∧ Good 12 (328+589*t.val) ∧
      Good 12 (316+1221*t.val) ∧ Good 12 (841+3523*t.val)) := by decide +kernel

private theorem red {x a t : ℕ} (g : Good 12 (x+a*t)) : Good 12 (x+a*(t%4096)) := by
  have h := Nat.mod_add_div t 4096
  have e : x+a*t=(x+a*(t%4096))+2^12*(a*(t/4096)) := by
    rw [show x+a*t=x+a*(t%4096+4096*(t/4096)) by rw [h]]
    ring
  rw [e] at g
  refine ⟨fun k hk => ?_,?_⟩
  · have q := g.1 k hk
    rw [periodic 12 k _ _ hk] at q
    exact q
  · have q := g.2
    rw [periodic 12 12 _ _ (Nat.le_refl 12)] at q
    exact q

/-- Five odd affine arms with no common balanced prefix: no `t` keeps all five arms
`Good` (allowance two) through clock twelve. The two-arm lemma `balanced_prefix`
therefore does not extend to five arms at the same allowance. -/
theorem five_arm_obstruction (t : ℕ) :
    ¬(Good 12 (0+1*t) ∧ Good 12 (4+1*t) ∧ Good 12 (328+589*t) ∧
      Good 12 (316+1221*t) ∧ Good 12 (841+3523*t)) := by
  rintro ⟨g0,g1,g2,g3,g4⟩
  exact fin_obs ⟨t%4096,Nat.mod_lt _ (by decide)⟩ ⟨red g0,red g1,red g2,red g3,red g4⟩

theorem five_arm_multipliers_odd :
    Odd 1 ∧ Odd 589 ∧ Odd 1221 ∧ Odd 3523 := by decide

#print axioms five_arm_obstruction
end CollatzConjecture.FiveArmObstruction
