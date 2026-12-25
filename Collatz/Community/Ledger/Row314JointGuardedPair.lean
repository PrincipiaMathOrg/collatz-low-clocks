import Collatz.Community.Ledger.Row314JointPhysicalCharges

/- [lean-e] Joint Guarded pair of small preimages excludes a physical
Mark issuer (lean-00a334b6242f), applying the uniform implication of
n-33c656a2c6. Meets x z means the shortcut orbit of x reaches z.
Beta/Step identification NOT established; Collatz not proved. -/

namespace CollatzConjecture.Row314JointGuardedPair

open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Base)
open Row314JointPhysicalCharges (SparsePrior interval_of_prior)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- The shortcut orbit of `x` meets `z`. -/
def Meets (x z : ℕ) : Prop := ∃ k, shortcutStep^[k] x = z

theorem reachesOne_of_meets {x z : ℕ} (hx : ReachesOne x)
    (hm : Meets x z) : ReachesOne z := by
  obtain ⟨k, hk⟩ := hm
  induction k generalizing x with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      exact hk ▸ hx
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      exact ih ((OneFamilyChainEndToEnd.reachesOne_shortcut_invariant x).mp hx) hk

/-- Joint Guarded pair exclusion: under Guard, Base Extra, phase and
SparsePrior B, two positive small preimages (393218 * x ≤ B,
393218 * y ≤ B) cannot meet `parent h` and `9 * parent h - 1`
respectively. This is the uniform core of the 484 incidence
exclusions in joint MarkedRows (n-33c656a2c6). -/
theorem joint_guarded_pair_excludes {h B x y : ℕ}
    (gd : Guard h) (res : Base Extra h) (phase : h % 8 = 7)
    (prior : SparsePrior B)
    (hx : 0 < x) (hy : 0 < y)
    (hxb : 393218 * x ≤ B) (hyb : 393218 * y ≤ B)
    (hmx : Meets x (parent h)) (hmy : Meets y (9 * parent h - 1)) :
    False := by
  have hpx : ReachesOne (parent h) :=
    reachesOne_of_meets (interval_of_prior prior hx hxb) hmx
  have hpy : ReachesOne (9 * parent h - 1) :=
    reachesOne_of_meets (interval_of_prior prior hy hyb) hmy
  exact Row314RelayCrown.block gd res phase hpx hpy

/-- Contrapositive form: at most one of the two arms can be met by a
small preimage under SparsePrior. -/
theorem not_both_arms_met {h B x y : ℕ}
    (gd : Guard h) (res : Base Extra h) (phase : h % 8 = 7)
    (prior : SparsePrior B)
    (hx : 0 < x) (hy : 0 < y)
    (hxb : 393218 * x ≤ B) (hyb : 393218 * y ≤ B) :
    ¬ (Meets x (parent h) ∧ Meets y (9 * parent h - 1)) := by
  rintro ⟨hmx, hmy⟩
  exact joint_guarded_pair_excludes gd res phase prior hx hy hxb hyb hmx hmy

/-- If the lower arm is met by a small preimage, the upper arm is not
met by any small preimage. -/
theorem upper_not_met_of_lower_met {h B x y : ℕ}
    (gd : Guard h) (res : Base Extra h) (phase : h % 8 = 7)
    (prior : SparsePrior B)
    (hx : 0 < x) (hy : 0 < y)
    (hxb : 393218 * x ≤ B) (hyb : 393218 * y ≤ B)
    (hmx : Meets x (parent h)) :
    ¬ Meets y (9 * parent h - 1) :=
  fun hmy =>
    joint_guarded_pair_excludes gd res phase prior hx hy hxb hyb hmx hmy

/-- If the upper arm is met by a small preimage, the lower arm is not
met by any small preimage. -/
theorem lower_not_met_of_upper_met {h B x y : ℕ}
    (gd : Guard h) (res : Base Extra h) (phase : h % 8 = 7)
    (prior : SparsePrior B)
    (hx : 0 < x) (hy : 0 < y)
    (hxb : 393218 * x ≤ B) (hyb : 393218 * y ≤ B)
    (hmy : Meets y (9 * parent h - 1)) :
    ¬ Meets x (parent h) :=
  fun hmx =>
    joint_guarded_pair_excludes gd res phase prior hx hy hxb hyb hmx hmy

#print axioms reachesOne_of_meets
#print axioms joint_guarded_pair_excludes
#print axioms not_both_arms_met

end CollatzConjecture.Row314JointGuardedPair
