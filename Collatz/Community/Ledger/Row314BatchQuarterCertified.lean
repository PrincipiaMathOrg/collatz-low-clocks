import Collatz.Community.Ledger.Row314BatchQuarterTransport
import Collatz.Community.Ledger.Row314CompFiveChildAudit
import Collatz.Community.Ledger.Row314CompFiveLocateAvoidChapter1

namespace CollatzConjecture.Row314BatchQuarterCertified

open Row314CommonRank (parent Guard Paid Below)
open Row314BatchPointed (Discounted Callback weight)
open Row314BatchQuarterTransport (Child)
open ThreeLowPairRank (Q)

/-- The entire short physical residue cylinder misses the selected graph,
and therefore misses the discount set even before testing stock affordability. -/
theorem unmarked_mod {c : ℕ} (residue : c % 169869312 = 143522002) : ¬ Discounted c := by
  intro marked
  obtain ⟨_,h,_,_,_,terminal,_⟩ := marked
  obtain ⟨z,selected,used,_⟩ := terminal
  have legal := Row314CompFiveLocateAvoid.pick_child_safe (h/8) selected
  have miss := Row314GraphModularAvoid.safe Row314CompFiveChildAudit.audit used legal
  apply miss
  change c%169869312 = 143522002%169869312
  exact residue

theorem child_unmarked {h : ℕ} (hit : Child h) : ¬ Discounted (parent h) := by
  obtain ⟨s,_,eq⟩ := hit
  apply unmarked_mod
  rw [eq]
  omega

theorem child_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : ℕ} (child : Child h) (below : Below weight P (parent h)) : Q P (parent h) :=
  Row314BatchQuarterTransport.child_pay inv child (child_unmarked child) below

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬ Paid weight h → ¬ Row314BatchSeedCriterion.Covered h →
    ¬ Child h → Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} :
    Row314BatchQuarterTransport.Remaining P ↔ Remaining P := by
  constructor
  · intro prior h guard callback unpaid seed outside below
    exact prior h guard callback unpaid seed (fun hit => outside hit.1) below
  · intro rest h guard callback unpaid seed outside below
    exact rest h guard callback unpaid seed
      (fun child => outside ⟨child,child_unmarked child⟩) below

theorem collatz_iff : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining ReachesOne :=
  Row314BatchQuarterTransport.collatz_iff.trans remaining_iff

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchQuarterTransport.open_steps_iff.trans remaining_iff

#print axioms child_unmarked
#print axioms open_steps_iff

end CollatzConjecture.Row314BatchQuarterCertified
