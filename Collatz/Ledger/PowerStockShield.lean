import Collatz.Ledger.PowerOwnerRelease
import Collatz.Ledger.PowerDepth13Money

/-!
# Replaying the direct exclusions at the restored price

Every predecessor certificate used here supplies a chain whose helpers
are accounted for in stock. A generic proof at an unspecified old
price would be insufficient for this step.
-/
namespace CollatzConjecture.PowerStockShield
open Row314CriticalTransfer (Active)
open PowerOwnerRelease (price affordable)
open PowerDepth13Paths (base rays paid2 paid3 paid4 paid5)
open PowerGate504Demand (InChart)
open Row314CommonRank (Guard parent)
open Row314TwoFamilyIndependentFootprints (Shield)
open PowerThreadPair (Marked)
open PowerThreadTernary (Covered)
open PowerTariffPaths (Funded)
open PowerDirectForest (Outside Large)
open PowerDepth13Money (Slice)
open Row314CriticalOriginal (L)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 8192
variable {h t b : ℕ}

theorem chart (c : InChart b) (sh : Shield b) : Covered b := by
  rcases PowerGate504Demand.narrow c sh with (⟨n,rfl⟩|⟨n,rfl⟩)|⟨n,rfl⟩
  · exact PowerGate504AAll.covered n
  · exact PowerGate504DAll.covered n
  exact PowerThreadLine.covered n

theorem odd {t : ℕ} (sh : Shield (base t))
    (onRay : ∃ r ∈ rays, ∃ v, t=r.1+r.2*v) : PowerThreadTernary.Covered (base t) := by
  obtain ⟨r,mem,v,rfl⟩ := onRay
  simp only [rays, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact chart (by unfold PowerGate504Demand.InChart base parent; dsimp; omega) sh
  · exact chart (by unfold PowerGate504Demand.InChart base parent; dsimp; omega) sh
  · exact paid2 PowerDepth13Mask.odd v
  · exact paid3 PowerDepth13Mask.odd v
  · exact paid4 PowerDepth13Mask.odd v
  exact paid5 PowerDepth13Mask.odd v

theorem shield (sh : Shield (parent (2^13*t))) : Covered (parent (2^13*t)) := by
  rcases PowerDepth13Shield.partition sh with ⟨u,rfl,onRay⟩|⟨u,rfl,onRay⟩
  · rw [show 2^13*(2*u)=2^14*u by ring]
    exact PowerDepth14Paths.all PowerDepth13Mask.even onRay
  exact odd sh onRay

theorem branch (act : Active price b) : Marked b ∨ Shield b := by
  obtain ⟨h,rfl,_,cb⟩:=PowerOwnerTariff.callback affordable act
  have one := (Row314CostedPointed.only_height_one cb).1
  rcases cb with ⟨base,_⟩|m
  · rcases base.1 with ⟨_,s⟩|⟨five,_⟩
    · exact .inr s
    unfold parent at one
    omega
  exact .inl m

theorem blocked (act : Active price b) (f : Funded b) :
    Marked b ∧ PowerOwnerRelease.Obstruction b := by
  obtain ⟨h,eq,gd,cb⟩:=PowerOwnerTariff.callback affordable act
  have one : b%576=82 := eq.symm ▸ (Row314CostedPointed.only_height_one cb).1
  rcases PowerOwnerRelease.stalls act with ⟨no,_⟩|⟨m,_,ob⟩
  · exact (no ((PowerOwnerRelease.exact_budget one).mp f)).elim
  exact ⟨m,ob⟩

theorem preserve (act : Active price b) : ¬Covered b := fun p =>
  p.2.1 (blocked act (PowerTariffPaths.recover p)).1

theorem outside (act : Active price b) : Outside b := by
  refine ⟨?_,fun p => preserve act (PowerDirectForest.purchase p)⟩
  intro c
  have sh:=(branch act).resolve_left (PowerGate504Demand.clear c)
  exact preserve act (chart c sh)

theorem no_shield (act : Active price (parent (2^13*t))) :
    ¬Shield (parent (2^13*t)) := fun sh => preserve act (shield sh)

theorem marked {h : ℕ} (act : Active price (parent h)) (addr : Slice (parent h)) :
    Marked (parent h) := by
  obtain ⟨u,rfl⟩:=PowerDepth13Money.at_parent.mp addr
  exact (branch act).resolve_right (no_shield act)

theorem no_funding (act : Active price b) (addr : Slice b) : ¬Funded b := by
  intro f
  have ob := (blocked act f).2
  apply (PowerOwnerRelease.obstruction_iff _).mp ob
  exact fun h gd res five edge => PowerDepth13Money.affordable h b gd res five edge addr

#print axioms chart
#print axioms odd
#print axioms shield
#print axioms branch
#print axioms blocked
#print axioms preserve
#print axioms outside
#print axioms no_shield
#print axioms marked
#print axioms no_funding
end CollatzConjecture.PowerStockShield
