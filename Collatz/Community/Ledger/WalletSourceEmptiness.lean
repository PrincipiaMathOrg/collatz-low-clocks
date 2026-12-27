import Collatz.Community.Ledger.WalletGlobalMarkFailure
namespace CollatzConjecture.WalletSourceEmptiness
open Row314CommonRank (parent Paid)
open Row314ResidualBuyerRank (Source)
open Row314PrepaidFrontier (old)
open RayFortyClass1841 (Mark)
open WalletFirstOriginalFloor (first)
open WalletGlobalMarkFailure (cheap left right)
open Row314BatchRetainedShield (stock K)
open Row314TwoFamilyIndependentFootprints (Shield)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
private theorem shield_pay {h : ℕ} (one : (parent h)%576=82) (sh : Shield (parent h))
    (nm : ¬Mark Extra (parent h))
    (l : ShortcutReachesOne (parent h)) (r : ShortcutReachesOne (9*parent h-1)) : Paid old h :=by
  classical
  have bound : old first≤K*stock first:=Row314BatchMixedPrice.ceiling Extra first
  rw [cheap] at bound
  have rate : old (parent h)=K*(2^30*parent h):=
    (Row314CostlyTerminalLift.at_retained nm).trans (congrArg (K*·) (shield_stock one sh))
  have fit : first<2^30*parent h:=by unfold first parent;omega
  obtain ⟨i,li⟩:=l;obtain ⟨j,rj⟩:=r
  refine Or.inr (Or.inr (Or.inl ⟨first,by decide,by decide,?_,⟨i,46,li.trans left.symm⟩,⟨j,130,rj.trans right.symm⟩⟩))
  rw [rate];exact bound.trans_lt (Nat.mul_lt_mul_of_pos_left fit (Nat.succ_pos _))

/-- A residual caller names a genuinely nonterminating positive trajectory.
The alternatives retain the physical number responsible rather than just denying the conjecture. -/
theorem witness {h : ℕ} (s : Source h) :
    (¬ShortcutReachesOne (parent h) ∨ ¬ShortcutReachesOne (9*parent h-1)) ∨
    ∃ g,Row314CostedPointed.terminal g (parent h) ∧
      (¬ShortcutReachesOne (parent g) ∨ ¬ShortcutReachesOne (9*parent g-1)) :=by
  by_cases m : Mark Extra (parent h)
  · exact Or.inr (WalletGlobalMarkFailure.witness m)
  have sh : Shield (parent h):=by
    rcases s.stalled with ⟨_,sh⟩|⟨hm,_⟩
    · exact sh
    · exact (m hm).elim
  left;by_contra! both
  exact s.crossed (Or.inl (shield_pay (Row314CostedPointed.only_height_one s.callback).1 sh m both.1 both.2))

theorem obstruction {h : ℕ} (s : Source h) : ∃ n,0<n ∧ ¬ReachesOne n :=by
  have lift {n : ℕ} (pos : 0<n) (bad : ¬ShortcutReachesOne n) : ∃ x,0<x ∧ ¬ReachesOne x :=
    ⟨n,pos,fun good=>bad ((reachesOne_iff_shortcut n).mp good)⟩
  rcases witness s with (a|a)|⟨g,_,a|a⟩
  all_goals exact lift (by unfold parent;omega) a

theorem empty_iff : (∀ h,¬Source h) ↔ NoNontrivialCycle ∧ NoDivergentOrbit :=by
  constructor
  · intro empty
    apply Row314ResidualBuyerRank.open_steps_iff.mpr
    intro h s
    exact (empty h s).elim
  · intro both h s
    obtain ⟨n,pos,bad⟩:=obstruction s
    exact bad (collatz_of_open_steps both.1 both.2 n pos)
#print axioms witness
#print axioms obstruction
#print axioms empty_iff
end CollatzConjecture.WalletSourceEmptiness
