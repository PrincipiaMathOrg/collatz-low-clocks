import Collatz.Community.Ledger.Row314DirectFullAudit
import Collatz.Community.Ledger.Row314DirectFullSelected
import Collatz.Community.Ledger.Row314DirectCrossedTable

namespace CollatzConjecture.Row314DirectFullLocalization

open Row314DirectShieldCrossings (Root)
open Row314DirectCrossedTable (TerminalPhase terminalRays)
open Row314DirectFullGroups (Group groups Hit bad)
open Row314GraphModularAvoid (In Ray)
open Row314BatchPointed (Discounted weight)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def region : Root → Group
  | .row6 => Row314DirectFullGroups.row6
  | .row29 => Row314DirectFullGroups.row29
  | .row31 => Row314DirectFullGroups.row31
  | .row35 => Row314DirectFullGroups.row35
  | .row40 => Row314DirectFullGroups.row40

private theorem listed (f : Root) : region f ∈ groups := by
  cases f <;> simp [region,groups]

private theorem form (f : Root) (v : ℕ) : f.buyer v=(region f).base+(region f).stride*v := by
  cases f <;> simp only [Root.buyer,Root.p,Root.seed,Root.stride,region,
    Row314DirectFullGroups.row6,Row314DirectFullGroups.row29,Row314DirectFullGroups.row31,
    Row314DirectFullGroups.row35,Row314DirectFullGroups.row40] <;> omega

private def Classifies (f : Root) (a m : ℕ) : Prop :=
  ∀ t, TerminalPhase f (a+m*t) ∨ Hit (f.buyer (a+m*t))

private theorem source_leaf {f a m} (ok : (a,m) ∈ (region f).classes) : Classifies f a m := by
  intro t
  right
  refine ⟨region f,listed f,(a,m),ok,?_⟩
  let g := region f
  change f.buyer (a+m*t) % (g.stride*m) = (g.base+g.stride*a) % (g.stride*m)
  have eq : f.buyer (a+m*t)=(g.base+g.stride*a)+(g.stride*m)*t := by
    rw [form]; dsimp only [g]; ring
  rw [eq,Nat.add_mul_mod_self_left]

private theorem terminal_leaf {f a m} (ok : (terminalRays f).any
    (fun s => decide (s.2 ∣ m ∧ In s a))=true) : Classifies f a m := by
  obtain ⟨s,mem,test⟩ := List.any_eq_true.mp ok
  obtain ⟨dv,phase⟩ := of_decide_eq_true test
  intro t
  left
  refine ⟨s,mem,?_⟩
  have zero : Nat.ModEq s.2 (m*t) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv t)
  exact (show Nat.ModEq s.2 (a+m*t) a by simpa only [Nat.add_zero] using zero.add_left a).trans phase

private theorem split2 {f a m} (even : Classifies f a (m*2))
    (odd : Classifies f (a+m) (m*2)) : Classifies f a m := by
  intro t
  have decomp := Nat.mod_add_div t 2
  rcases show t=2*(t/2) ∨ t=1+2*(t/2) by omega with h|h
  · have eq : a+m*t=a+(m*2)*(t/2) := by
      calc
        _ = _ := congrArg (fun n => a+m*n) h
        _ = _ := by ring
    rw [eq]
    exact even (t/2)
  · have eq : a+m*t=(a+m)+(m*2)*(t/2) := by
      calc
        _ = _ := congrArg (fun n => a+m*n) h
        _ = _ := by ring
    rw [eq]
    exact odd (t/2)

private theorem split3 {f a m} (zero : Classifies f a (m*3))
    (one : Classifies f (a+m) (m*3)) (two : Classifies f (a+2*m) (m*3)) :
    Classifies f a m := by
  intro t
  have decomp := Nat.mod_add_div t 3
  rcases show t=3*(t/3) ∨ t=1+3*(t/3) ∨ t=2+3*(t/3) by omega with h|h|h
  · have eq : a+m*t=a+(m*3)*(t/3) := by
      calc
        _ = _ := congrArg (fun n => a+m*n) h
        _ = _ := by ring
    rw [eq]
    exact zero (t/3)
  · have eq : a+m*t=(a+m)+(m*3)*(t/3) := by
      calc
        _ = _ := congrArg (fun n => a+m*n) h
        _ = _ := by ring
    rw [eq]
    exact one (t/3)
  · have eq : a+m*t=(a+2*m)+(m*3)*(t/3) := by
      calc
        _ = _ := congrArg (fun n => a+m*n) h
        _ = _ := by ring
    rw [eq]
    exact two (t/3)

-- BEGIN exact partition
private theorem total6 : Classifies .row6 0 1 :=
  (split2 (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (terminal_leaf (by decide +kernel)) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel))))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))

private theorem total29 : Classifies .row29 0 1 :=
  (source_leaf (by decide +kernel))

private theorem total31 : Classifies .row31 0 1 :=
  (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split3 (split3 (terminal_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel)))))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split3 (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (split3 (split3 (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (split3 (source_leaf (by decide +kernel)) (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (terminal_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split3 (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (split3 (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (split3 (split3 (split3 (terminal_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)))))) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel)))))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))))) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (split3 (source_leaf (by decide +kernel)) (split3 (source_leaf (by decide +kernel)) (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (terminal_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel)))) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (terminal_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (split3 (split3 (terminal_leaf (by decide +kernel)) (terminal_leaf (by decide +kernel)) (terminal_leaf (by decide +kernel))) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)))) (split3 (terminal_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)))))))))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel)))))))))) (source_leaf (by decide +kernel)))

private theorem total35 : Classifies .row35 0 1 :=
  (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split3 (split3 (source_leaf (by decide +kernel)) (terminal_leaf (by decide +kernel)) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split3 (source_leaf (by decide +kernel)) (terminal_leaf (by decide +kernel)) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel)))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel)))) (split2 (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split3 (source_leaf (by decide +kernel)) (terminal_leaf (by decide +kernel)) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (source_leaf (by decide +kernel)) (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split2 (split2 (split2 (source_leaf (by decide +kernel)) (split2 (split3 (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (terminal_leaf (by decide +kernel))) (split3 (terminal_leaf (by decide +kernel)) (source_leaf (by decide +kernel)) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))))))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))))) (source_leaf (by decide +kernel)))))) (source_leaf (by decide +kernel)))) (source_leaf (by decide +kernel))) (source_leaf (by decide +kernel))))))))

private theorem total40 : Classifies .row40 0 1 :=
  (source_leaf (by decide +kernel))
-- END exact partition

theorem classified (f : Root) (v : ℕ) : TerminalPhase f v ∨ Hit (f.buyer v) := by
  have total : Classifies f 0 1 := by
    cases f with
    | row6 => exact total6
    | row29 => exact total29
    | row31 => exact total31
    | row35 => exact total35
    | row40 => exact total40
  simpa only [Nat.one_mul,Nat.zero_add] using total v

theorem unmarked_of_hit {c : ℕ} (hit : Hit c) : ¬ Discounted c := by
  rintro ⟨_,_,_,_,_,⟨z,selected,used,_⟩,_⟩
  exact Row314DirectFullAudit.safe used (Row314DirectFullSelected.pick_safe _ selected) hit

/-- A discounted caller must be on a listed physical terminal phase. -/
theorem localized {f v} (marked : Discounted (f.buyer v)) : TerminalPhase f v :=
  (classified f v).resolve_right (fun hit => unmarked_of_hit hit marked)

theorem stock_below {f v} {P : ℕ → Prop} (outside : ¬ TerminalPhase f v)
    (below : Row314CommonRank.Below weight P (f.buyer v)) :
    Row314CommonRank.Below Row314BatchQuarterTransport.stock P (f.buyer v) :=
  Row314BatchQuarterTransport.stock_below (fun mark => outside (localized mark)) below

/-- This applies to certified crossings at arbitrary bit depth. -/
theorem purchase {f r k j} (ok : Row314DirectShieldCrossings.Certified f r k j) (z : ℕ)
    (outside : ¬ TerminalPhase f (r+2^k*z)) : Original54CrossedRank.Swapped weight
      (f.buyer (r+2^k*z)) :=
  Row314DirectShieldCrossings.purchase_batch ok z (fun mark => outside (localized mark))

#print axioms classified
#print axioms localized
#print axioms stock_below
#print axioms purchase
end CollatzConjecture.Row314DirectFullLocalization
