import Collatz.Community.Ledger.Row314D7Floor
import Collatz.Community.Ledger.Row314D7Explicit
import Collatz.Community.Ledger.Row314D7Book
import Collatz.Community.Ledger.Row314D7Rays

/-!
# Joint row 7 reduction with a second inline chart and both-helper payments

The explicit witness outside the five-receipt family does not assert
nonmembership in any semantic payment predicate. The reductions below
retain those predicates, at the rank used by each reduction.
-/

set_option maxHeartbeats 16000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.Row314D7InteriorSibling

open ThreeHeightSixGateCertificates (Avoids value)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private cheapCells spliceCells from Collatz.Community.Ledger.Row314ShieldOutsideAtMiddle

private theorem index_eq (z : ℕ) : Row314D7Explicit.index (parameter z) = index z := by
  unfold Row314D7Explicit.index parameter index
  norm_num <;> omega

theorem explicit (z : ℕ) : Row314ShieldFloor.Explicit' (index z) := by
  rw [← index_eq]
  apply (Row314D7Explicit.explicit_iff _).mpr
  refine ⟨?_, ?_⟩
  · have h := shield z
    rw [row7] at h
    exact h
  · have ok : (cheapCells ++ spliceCells).all
        (fun c => decide (Avoids 132818586 (2^81*3^6) c.2 c.1)) = true := by decide +kernel
    apply List.all_eq_true.mpr
    intro c mem
    have off := of_decide_eq_true (List.all_eq_true.mp ok c mem)
    apply decide_eq_true
    change Row314D7Explicit.index (parameter z) % c.2 ≠ c.1
    rw [index_eq]
    exact avoids_at off z

end CollatzConjecture.Row314D7InteriorSibling

namespace CollatzConjecture.Row314D7Extended

open Row314D7Floor (W FullSuite Residual)
open Row314D7Shield (Added Splus)
open Row314TariffBottom (parent Goal Purchases Sparse)
open Row314ShieldFloor (Kept' joint)
open Row314TwoFamilyIndependentFootprints (Shield)
open Original54CrossedRank (Swapped)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem outside {t : ℕ} (phase : t % 16 ≠ 12) :
    ¬Row314D7Full.Cut (Row314D7Explicit.index t) ∧
      ¬Row314D7Rank.Cut (Row314D7Explicit.index t) := by
  have off : ¬Row314D7Full.Cut (Row314D7Explicit.index t) := by
    rw [Row314D7Floor.full_cut_iff_mod]
    unfold Row314D7Explicit.index
    omega
  refine ⟨off,fun hit => ?_⟩
  obtain ⟨u,eq⟩ := (Row314D7Floor.rank_cut_subset hit).resolve_left off
  have even := Row314D7Explicit.index_even t
  unfold Row314D22AtCaller.index at eq
  omega

open Row314D7InteriorSibling (index parameter)
theorem sibling_wider (z : ℕ) :
    Row314ShieldFloor.Explicit' (index z) ∧
      ¬Row314D7Full.Cut (index z) ∧ ¬Row314D7Rank.Cut (index z) := by
  refine ⟨Row314D7InteriorSibling.explicit z,?_⟩
  have phase := Row314D7InteriorSibling.outside_full z
  have ix : Row314D7Explicit.index (parameter z) = index z := by
    unfold Row314D7Explicit.index parameter index
    norm_num <;> omega
  rw [← ix]
  exact outside (by omega)

def Inline (L h : ℕ) : Prop := FullSuite L h ∨ Row314D7InteriorSibling.Cut h

theorem inline_purchases {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (joint L) Shield Kept' (Inline L) P := by
  have prior := Row314D7Floor.full_purchases (L:=L) inv
  refine ⟨prior.six,prior.one,prior.five,prior.legacy,?_⟩
  intro h hit live
  rcases hit with old|new
  · exact prior.extra h old live
  · exact Row314D7InteriorSibling.goal inv L new

theorem open_steps_iff_inline {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (joint L) Shield Kept' (Inline L) ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big
    (Row314ShieldFloor.protected_tariff Row314MiddleFootprints.Allowed) (inline_purchases invariant)

def Extra (L : ℕ) (U : ℕ → ℕ) (h : ℕ) : Prop := Inline L h ∨ Swapped U (parent h)

/-- A generic way to retain all crossed purchases on the current rank. -/
theorem with_crossed {L : ℕ} {U : ℕ → ℕ} {F P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Purchases U F Kept' (Inline L) P) :
    Purchases U F Kept' (Extra L U) P := by
  refine ⟨prior.six,prior.one,prior.five,prior.legacy,?_⟩
  intro h hit live
  rcases hit with old|cross
  · exact prior.extra h old live
  · exact Original54CrossedRank.buy inv cross

theorem discounted {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (W L) Splus Kept' (Extra L (W L)) P :=
  with_crossed inv (Row314D7Floor.lift_purchases inv (inline_purchases (L:=L) inv))

theorem open_steps_iff_book {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Sparse (W L) Splus Kept'
      (fun h => Extra L (W L) h ∨ Row314D7Book.Cut h) ReachesOne :=
  (Row314TariffBottom.open_steps_iff_sparse big
    (Row314ShieldFloorDiscount.protected_tariff (A:=Added)
      (fun _ hit => Row314D7Shield.added_phase hit))
    (discounted (L:=L) invariant)).trans (Row314D7Book.sparse_iff invariant L)

theorem sparse_iff_residual {U : ℕ → ℕ} {L : ℕ} {F P Cut : ℕ → Prop} :
    Sparse U F Kept' (fun h => Extra L U h ∨ Cut h) P ↔
      ∀ h, Residual L U F h → ¬Row314D7InteriorSibling.Cut h → ¬Cut h → Goal U P h := by
  constructor
  · intro resolve h core off none
    obtain ⟨tight,sp,six,unpaid,out,uncrossed⟩ := core
    apply resolve h tight sp six unpaid
    rintro (((earlier|sibling)|cross)|other)
    · exact out earlier
    · exact off sibling
    · exact uncrossed cross
    · exact none other
  intro resolve h tight sp six unpaid out
  exact resolve h ⟨tight,sp,six,unpaid,fun prior => out (.inl (.inl (.inl prior))),
    fun cross => out (.inl (.inr cross))⟩
    (fun sibling => out (.inl (.inl (.inr sibling)))) (fun other => out (.inr other))

theorem open_steps_iff_residual {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Residual L (W L) Splus h → ¬Row314D7InteriorSibling.Cut h →
        ¬Row314D7Book.Cut h → Goal (W L) ReachesOne h :=
  (open_steps_iff_book big).trans sparse_iff_residual

#print axioms sibling_wider
#print axioms open_steps_iff_inline
#print axioms open_steps_iff_residual
end CollatzConjecture.Row314D7Extended
