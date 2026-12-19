import Collatz.Community.Ledger.Ray29MinusSevenLadder
import Collatz.Community.Ledger.Row314SignBudget
import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Community.Ledger.Row314Ray29Level25Section

namespace CollatzConjecture.Ray29TwoPortWallet
set_option exponentiation.threshold 12000
open Function
open Ray29TwoPortSection (buyer source lowerDonor upperDonor)
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open private along from Collatz.Community.Ledger.Ray29TwoPortSection

private theorem price (t : ℕ) : old (buyer t)=L*buyer t := Row314UnitContacts.price29 t

theorem earlier (v : ℕ) :
    old (buyer (lowerDonor v)) < old (buyer (source v)) ∧
    old (buyer (upperDonor v)) < old (buyer (source v)) := by
  simp only [price]
  have marg := Ray29TwoPortSection.price_margins v
  constructor
  · exact Nat.mul_lt_mul_of_pos_left ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans_lt marg.1)
      Row314CriticalOriginal.lp
  · exact Nat.mul_lt_mul_of_pos_left ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans_lt marg.2)
      Row314CriticalOriginal.lp

/-- Both labels are anchored under the single original caller's Below. -/
theorem paid (v : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (buyer (source v))) :
    (P (buyer (source v)) ↔ P 1) ∧ (P (9*buyer (source v)-1) ↔ P 1) := by
  have use {u : ℕ} (hc : 0<u ∧ u%3≠0 ∧ (6*2^669)*u ≤ 7*buyer (source v)) : P u ↔ P 1 := by
    apply Row314SignBudget.interval inv below hc.1 hc.2.1
    rw [Row314SignBudget.price.2.2, price]
    calc
      6*(L*2^669*u) = L*((6*2^669)*u) := by ring
      _ ≤ L*(7*buyer (source v)) := Nat.mul_le_mul_left L hc.2.2
      _ = _ := by ring
  have c := Ray29TwoPortSection.coupons v
  have lo := along inv 8946 (buyer (source v))
  have hi := along inv 8906 (9*buyer (source v)-1)
  rw [Ray29TwoPortSection.source_lower] at lo
  rw [Ray29TwoPortSection.source_upper] at hi
  exact ⟨lo.trans (use c.1),hi.trans (use c.2)⟩

/-- A ladder uses the original caller's budget once. Each named ticket is bounded by the last. -/
theorem paid_ladder {P : ℕ → Prop} (inv : Inv P) (t r k q : ℕ) (hq : 0<q)
    (below : Below old P (buyer t))
    (top : Ray29MinusSevenLadder.index (r+41*k) q < t) :
    P (3^(r+41*(k+1)+131)*q-1) ↔ P (3^(r+131)*q-1) := by
  apply Ray29MinusSevenLadder.ladder inv r (k+1) q hq
  intro i hi
  have ix : Ray29MinusSevenLadder.index (r+41*i) q < t :=
    (Ray29MinusSevenLadder.monotone_index (by omega : r+41*i ≤ r+41*k)).trans_lt top
  apply below (buyer _)
  · unfold buyer; omega
  · unfold buyer; omega
  · rw [price,price]
    apply Nat.mul_lt_mul_of_pos_left _ Row314CriticalOriginal.lp
    unfold buyer
    omega

/-- The surviving lower representatives discharge the two exact original goals. -/
theorem goals : Row314RayFirstFailureCriteria.Goals ↔
    ∀ t, t%50=9 → (∀ v, t ≠ source v) → ReachesOne (buyer t) := by
  constructor
  · intro goal t _ _
    exact Row314RayFirstFailureCriteria.goals_iff.mp goal _ (by unfold buyer; omega)
  · intro keep
    apply (Row314Ray29Level25Section.goals 0).mpr
    intro k _
    change ReachesOne (buyer (9+50*k))
    by_cases hs : ∃ v, 9+50*k=source v
    · obtain ⟨v,hv⟩ := hs
      rw [hv]
      apply (Ray29TwoPortSection.labels OneFamilyChainEndToEnd.reachesOne_shortcut_invariant v).1.mpr
      apply keep
      · have h := Ray29TwoPortSection.same_section v
        rw [←hv] at h
        omega
      · exact fun u eq => (Ray29TwoPortSection.different_sheet u v).1 eq.symm
    · exact keep _ (by omega) (by simpa only [not_exists] using hs)
end CollatzConjecture.Ray29TwoPortWallet
