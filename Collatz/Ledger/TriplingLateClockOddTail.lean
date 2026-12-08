import Collatz.Ledger.TriplingG2G4NegativeReturn

namespace CollatzConjecture

open Function

set_option maxHeartbeats 500000

private theorem oddTailLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- An admissible halved base reaches the preceding negative phase. The cap
window pays for the one remaining phase edge at every depth at least nine. -/
theorem triplingLateClockOddTail_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b Y h t : ℕ} (hY : Y % 9 = 7) (ht : Odd t) (hh : 9 ≤ h)
    (hshape : Y + 1 = 2 ^ h * t) (hprice : 2 ^ 30 * Y ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (Y + 1) ↔ P Y := by
  let c := 2 ^ (h - 3) * t
  have hR : Y + 1 = 8 * c := calc
    _ = 2 ^ (3 + (h - 3)) * t := by rw [show 3 + (h - 3) = h by omega]; exact hshape
    _ = _ := by rw [pow_add]; dsimp [c]; ring
  have hc9 : c % 9 = 1 := by
    have hm : Nat.ModEq 9 (8 * c) (8 * 1) := by
      change (8 * c) % 9 = 8
      rw [← hR]
      omega
    exact hm.cancel_left_of_coprime (by decide : Nat.Coprime 9 8)
  have hcpos : 0 < c := by have := ht.pos; dsimp [c]; positivity
  have hbudget := hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hcprice : W c < W b := (hW.2.1 c).trans_lt <|
    (show 1048576 * c < 2 ^ 30 * Y by omega).trans_le hbudget
  have hpows : 2 ^ h * t = 2 * (2 ^ (h - 1) * t) := calc
    _ = 2 ^ (1 + (h - 1)) * t := by rw [show 1 + (h - 1) = h by omega]
    _ = _ := by rw [pow_add]; ring
  have hmul : 1048576 * (648 * 2 ^ (h - 1) * t) = 339738624 * (Y + 1) := by
    rw [hshape, hpows]
    ring
  have hcap : 1048576 * (648 * 2 ^ (h - 1) * t) < W b := by
    rw [hmul]
    exact (show 339738624 * (Y + 1) < 2 ^ 30 * Y by omega).trans_le hbudget
  have hloop := triplingNegativePhase_adjacentCap hp hW (j := h - 1) ht.pos (by omega) hcap hbelow
  rw [show h - 1 + 1 = h by omega] at hloop
  have hcaller := oddTailLabel hp (shortcutFork_halvings h t)
  rw [← hshape] at hcaller
  have hYshape : 2 ^ h * t - 1 = Y := by omega
  have hYpath := oddTailLabel hp (adaptive_odd_shift h t ht.pos)
  rw [hYshape] at hYpath
  have hu := adaptive_odd_shift (h - 3) (9 * t) (by have := ht.pos; positivity)
  have hpow : 3 ^ (h - 3) * (9 * t) = 3 ^ (h - 1) * t := by
    rw [show h - 1 = (h - 3) + 2 by omega, pow_add]
    ring
  rw [hpow, show 2 ^ (h - 3) * (9 * t) = 9 * c by dsimp [c]; ring] at hu
  have hcLabel : P c ↔ P t := oddTailLabel hp (shortcutFork_halvings (h - 3) t)
  exact hcaller.trans (hcLabel.symm.trans ((hbelow c hcpos hc9 hcprice).trans
    ((oddTailLabel hp hu).trans (hloop.trans hYpath.symm))))

#print axioms triplingLateClockOddTail_cofactor

end CollatzConjecture
