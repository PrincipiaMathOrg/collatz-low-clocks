import Collatz.Community.Ledger.WalletUnifiedResidual

namespace CollatzConjecture.WalletResidue532

open WalletFiveEqualRank (Q)
open private label from Collatz.Community.Ledger.WalletReciprocalReplacement

private theorem caller_excluded {d a s : ℕ} (hd : d % 576 = 532)
    (hs : 576 ∣ s) (ha : a % 576 ≠ 532) : d % s ≠ a :=
  fun he => ha (he ▸ (Nat.mod_mod_of_dvd d hs).trans hd)

private theorem ticket_false {d : ℕ} (hd : d % 576 = 532) :
    WalletUniformScale.ticket d = false := by
  delta WalletUniformScale.ticket WalletScaledReceipts.book WalletScaledReceipts.Caller
    WalletScaledReceipts.r0 WalletScaledReceipts.r1 WalletScaledReceipts.r2
  simpa using
    (show d % 39582418599936 ≠ 19252 ∧ d % 5188146770730811392 ≠ 9595 ∧
      d % 664082786653543858176 ≠ 12754 from
      ⟨caller_excluded hd (by decide) (by decide), caller_excluded hd (by decide) (by decide),
        caller_excluded hd (by decide) (by decide)⟩)

private theorem test_eq_caller (r : WalletScaledReceipts.Ticket) (d : ℕ) :
    WalletScaledReceipts.Test r (64*d) = WalletScaledReceipts.Caller r d := by
  delta WalletScaledReceipts.Test WalletScaledReceipts.Caller
  simp [Nat.mul_mod_mul_left, Nat.mul_left_cancel_iff (by decide : 0 < 64)]

private theorem native_excluded {d : ℕ} (hd : d % 576 = 532) (h : ℕ) :
    d ≠ WalletNativeAffordable.b h := by
  delta WalletNativeAffordable.b WalletFifteenGap.B
  omega

private theorem literal_excluded {d : ℕ} (hd : d % 576 = 532) (t : ℕ) :
    d ≠ WalletLiteralReciprocal.b t := by
  delta WalletLiteralReciprocal.b
  omega

/-- On the row used by the distant-window lists, a nonresidual caller is paid
by ordinary shortcut checks, without any agreement-below hypothesis. -/
theorem nonresidual (J : ℕ → ℕ) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {d : ℕ} (hd : d % 576 = 532)
    (hres : ¬ WalletUnifiedResidual.Residual J d) : Q P d := by
  have hpos : 0 < d := by omega
  have haccept : WalletUniformScale.accepts J d = true :=
    Bool.eq_true_of_ne_false fun h => hres
      ⟨hpos, by omega, Or.inl (by omega), h, ticket_false hd,
        fun t _ => native_excluded hd t, literal_excluded hd⟩
  obtain ⟨hmark, hright⟩ := Bool.and_eq_true_iff.mp haccept
  have hbook : WalletScaledReceipts.book.any (fun r => WalletScaledReceipts.Test r (64*d)) = false := by
    simpa only [test_eq_caller] using
      (show WalletScaledReceipts.book.any (fun r => WalletScaledReceipts.Caller r d) = false from
        ticket_false hd)
  change ((decide ((64*d) % 576 = 64) &&
    WalletFifteenGap.check (J ((64*d) / 64)) (64*d) (9*(64*d)-1)) ||
    WalletScaledReceipts.book.any (fun r => WalletScaledReceipts.Test r (64*d))) = true at hmark
  simp only [hbook, Bool.or_false, Bool.and_eq_true_iff,
    Nat.mul_div_cancel_left d (by decide : 0 < 64)] at hmark
  exact
    let left : P (64*d) ↔ P d := by
      simpa only [WalletUniformScale.lower] using label hp 6 (64*d)
    let right : P (9*(64*d)-1) ↔ P (6561*d-1) := by
      simpa only [WalletUniformScale.upper d hpos] using label hp 6 (9*(64*d)-1)
    left.symm.trans ((WalletFifteenGap.sound hp hmark.2).trans
      (right.trans (WalletFifteenGap.sound hp hright).symm))

#print axioms nonresidual

end CollatzConjecture.WalletResidue532
