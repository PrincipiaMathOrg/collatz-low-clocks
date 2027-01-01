import Collatz.Community.Ledger.CantorLockFourExclusions

/-! # Cantor lock: the `Source` callback reduces to Shield, Paid and Extra (part lean-9bb1717acc20)

On the heavy lock `h % 64 ∈ {32, 40}` (`h = 2q`, `q % 32 ∈ {16, 20}`):

* `callback_lock_generic`: for every Costed tariff, the terminal-lift callback
  `(Residual h ∧ OwnOne (parent h)) ∨ Discounted (parent h)` is
  `(F (parent h) ∧ ¬Paid h ∧ ¬Extra h) ∨ Discounted (parent h)`.
  On the lock the `h % 8 = 7` Keep branch of `Tight` is impossible, `h % 32768 ≠ 20871` and
  `¬Six h` are automatic, and `OwnOne (parent h)` holds.
* `centre_free`, `batch_free`, `added_free`: the fifteen centre-zero chains (`h ≡ 0 mod 64`), the
  191 batch callers (`parent ≢ 9298, 11602 mod 18432`) and the added family `H`
  (`parent ≡ 9010 mod 18432`) miss the lock.
* `extra_lock`: the actual `Extra` is `Cheap ∨ Splice ∨ Interior ∨ Crossed stock` on the lock.
* `callback_lock`: the actual `Source.callback` at `2q` is
  `(Shield (parent 2q) ∧ ¬Paid old (2q) ∧ ¬(Cheap ∨ Splice ∨ Interior ∨ Crossed stock)) ∨ Discounted (parent 2q)`.

Cheap, Splice and Interior have moduli `2·3^k`, so they meet the lock and remain. Crossed, Paid and
Shield are unbounded. The Seed deep cylinders are `CantorLockSourceConcrete.seed_lock`. -/

namespace CollatzConjecture.CantorLockCallback

open Row314CommonRank (parent Paid)
open Row314OwnTwoLift (OwnOne)
open ThreeHeightSixGateCertificates (value)
open CantorLockFourExclusions (Lock)
open private Callback Extra H stock Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem own_lock {h : ℕ} (lock : Lock h) : OwnOne (parent h) := by
  have l : h % 64 = 32 ∨ h % 64 = 40 := lock
  show (82+288*h) % 576 = 82 ∧ (82+288*h) % 147456 ≠ 65170
  omega

theorem six_lock {h : ℕ} (lock : Lock h) : ¬Row314CompSixCuts.Six h := by
  have l : h % 64 = 32 ∨ h % 64 = 40 := lock
  rintro ⟨t, e|e|e|e|e|e⟩ <;> omega

theorem callback_lock_generic {s : ℕ} {fee : ℕ → ℕ} {F Keep X : ℕ → Prop} {h : ℕ} (lock : Lock h) :
    Row314CostlyTerminalLift.Callback (Row314CostedPointed.Residual s fee F Keep X)
      (Row314CostedPointed.Discounted s fee F Keep X) h ↔
    (F (parent h) ∧ ¬Paid (Row314CostedPointed.oldWeight s fee) h ∧ ¬X h) ∨
      Row314CostedPointed.Discounted s fee F Keep X (parent h) := by
  have l : h % 64 = 32 ∨ h % 64 = 40 := lock
  constructor
  · rintro (⟨⟨tight, -, -, unpaid, extra⟩, -⟩ | d)
    · left
      rcases tight with ⟨-, f⟩ | ⟨odd, -⟩
      · exact ⟨f, unpaid, extra⟩
      · exact absurd odd (by omega)
    · exact Or.inr d
  · rintro (⟨f, unpaid, extra⟩ | d)
    · exact Or.inl ⟨⟨Or.inl ⟨by omega, f⟩, by omega, six_lock lock, unpaid, extra⟩, own_lock lock⟩
    · exact Or.inr d

theorem centre_free {h : ℕ} (lock : Lock h) : ¬Row314CentreZeroConcrete.Covered h := by
  have l : h % 64 = 32 ∨ h % 64 = 40 := lock
  rintro (⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩)
  · have e' : h = 0+302231454903657293676544*z := e; omega
  · have e' : h = 0+36893488147419103232*z := e; omega
  · have e' : h = 0+15564440312192434176*z := e; omega
  · have e' : h = 10376293541461622784+15564440312192434176*z := e; omega
  · have e' : h = 20752587082923245568+46693320936577302528*z := e; omega
  · have e' : h = 5188146770730811392+46693320936577302528*z := e; omega
  · have e' : h = 36317027395115679744+46693320936577302528*z := e; omega
  · have e' : h = 2305843009213693952+5188146770730811392*z := e; omega
  · have e' : h = 87622034350120370176+124515522497539473408*z := e; omega
  · have e' : h = 4611686018427387904+124515522497539473408*z := e; omega
  · have e' : h = 295147905179352825856+373546567492618420224*z := e; omega
  · have e' : h = 46116860184273879040+373546567492618420224*z := e; omega
  · have e' : h = 170632382681813352448+373546567492618420224*z := e; omega
  · have e' : h = 288230376151711744+648518346341351424*z := e; omega
  · have e' : h = 144115188075855872+648518346341351424*z := e; omega

theorem batch_residues : Row314DirectChainPriceTable.batch.all (fun C =>
    decide (C.caller.constant % 18432 ≠ 9298 ∧ C.caller.constant % 18432 ≠ 11602 ∧
      C.caller.slope % 18432 = 0)) = true := by decide +kernel

theorem batch_free {h : ℕ} (lock : Lock h) : ¬Row314BatchPointed.BatchCovered h := by
  have l : h % 64 = 32 ∨ h % 64 = 40 := lock
  rintro ⟨C, mem, z, e⟩
  obtain ⟨a, b, c⟩ := of_decide_eq_true (List.all_eq_true.mp batch_residues C mem)
  have m : (C.caller.slope*z) % 18432 = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero c) z)
  change 82+288*h = C.caller.constant + C.caller.slope*z at e
  generalize C.caller.slope*z = X at e m
  omega

theorem added_free {h : ℕ} (lock : Lock h) : ¬H h := by
  have l : h % 64 = 32 ∨ h % 64 = 40 := lock
  rintro ⟨j, e⟩
  change 82+288*h = 8683214126995215154 + 398899581594900627456*(29990+131072*j) at e
  omega

/-- On the lock, the actual `Extra` is its four lock-compatible pieces. -/
theorem extra_lock {h : ℕ} (lock : Lock h) :
    Extra h ↔ Row314CheapOne.Cheap h ∨ Row314CheapOneSplice.Splice h ∨
      Row314JointInterior.Interior h ∨ Row314PaidCrossed.Crossed stock h := by
  have l : h % 64 = 32 ∨ h % 64 = 40 := lock
  constructor
  · rintro (((ch | sp | it | ⟨v, e, -⟩) | cz | bc) | hh | cr)
    · exact Or.inl ch
    · exact Or.inr (Or.inl sp)
    · exact Or.inr (Or.inr (Or.inl it))
    · exact absurd e (by omega)
    · exact absurd cz (centre_free lock)
    · exact absurd bc (batch_free lock)
    · exact absurd hh (added_free lock)
    · exact Or.inr (Or.inr (Or.inr cr))
  · rintro (ch | sp | it | cr)
    · exact Or.inl (Or.inl (Or.inl ch))
    · exact Or.inl (Or.inl (Or.inr (Or.inl sp)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl it))))
    · exact Or.inr (Or.inr cr)

/-- **The Cantor-lock callback**: the actual `Source.callback` at `2q`. -/
theorem callback_lock {q : ℕ} (hq : q % 32 = 16 ∨ q % 32 = 20) :
    Callback (2*q) ↔
    (Row314TwoFamilyIndependentFootprints.Shield (parent (2*q)) ∧
      ¬Paid (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (2*q) ∧
      ¬(Row314CheapOne.Cheap (2*q) ∨ Row314CheapOneSplice.Splice (2*q) ∨
        Row314JointInterior.Interior (2*q) ∨ Row314PaidCrossed.Crossed stock (2*q))) ∨
      Discounted (parent (2*q)) := by
  have lock : Lock (2*q) := by
    show (2*q) % 64 = 32 ∨ (2*q) % 64 = 40
    omega
  have g := callback_lock_generic (s:=Row314FootRank.high) (fee:=Row314TwoFamilyIndependentPointed.fee)
    (F:=Row314TwoFamilyIndependentFootprints.Shield) (Keep:=Row314TwoFamilyIndependentPointed.Keep)
    (X:=Extra) lock
  rw [extra_lock lock] at g
  exact g

#print axioms callback_lock_generic
#print axioms batch_free
#print axioms extra_lock
#print axioms callback_lock
end CollatzConjecture.CantorLockCallback
