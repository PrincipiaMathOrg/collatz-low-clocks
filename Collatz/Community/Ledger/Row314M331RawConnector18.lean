import Collatz.Community.Ledger.Row314M331FourSeals

namespace CollatzConjecture.Row314M331RawConnector18
open Row314M331MiddleDonor (owner issuer stock)
open Row314M331FourSeals (Seal donor)
open Row314CommonRank (Paid)
open private segment from Collatz.Community.Ledger.Row314M331PairedReturn
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

/-- Any actual pair of contacts from a registered terminal with sufficient stock pays. -/
theorem pay_contacts (z : Seal) (t s h : ℕ)
    (lo : shortcutStep^[h] (donor z t) = owner s)
    (hi : shortcutStep^[h] (9*donor z t-1) = 9*owner s-1)
    (price : 2^30*donor z t < 2^65*owner s) : Paid stock (issuer s) := by
  apply Or.inr; apply Or.inr; apply Or.inl
  rw [Row314M331MiddleDonor.parent_issuer]
  refine ⟨donor z t, by cases z <;> dsimp [donor] <;> omega,
    by cases z <;> dsimp [donor] <;> omega, ?_, ⟨0,h,lo.symm⟩, ⟨0,h,hi.symm⟩⟩
  exact (Row314M331FourSeals.actual_stock z t).trans_lt
    (price.trans_le (Row314M331MiddleDonor.owner_budget _))

abbrev phase (n : ℕ) := 8799377149148295+3^34*n
abbrev helper (n : ℕ) := 11917537461550368557171265682+22586932494204544098106343424*n
abbrev ticket (n : ℕ) := 2320540164857+4398046511104*n

theorem contacts_low (n : ℕ) : shortcutStep^[48] (helper n) = owner (phase n) := by
  change shortcutStep^[48] (11917537461550368557171265682+22586932494204544098106343424*n) = _
  rw [show 48=32+16 by decide, Function.iterate_add_apply, segment 16 11917537461550368557171265682 22586932494204544098106343424 344649238497994142121984 96641052644405966436640237553 183160735956612504883449298944 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 32=16+16 by decide, Function.iterate_add_apply, segment 16 96641052644405966436640237553 183160735956612504883449298944 2794811034494209364066304 29025052478024942586858975161 55010265591949522912917061632 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [segment 16 29025052478024942586858975161 55010265591949522912917061632 839390038939659468275712 322864734748537950833438002 611915338387011752372994048 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  dsimp [owner,phase]; omega

theorem contacts_high (n : ℕ) : shortcutStep^[48] (9*helper n-1) = 9*owner (phase n)-1 := by
  rw [show 9*helper n-1=107257837153953317014541391137+203282392447840896882957090816*n by dsimp [helper]; omega]
  rw [show 48=32+16 by decide, Function.iterate_add_apply, segment 16 107257837153953317014541391137 203282392447840896882957090816 3101843146481947279097856 10737894738267329604071137505 20351192884068056098161033216 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 32=16+16 by decide, Function.iterate_add_apply, segment 16 10737894738267329604071137505 20351192884068056098161033216 310534559388245484896256 87075157434074827760576925479 165030796775848568738751184896 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [segment 16 87075157434074827760576925479 165030796775848568738751184896 2518170116818978404827136 2905782612736841557500942017 5507238045483105771356946432 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  dsimp [owner,phase]; omega

theorem paid (n : ℕ) : Paid stock (issuer (phase n)) := by
  have eqn : donor .h57725074 (ticket n) = helper n := by dsimp [donor,ticket,helper]; omega
  apply pay_contacts .h57725074 (ticket n) (phase n) 48
  · rw [eqn]; exact contacts_low n
  · rw [eqn]; exact contacts_high n
  · rw [eqn]; dsimp [helper,phase,owner]; omega

theorem not_residual (F Keep Extra : ℕ → Prop) (n : ℕ) :
    ¬Row314CostedPointed.Residual Row314FootRank.high Row314TwoFamilyIndependentPointed.fee
      F Keep Extra (issuer (phase n)) :=
  fun residual => residual.2.2.2.1 (paid n)

end CollatzConjecture.Row314M331RawConnector18
