import Collatz.Community.Ledger.Cell15Subclass153Buy

/-!
# Cell 15, Kept class `q ≡ 322609177229`, subclass `k ≡ 9216 (mod 65536)`: paid

Discharges the two weight hypotheses of `Cell15Subclass153Buy.buy` at
`Row314MiddleFootprints.weight L` and at `Row314ShieldFloor.joint L`, following
`Row314MiddleCell15TwoHelper.Cell15Form1.paid`:

* `Shield (d t)`: `LegacyH1` via the gate `b81_19[0]` (form `⟨820882, 663552⟩`) and the
  companion-six edge from `srcD t` (book `.b81_19`), with `srcD t` a `SixDonor` through the ticket
  `replace729_335[0]` (form `⟨5811634, 3981312⟩`);
* `Shield (e t)`: `LegacyH1` via `b243_223[19]` (form `⟨81475282, 42467328⟩`) and the edge from
  `srcE t` (book `.b243_223`), with `srcE t` a `SixDonor` through `replace729_21[5]`
  (form `⟨344665522, 169869312⟩`).

So every caller `B 15 q` with `q = 322609177229 + 892616806656·(9216 + 65536 t)` is paid from
`Below` at both ranks (`full153`).
-/

namespace CollatzConjecture.Cell15Subclass153Paid

open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open Cell15Subclass153Buy (b d e b_eq residues buy)
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The companion-six source of `d`. -/
def srcD (t : ℕ) : ℕ :=
  2339263618362779594267805247499698 + 16634111176194826206439739460943872 * t

private theorem gateD_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
  List.getElem_mem _
private theorem gateD_form :
    (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882, 663552⟩ := by decide +kernel
private theorem ticketD_mem :
    (Row314IndependentOwnOne.replace729_335[0]'(by decide)) ∈
      Row314IndependentOwnOne.replace729_335 :=
  List.getElem_mem _
private theorem ticketD_form :
    (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634, 3981312⟩ := by
  decide +kernel

theorem srcD_cheap (t : ℕ) : CheapSix (srcD t) := by
  refine Or.inl ⟨by dsimp only [srcD]; omega, _, .breplace729_335, _, ticketD_mem,
    587560989533796797203485997 + 4178047632588158427784544256 * t, ?_⟩
  rw [ticketD_form]; dsimp only [srcD, value]; ring

theorem edgeD (t : ℕ) : Row314CarrySix.Edge (srcD t) (d t) := by
  refine ⟨⟨461746, 373248⟩, _, .b81_19, _, gateD_mem,
    6267317221693832503503850649 + 44565841414273689896368472064 * t, ?_, ?_⟩
  · dsimp only [srcD, value]; ring
  · rw [gateD_form]; dsimp only [d, value]; ring

theorem legacyD (t : ℕ) : Row314RebookCompSix.LegacyH1 (d t) := by
  refine ⟨by dsimp only [d]; omega, _, .of81_19, by decide +kernel, _, gateD_mem, ?_⟩
  rw [gateD_form]; dsimp only [d]; omega

theorem shieldD (t : ℕ) : Shield (d t) :=
  .seed (.seed (Or.inl (legacyD t))) (Or.inr ⟨srcD t, srcD_cheap t, edgeD t⟩)

/-- The companion-six source of `e`. -/
def srcE (t : ℕ) : ℕ :=
  146203976147673724641737842568626 + 1039631948512176637902483716308992 * t

private theorem gateE_mem : (Row314FootRank.b243_223[19]'(by decide)) ∈ Row314FootRank.b243_223 :=
  List.getElem_mem _
private theorem gateE_form :
    (Row314FootRank.b243_223[19]'(by decide)).form = ⟨81475282, 42467328⟩ := by decide +kernel
private theorem ticketE_mem :
    (Row314IndependentOwnOne.replace729_21[5]'(by decide)) ∈
      Row314IndependentOwnOne.replace729_21 :=
  List.getElem_mem _
private theorem ticketE_form :
    (Row314IndependentOwnOne.replace729_21[5]'(by decide)).gate.form = ⟨344665522, 169869312⟩ := by
  decide +kernel

theorem srcE_cheap (t : ℕ) : CheapSix (srcE t) := by
  refine Or.inl ⟨by dsimp only [srcE]; omega, _, .breplace729_21, _, ticketE_mem,
    860685043262397652153542 + 6120186961799060196950016 * t, ?_⟩
  rw [ticketE_form]; dsimp only [srcE, value]; ring

theorem edgeE (t : ℕ) : Row314CarrySix.Edge (srcE t) (e t) := by
  refine ⟨⟨2148274, 1119744⟩, _, .b243_223, _, gateE_mem,
    130569108785288177156330233 + 928455029464035206174343168 * t, ?_, ?_⟩
  · dsimp only [srcE, value]; ring
  · rw [gateE_form]; dsimp only [e, value]; ring

theorem legacyE (t : ℕ) : Row314RebookCompSix.LegacyH1 (e t) := by
  refine ⟨by dsimp only [e]; omega, _, .of243_223, by decide +kernel, _, gateE_mem, ?_⟩
  rw [gateE_form]; dsimp only [e]; omega

theorem shieldE (t : ℕ) : Shield (e t) :=
  .seed (.seed (Or.inl (legacyE t))) (Or.inr ⟨srcE t, srcE_cheap t, edgeE t⟩)

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L t : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b t) → Q P (b t)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b t) → Q P (b t)) := by
  obtain ⟨five, oneD, oneE, dmod, emod, sizeD, sizeE⟩ := residues t
  have dpos : 0 < d t := by dsimp only [d]; omega
  have epos : 0 < e t := by dsimp only [e]; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b t) := by
    rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [← b_eq]; exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b t) := by
    rw [b_eq]; exact Row314MiddleFourParallel.Cell15Form2.noFloor _
  have lb : ThreeRow224Price.Live (b t) := by
    rw [show b t = 2098 + 2304 * (b t / 2304) by omega]; exact Original54CrossedRank.h2live _
  have scD := shieldD t
  have scE := shieldE t
  constructor
  · refine buy inv t ?_ ?_
    · change ThreeRow314Price.weight L _ _ (d t) < ThreeRow314Price.weight L _ _ (b t)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneD) (by omega)
        (Row314MiddleCrossed2533.helper_fee oneD scD)
        (Row314MiddleCrossed2533.caller_fee five nr nf) sizeD
    · change ThreeRow314Price.weight L _ _ (e t) < ThreeRow314Price.weight L _ _ (b t)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneE) (by omega)
        (Row314MiddleCrossed2533.helper_fee oneE scE)
        (Row314MiddleCrossed2533.caller_fee five nr nf) sizeE
  · refine buy inv t ?_ ?_
    · change ThreeRow314Price.weight L _ _ (d t) < ThreeRow314Price.weight L _ _ (b t)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneD) (by omega)
        (Row314MiddleFull19.joint_helper_fee oneD scD)
        (Row314MiddleFull19.joint_caller_fee five nr nf) sizeD
    · change ThreeRow314Price.weight L _ _ (e t) < ThreeRow314Price.weight L _ _ (b t)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneE) (by omega)
        (Row314MiddleFull19.joint_helper_fee oneE scE)
        (Row314MiddleFull19.joint_caller_fee five nr nf) sizeE

/-- Every caller of the subclass is paid from `Below` at the Middle and ShieldFloor ranks. -/
theorem full153 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L t : ℕ) :
    let x := Original54Crossed.B 15 (322609177229 + 892616806656 * (9216 + 65536 * t))
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [← b_eq]
  exact paid inv L t

end CollatzConjecture.Cell15Subclass153Paid
