import Collatz.Community.Ledger.Row314ThreeFloorAtMiddle

/-! # Bridge helper t16: Shield on the subcylinder `u ≡ 1406 (mod 8192)` (note n-8c559c3366)

For every `w`, the Bridge helper `h = 53074 + 629856 u` with `u = 1406 + 8192 w` is in
`Row314TwoFamilyIndependentFootprints.Shield` (= CarrySix Shield over CheapSix):

* old Shield by the LegacyH1 seed: gate `b243_217[0]` (form `(3770002, 1990656)`) at `s = 443 + 2592 w`;
* CarrySix Edge from the book source `b = 2120626 + 1119744 s = 498167218 + 2902376448 w` (`b ≡ 946 mod 4608`);
* the source is CheapSix through SixDonor: ticket `replace729_92[0]` (form `(4484530, 3981312)`) at
  `q = 124 + 729 w`.

This is the exact subcylinder of density 1/8192 in `u`; n-8c559c3366 shows no whole-progression
Shield certificate exists in the current catalogue. No price or callback is discharged here.
-/

namespace CollatzConjecture.Row314BridgeT16Shield
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)

set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

/-- The helper on the subcylinder. -/
def helper (w : ℕ) : ℕ := 53074 + 629856 * (1406 + 8192 * w)

/-- The CarrySix source. -/
def source (w : ℕ) : ℕ := 498167218 + 2902376448 * w

theorem helper_eq (w : ℕ) : helper w = 3770002 + 1990656 * (443 + 2592 * w) := by
  unfold helper; omega

theorem source_eq (w : ℕ) : source w = 2120626 + 1119744 * (443 + 2592 * w) := by
  unfold source; omega

theorem source_ticket (w : ℕ) : source w = 4484530 + 3981312 * (124 + 729 * w) := by
  unfold source; omega

private theorem gate_form :
    (Row314FootRank.b243_217[0]'(by decide +kernel)).form = ⟨3770002, 1990656⟩ := by
  decide +kernel

private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_92[0]'(by decide +kernel)).1.form = ⟨4484530, 3981312⟩ := by
  decide +kernel

theorem source_cheap (w : ℕ) : CheapSix (source w) := by
  apply Or.inl
  have phase : source w % 4608 = 946 := by unfold source; omega
  refine ⟨phase, _, .breplace729_92, Row314IndependentOwnOne.replace729_92[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel), 124 + 729 * w, ?_⟩
  rw [ticket_form]
  exact source_ticket w

private theorem old_shield (w : ℕ) : Row314RebookedFootprints.Shield (helper w) := by
  apply Row314RebookedFootprints.Shield.seed
  apply Or.inl
  have different : Row314RebookCompSix.seeds Row314FootRank.b243_217 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  refine ⟨by unfold helper; omega, _, .of243_217, different,
    Row314FootRank.b243_217[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  rw [gate_form]
  show helper w % 1990656 = 3770002 % 1990656
  unfold helper; omega

/-- **Shield on the t16 subcylinder.** -/
theorem shield (w : ℕ) : Shield (helper w) := by
  apply Row314CarrySixShield.Shield.seed (old_shield w)
  refine Or.inr ⟨source w, source_cheap w, ⟨2120626, 1119744⟩, _, .b243_217,
    Row314FootRank.b243_217[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    443 + 2592 * w, ?_⟩
  rw [gate_form]
  exact ⟨source_eq w, helper_eq w⟩

/-- The same in the progression parameter `u`. -/
theorem shield_u (u : ℕ) (cyl : u % 8192 = 1406) : Shield (53074 + 629856 * u) := by
  have e : 53074 + 629856 * u = helper (u / 8192) := by unfold helper; omega
  rw [e]; exact shield _

end CollatzConjecture.Row314BridgeT16Shield
