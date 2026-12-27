import Collatz.Community.Ledger.Row314MiddleCell28Donor29

/-! The cell-28 j=29 donor `C z` of `Row314MiddleCell28Donor29` lies in the Middle `Shield`
(`Row314TwoFamilyIndependentFootprints.Shield = Row314CarrySixShield.Shield CheapSix`) on the whole
progression `z = 1324 + 2^17 k`:
* Rebooked seed: `LegacyH1 (C z)` through Book b81_37, gate 16 (`⟨220350610,150994944⟩`);
* `Edge` from the companion-six source `src k = 544690 + 373248 * t1 k` (Book b81_37) to `C z`;
* the source is a `SixDonor` via the Used ticket `replace729_707[10]` (gate form `⟨847071154,429981696⟩`).
Hence `Row314MiddleCell28Donor29.cheaper_of_shield` applies on this progression. -/

namespace CollatzConjecture.Row314MiddleCell28Donor29Shield
open ThreeHeightSixGateCertificates (value)
open Row314MiddleCell28Donor29 (C)
set_option maxRecDepth 100000

/-- Book index of `C (1324 + 2^17 k)` on gate 16. -/
def t1 (k : ℕ) : ℕ := 2359544005802661192529735980083876316 + 233574446481929360301958653165642741888 * k
/-- Ticket index of the source on `replace729_707[10]`. -/
def t2 (k : ℕ) : ℕ := 2048215282814810062959840260489474 + 202755595904452569706561330872953769 * k
/-- The companion-six source. -/
def src (k : ℕ) : ℕ := 544690 + 373248 * t1 k

theorem gate16 : ∃ g ∈ Row314FootRank.b81_37, g.form = ⟨220350610,150994944⟩ :=
  ⟨_, List.getElem_mem (l := Row314FootRank.b81_37) (n := 16) (by decide), rfl⟩
theorem ticket10 : ∃ r ∈ Row314IndependentOwnOne.replace729_707, r.gate.form = ⟨847071154,429981696⟩ :=
  ⟨_, List.getElem_mem (l := Row314IndependentOwnOne.replace729_707) (n := 10) (by decide), rfl⟩

theorem C_on_gate (k : ℕ) : C (1324 + 131072 * k) = 220350610 + 150994944 * t1 k := by
  unfold C t1; ring

theorem src_on_ticket (k : ℕ) : src k = 847071154 + 429981696 * t2 k := by
  unfold src t1 t2; ring

theorem src_six (k : ℕ) : src k % 4608 = 946 := by
  unfold src t1; omega

theorem legacy (k : ℕ) : Row314RebookCompSix.LegacyH1 (C (1324 + 131072 * k)) := by
  obtain ⟨g, hg, hf⟩ := gate16
  refine ⟨?_, Row314FootRank.b81_37, .of81_37, by decide, g, hg, ?_⟩
  · rw [C_on_gate]; omega
  · rw [hf, C_on_gate]; dsimp only; omega

theorem six_donor (k : ℕ) : Row314TwoFamilyIndependentOne.SixDonor (src k) := by
  obtain ⟨r, hr, hf⟩ := ticket10
  refine ⟨src_six k, _, .breplace729_707, r, hr, t2 k, ?_⟩
  rw [hf, src_on_ticket]; rfl

theorem edge (k : ℕ) : Row314CarrySix.Edge (src k) (C (1324 + 131072 * k)) := by
  obtain ⟨g, hg, hf⟩ := gate16
  refine ⟨⟨544690,373248⟩, Row314FootRank.b81_37, .b81_37, g, hg, t1 k, rfl, ?_⟩
  rw [hf, C_on_gate]; rfl

theorem shield (k : ℕ) : Row314TwoFamilyIndependentFootprints.Shield (C (1324 + 131072 * k)) :=
  Row314CarrySixShield.Shield.seed (Row314RebookedFootprints.Shield.seed (Or.inl (legacy k)))
    (Or.inr ⟨src k, Or.inl (six_donor k), edge k⟩)

/-- On this progression the donor is strictly cheaper than the caller at the Middle rank. -/
theorem cheaper (k : ℕ) (pos : 0 < Row314MiddleRaise.price Row314MiddleCell28Donor29.E
    (Row314MiddleCell28Donor29.B (1324 + 131072 * k))) :
    Row314MiddleRaise.price Row314MiddleCell28Donor29.E (C (1324 + 131072 * k)) * C (1324 + 131072 * k) <
      Row314MiddleRaise.price Row314MiddleCell28Donor29.E (Row314MiddleCell28Donor29.B (1324 + 131072 * k)) *
        Row314MiddleCell28Donor29.B (1324 + 131072 * k) :=
  Row314MiddleCell28Donor29.cheaper_of_shield (shield k) pos

#print axioms shield
#print axioms cheaper
end CollatzConjecture.Row314MiddleCell28Donor29Shield
