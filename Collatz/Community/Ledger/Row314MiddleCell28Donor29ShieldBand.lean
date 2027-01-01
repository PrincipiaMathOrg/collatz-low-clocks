import Collatz.Community.Ledger.Row314MiddleCell28Donor29Shield

/-!
# Cell-28 j=29 donor `C z` in `Shield`: all 14 maximal `b81_37` gate-16 `SixDonor` classes (`2^17..2^22`)

Extends `Row314MiddleCell28Donor29Shield` (the coarsest `2^17` class `z ≡ 1324 mod 131072` via
`replace729_707[10]`) to all remaining maximal `b81_37` gate-16 `SixDonor` classes of moduli
`2^20`, `2^21`, and `2^22` (10 maximal classes through `2^21`, total density `29 / 2^21`;
14 maximal classes through `2^22`, total density `31 / 2^21 = 62 / 2^22`, pairwise disjoint):

- `2^17` (1 class): `1324` (`replace729_707[10]`, imported from `Row314MiddleCell28Donor29Shield`).
- `2^20` (4 classes): `392492` (`replace729_270[10]`), `545068` (`replace2187_2059[0]`),
  `622892` (`tickets81_24[0]`), `933164` (`replace243_129[0]`).
- `2^21` (5 classes): `42284` (`replace729_598[0]`), `736556` (`replace243_126[6]`),
  `972076` (`replace243_236[0]`), `1399084` (`replace729_515[0]`), `1632556` (`tickets243_229[0]`).
- `2^22` (4 classes): `2344236` (`replace729_547[31]`), `2370860` (`tickets243_161[0]`),
  `3923244` (`replace2187_418[0]`), `4003116` (`tickets81_37[0]`).

On every covered `z`, `Row314TwoFamilyIndependentFootprints.Shield (C z)` holds via
`Row314CarrySixShield.Shield.seed` + `b81_37` gate 16 + `SixDonor`, so
`Row314MiddleCell28Donor29.cheaper_of_shield` gives strict fee descent at
`Row314MiddleFootprints.weight L`.
-/

namespace CollatzConjecture.Row314MiddleCell28Donor29ShieldBand

open Row314MiddleCell28Donor29 (B C E)
set_option maxRecDepth 100000

private theorem shield_of_ticket {ts : List Row314FootOne.Ticket}
    (hused : Row314TwoFamilyIndependentOne.Used ts)
    {A B0 z0 zMod t1_0 t1_s t2_0 t2_s : ℕ}
    (htk : ∃ r ∈ ts, r.gate.form = ⟨A, B0⟩)
    (hC : ∀ k, C (z0 + zMod * k) = 220350610 + 150994944 * (t1_0 + t1_s * k))
    (hsrc : ∀ k, 544690 + 373248 * (t1_0 + t1_s * k) = A + B0 * (t2_0 + t2_s * k))
    (k : ℕ) : Row314TwoFamilyIndependentFootprints.Shield (C (z0 + zMod * k)) := by
  obtain ⟨g, hg, hf⟩ := Row314MiddleCell28Donor29Shield.gate16
  obtain ⟨r, hr, hrf⟩ := htk
  have hleg : Row314RebookCompSix.LegacyH1 (C (z0 + zMod * k)) := by
    refine ⟨?_, Row314FootRank.b81_37, .of81_37, by decide, g, hg, ?_⟩
    · rw [hC k]; omega
    · rw [hf, hC k]; dsimp only; omega
  have hsix : Row314TwoFamilyIndependentOne.SixDonor (544690 + 373248 * (t1_0 + t1_s * k)) := by
    refine ⟨by omega, ts, hused, r, hr, t2_0 + t2_s * k, ?_⟩
    rw [hrf, hsrc k]; rfl
  have hedge : Row314CarrySix.Edge (544690 + 373248 * (t1_0 + t1_s * k)) (C (z0 + zMod * k)) := by
    refine ⟨⟨544690, 373248⟩, Row314FootRank.b81_37, .b81_37, g, hg, t1_0 + t1_s * k, rfl, ?_⟩
    rw [hf, hC k]; rfl
  exact Row314CarrySixShield.Shield.seed (Row314RebookedFootprints.Shield.seed (Or.inl hleg))
    (Or.inr ⟨_, Or.inl hsix, hedge⟩)

/-- `z ≡ 392492 (mod 2^20)` via `replace729_270[10]`. -/
theorem shield_392492_mod_2p20 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (392492 + 1048576 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314IndependentOwnOne.replace729_270) .breplace729_270
    (t1_0 := 699433282725310595843687591521298934138) (t1_s := 1868595571855434882415669225325141935104) (t2_0 := 683040315161436128753601163595018489) (t2_s := 1824800363140073127359051977856583921)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314IndependentOwnOne.replace729_270) (n := 10) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 545068 (mod 2^20)` via `replace2187_2059[0]`. -/
theorem shield_545068_mod_2p20 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (545068 + 1048576 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314IndependentOwnOne.replace2187_2059) .breplace2187_2059
    (t1_0 := 971328536833181491820186336221929938367) (t1_s := 1868595571855434882415669225325141935104) (t2_0 := 8537067218260384205450856470700556096) (t2_s := 16423203268260658146231467800709255289)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314IndependentOwnOne.replace2187_2059) (n := 0) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 622892 (mod 2^20)` via `tickets81_24[0]`. -/
theorem shield_622892_mod_2p20 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (622892 + 1048576 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314JointOwnOne.tickets81_24) .btickets81_24
    (t1_0 := 1110013364431827049499474286539030316363) (t1_s := 1868595571855434882415669225325141935104) (t2_0 := 87803791522439444345173258993810015258) (t2_s := 147808829414345923316083210206383297601)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314JointOwnOne.tickets81_24) (n := 0) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 933164 (mod 2^20)` via `replace243_129[0]`. -/
theorem shield_933164_mod_2p20 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (933164 + 1048576 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314IndependentOwnOne.replace243_129) .breplace243_129
    (t1_0 := 1662927874463269207089267035829575244426) (t1_s := 1868595571855434882415669225325141935104) (t2_0 := 131540193194848443138897099513862885544) (t2_s := 147808829414345923316083210206383297601)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314IndependentOwnOne.replace243_129) (n := 0) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 42284 (mod 2^21)` via `replace729_598[0]`. -/
theorem shield_42284_mod_2p21 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (42284 + 2097152 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314IndependentOwnOne.replace729_598) .breplace729_598
    (t1_0 := 75351558531405586286891815094347233156) (t1_s := 3737191143710869764831338450650283870208) (t2_0 := 110378259567488651787439182267110203) (t2_s := 5474401089420219382077155933569751763)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314IndependentOwnOne.replace729_598) (n := 0) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 736556 (mod 2^21)` via `replace243_126[6]`. -/
theorem shield_736556_mod_2p21 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (736556 + 2097152 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314IndependentOwnOne.replace243_126) .breplace243_126
    (t1_0 := 1312566204740375166636329056081111131594) (t1_s := 3737191143710869764831338450650283870208) (t2_0 := 5768113204425476806507305422231445401) (t2_s := 16423203268260658146231467800709255289)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314IndependentOwnOne.replace243_126) (n := 6) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 972076 (mod 2^21)` via `replace243_236[0]`. -/
theorem shield_972076_mod_2p21 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (972076 + 2097152 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314IndependentOwnOne.replace243_236) .breplace243_236
    (t1_0 := 1732270288262591985928911010988125433424) (t1_s := 3737191143710869764831338450650283870208) (t2_0 := 68512643236948218193477437446307695363) (t2_s := 147808829414345923316083210206383297601)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314IndependentOwnOne.replace243_236) (n := 0) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 1399084 (mod 2^21)` via `replace729_515[0]`. -/
theorem shield_1399084_mod_2p21 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (1399084 + 2097152 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314IndependentOwnOne.replace729_515) .breplace729_515
    (t1_0 := 2493212039692002480037635685754320928481) (t1_s := 3737191143710869764831338450650283870208) (t2_0 := 98608483991724707462426020774462888283) (t2_s := 147808829414345923316083210206383297601)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314IndependentOwnOne.replace729_515) (n := 0) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 1632556 (mod 2^21)` via `tickets243_229[0]`. -/
theorem shield_1632556_mod_2p21 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (1632556 + 2097152 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314JointOwnOne.tickets243_229) .btickets243_229
    (t1_0 := 2909266522487939153075499536705622062469) (t1_s := 3737191143710869764831338450650283870208) (t2_0 := 115063763828868687206599346910720403836) (t2_s := 147808829414345923316083210206383297601)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314JointOwnOne.tickets243_229) (n := 0) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 2344236 (mod 2^22)` via `replace729_547[31]`. -/
theorem shield_2344236_mod_2p22 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (2344236 + 4194304 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314IndependentOwnOne.replace729_547) .breplace729_547
    (t1_0 := 4177502774870289976590040661315947887564) (t1_s := 7474382287421739529662676901300567740416) (t2_0 := 82611749210081417994090159562156196018) (t2_s := 147808829414345923316083210206383297601)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314IndependentOwnOne.replace729_547) (n := 31) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 2370860 (mod 2^22)` via `tickets243_161[0]`. -/
theorem shield_2370860_mod_2p22 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (2370860 + 4194304 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314JointOwnOne.tickets243_161) .btickets243_161
    (t1_0 := 4224947584311931877901376012740219069510) (t1_s := 7474382287421739529662676901300567740416) (t2_0 := 83549988849918574733889515876942808746) (t2_s := 147808829414345923316083210206383297601)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314JointOwnOne.tickets243_161) (n := 0) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 3923244 (mod 2^22)` via `replace2187_418[0]`. -/
theorem shield_3923244_mod_2p22 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (3923244 + 4194304 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314IndependentOwnOne.replace2187_418) .breplace2187_418
    (t1_0 := 6991344934832282738977698811170800293746) (t1_s := 7474382287421739529662676901300567740416) (t2_0 := 15361841897824840002636545239388965488) (t2_s := 16423203268260658146231467800709255289)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314IndependentOwnOne.replace2187_418) (n := 0) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- `z ≡ 4003116 (mod 2^22)` via `tickets81_37[0]`. -/
theorem shield_4003116_mod_2p22 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (C (4003116 + 4194304 * k)) :=
  shield_of_ticket (ts := CollatzConjecture.Row314JointOwnOne.tickets81_37) .btickets81_37
    (t1_0 := 7133679363157208442911704865443613839584) (t1_s := 7474382287421739529662676901300567740416) (t2_0 := 141071295999935030243126976098860527588) (t2_s := 147808829414345923316083210206383297601)
    ⟨_, List.getElem_mem (l := CollatzConjecture.Row314JointOwnOne.tickets81_37) (n := 0) (by decide), rfl⟩
    (fun m => by unfold C; ring)
    (fun m => by ring)
    k

/-- Union of all 10 maximal `b81_37` gate-16 `SixDonor` classes of moduli `2^17..2^21`. -/
def CoveredBand21 (z : ℕ) : Prop :=
  z % 131072 = 1324 ∨
  z % 1048576 = 392492 ∨
  z % 1048576 = 545068 ∨
  z % 1048576 = 622892 ∨
  z % 1048576 = 933164 ∨
  z % 2097152 = 42284 ∨
  z % 2097152 = 736556 ∨
  z % 2097152 = 972076 ∨
  z % 2097152 = 1399084 ∨
  z % 2097152 = 1632556

/-- Union of all 14 maximal `b81_37` gate-16 `SixDonor` classes of moduli `2^17..2^22`. -/
def CoveredBand22 (z : ℕ) : Prop :=
  CoveredBand21 z ∨
  z % 4194304 = 2344236 ∨
  z % 4194304 = 2370860 ∨
  z % 4194304 = 3923244 ∨
  z % 4194304 = 4003116

theorem shield_band21 {z : ℕ} (h : CoveredBand21 z) :
    Row314TwoFamilyIndependentFootprints.Shield (C z) := by
  unfold CoveredBand21 at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [show z = 1324 + 131072 * (z / 131072) by omega]; exact Row314MiddleCell28Donor29Shield.shield (z / 131072)
  · rw [show z = 392492 + 1048576 * (z / 1048576) by omega]; exact shield_392492_mod_2p20 (z / 1048576)
  · rw [show z = 545068 + 1048576 * (z / 1048576) by omega]; exact shield_545068_mod_2p20 (z / 1048576)
  · rw [show z = 622892 + 1048576 * (z / 1048576) by omega]; exact shield_622892_mod_2p20 (z / 1048576)
  · rw [show z = 933164 + 1048576 * (z / 1048576) by omega]; exact shield_933164_mod_2p20 (z / 1048576)
  · rw [show z = 42284 + 2097152 * (z / 2097152) by omega]; exact shield_42284_mod_2p21 (z / 2097152)
  · rw [show z = 736556 + 2097152 * (z / 2097152) by omega]; exact shield_736556_mod_2p21 (z / 2097152)
  · rw [show z = 972076 + 2097152 * (z / 2097152) by omega]; exact shield_972076_mod_2p21 (z / 2097152)
  · rw [show z = 1399084 + 2097152 * (z / 2097152) by omega]; exact shield_1399084_mod_2p21 (z / 2097152)
  · rw [show z = 1632556 + 2097152 * (z / 2097152) by omega]; exact shield_1632556_mod_2p21 (z / 2097152)

theorem shield_band22 {z : ℕ} (h : CoveredBand22 z) :
    Row314TwoFamilyIndependentFootprints.Shield (C z) := by
  unfold CoveredBand22 at h
  rcases h with h21 | h0 | h1 | h2 | h3
  · exact shield_band21 h21
  · rw [show z = 2344236 + 4194304 * (z / 4194304) by omega]; exact shield_2344236_mod_2p22 (z / 4194304)
  · rw [show z = 2370860 + 4194304 * (z / 4194304) by omega]; exact shield_2370860_mod_2p22 (z / 4194304)
  · rw [show z = 3923244 + 4194304 * (z / 4194304) by omega]; exact shield_3923244_mod_2p22 (z / 4194304)
  · rw [show z = 4003116 + 4194304 * (z / 4194304) by omega]; exact shield_4003116_mod_2p22 (z / 4194304)

/-- Strict donor-cheaper inequality on all 10 maximal `2^17..2^21` classes. -/
theorem cheaper_band21 {z : ℕ} (h : CoveredBand21 z)
    (pos : 0 < Row314MiddleRaise.price E (B z)) :
    Row314MiddleRaise.price E (C z) * C z < Row314MiddleRaise.price E (B z) * B z :=
  Row314MiddleCell28Donor29.cheaper_of_shield (shield_band21 h) pos

/-- Strict donor-cheaper inequality on all 14 maximal `2^17..2^22` classes. -/
theorem cheaper_band22 {z : ℕ} (h : CoveredBand22 z)
    (pos : 0 < Row314MiddleRaise.price E (B z)) :
    Row314MiddleRaise.price E (C z) * C z < Row314MiddleRaise.price E (B z) * B z :=
  Row314MiddleCell28Donor29.cheaper_of_shield (shield_band22 h) pos

/-- Direct `Row314MiddleFootprints.weight L` comparison on all 14 maximal `2^17..2^22` classes. -/
theorem weight_lt_band22 {L z : ℕ} (h : CoveredBand22 z)
    (lB : ThreeRow224Price.Live (B z)) (lC : ThreeRow224Price.Live (C z)) :
    Row314MiddleFootprints.weight L (C z) < Row314MiddleFootprints.weight L (B z) := by
  obtain ⟨five, _, one, _, _⟩ := Row314MiddleCell28Donor29.residues z
  dsimp only [Row314MiddleFootprints.weight, Row314MiddleRaise.weight, Row314TariffBottom.weight]
  rw [ThreeRow314Price.at_open314 lC (by omega), ThreeRow314Price.at_open314 lB (by omega)]
  exact cheaper_band22 h (Row314MiddleRaise.positive E (B z))

#print axioms shield_band21
#print axioms shield_band22
#print axioms cheaper_band21
#print axioms cheaper_band22
#print axioms weight_lt_band22

end CollatzConjecture.Row314MiddleCell28Donor29ShieldBand
