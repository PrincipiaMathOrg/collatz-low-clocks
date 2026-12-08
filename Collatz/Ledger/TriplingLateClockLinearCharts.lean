import Collatz.Ledger.TriplingAffineCofactorCharts

namespace CollatzConjecture

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem clockLinearCharts_sound {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} {f : TriplingAffineCofactorFamily} {charts : List TriplingAffineCofactorChart}
    (hchecked : charts.all (·.checked f) = true)
    (hfind : ∀ i : Fin 1024, (f.residue + f.modulus * i.val) % 1024 ≠ 0 →
      (charts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 1024)) = true)
    (hres : w % f.modulus = f.residue) (hshort : w % 1024 ≠ 0)
    (hprice : f.price * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (f.leftMultiplier * w + f.leftOffset) ↔ P (f.rightMultiplier * w + f.rightOffset) := by
  let n := w / f.modulus
  let i : Fin 1024 := ⟨n % 1024, Nat.mod_lt _ (by decide)⟩
  have hw : w = f.residue + f.modulus * n := by
    dsimp only [n]
    rw [← hres]
    exact (Nat.mod_add_div w f.modulus).symm
  have hni : Nat.ModEq 1024 n i.val := by
    change n % 1024 = (n % 1024) % 1024
    simp
  have hh := (hni.mul_left f.modulus).add_left f.residue
  have hi : (f.residue + f.modulus * i.val) % 1024 ≠ 0 := by
    intro hz
    apply hshort
    rw [hw]
    exact (show (f.residue + f.modulus * n) % 1024 = (f.residue + f.modulus * i.val) % 1024 from hh).trans hz
  obtain ⟨r, hmem, hmatch⟩ := List.any_eq_true.mp (hfind i hi)
  obtain ⟨hidx, hdvd⟩ := of_decide_eq_true hmatch
  have hidx' : r.index = n % 2 ^ r.precision := by
    rw [hidx]
    exact Nat.mod_mod_of_dvd n hdvd
  exact triplingAgreement_of_affineCofactorChart hp hW ((List.all_eq_true.mp hchecked) _ hmem)
    hres hidx' hprice hbelow

private def clock83Family : TriplingAffineCofactorFamily := ⟨2187, 246, 2 ^ 26, 2, 4, 18, 7⟩

private def clock83Charts : List TriplingAffineCofactorChart := [
  ⟨1, 1, [⟨406, 0, 0, 0, true, 2, 0, true⟩, ⟨1623, 2, 0, 1, false, 0, 2, true⟩, ⟨415314, 10, 0, 3, false, 2, 10, true⟩, ⟨25957, 6, 0, 0, false, 4, 0, true⟩, ⟨51913, 7, 0, 0, false, 2, 3, true⟩, ⟨77869, 6, 1, 0, false, 4, 3, true⟩], (6, 2)⟩,
  ⟨2, 0, [⟨657, 5, 0, 2, true, 3, 5, true⟩, ⟨165, 3, 0, 1, false, 2, 0, true⟩, ⟨42066, 11, 0, 3, false, 1, 9, true⟩, ⟨2629, 7, 0, 0, false, 4, 0, true⟩, ⟨5257, 8, 0, 0, false, 2, 3, true⟩, ⟨7885, 7, 1, 0, false, 4, 3, true⟩], (7, 3)⟩,
  ⟨3, 2, [⟨788859, 12, 0, 4, true, 4, 12, true⟩, ⟨3081, 4, 0, 1, false, 9, 1, true⟩, ⟨788562, 12, 0, 3, false, 1, 9, true⟩, ⟨49285, 8, 0, 0, false, 4, 0, true⟩, ⟨98569, 9, 0, 0, false, 2, 3, true⟩, ⟨147853, 8, 1, 0, false, 4, 3, true⟩], (8, 4)⟩,
  ⟨4, 6, [⟨2281851, 13, 0, 4, true, 5, 13, true⟩, ⟨8913, 5, 0, 1, false, 9, 1, true⟩, ⟨35650, 7, 0, 0, false, 1, 3, true⟩, ⟨15040, 1, 3, 0, true, 6, 0, true⟩, ⟨20053, 3, 2, 0, false, 1, 3, true⟩, ⟨30079, 2, 3, 0, false, 2, 1, true⟩], (2, 5)⟩,
  ⟨5, 14, [⟨10535517, 15, 0, 2, false, 6, 15, true⟩, ⟨23149, 3, 2, 0, false, 15, 3, true⟩, ⟨46297, 4, 2, 0, false, 2, 3, true⟩, ⟨987661, 10, 1, 0, false, 4, 10, true⟩], (10, 6)⟩,
  ⟨6, 62, [⟨50941, 3, 2, 0, false, 7, 3, true⟩, ⟨101881, 4, 2, 0, false, 2, 3, true⟩, ⟨203761, 5, 2, 0, false, 4, 5, true⟩, ⟨4346893, 11, 1, 0, false, 3, 9, true⟩], (11, 7)⟩,
  ⟨7, 30, [⟨24697, 4, 2, 0, false, 8, 4, true⟩, ⟨49393, 5, 2, 0, false, 4, 5, true⟩, ⟨74089, 4, 3, 0, false, 3, 2, true⟩, ⟨2107405, 12, 1, 0, false, 4, 12, true⟩], (12, 8)⟩,
  ⟨8, 222, [⟨182161, 5, 2, 0, false, 9, 5, true⟩, ⟨364321, 6, 2, 0, false, 3, 4, true⟩, ⟨409861, 3, 4, 0, false, 3, 0, true⟩, ⟨819721, 4, 4, 0, false, 2, 3, true⟩, ⟨922186, 1, 6, 0, false, 4, 1, true⟩], (1, 9)⟩,
  ⟨9, 350, [⟨287137, 6, 2, 0, false, 10, 6, true⟩, ⟨430705, 5, 3, 0, false, 3, 2, true⟩, ⟨646057, 4, 4, 0, false, 3, 2, true⟩, ⟨969085, 3, 5, 0, false, 4, 3, true⟩, ⟨1453627, 2, 6, 0, false, 2, 1, true⟩], (2, 10)⟩,
  ⟨10, 606, [⟨497089, 7, 2, 0, false, 11, 7, true⟩, ⟨994177, 8, 2, 0, false, 3, 4, true⟩, ⟨1118449, 5, 4, 0, false, 3, 0, true⟩, ⟨1677673, 4, 5, 0, false, 3, 2, true⟩, ⟨2516509, 3, 6, 0, false, 4, 3, true⟩], (3, 11)⟩
]

private theorem clock83Charts_checked : clock83Charts.all (·.checked clock83Family) = true := by decide

private theorem clock83Charts_found : ∀ i : Fin 1024,
    (clock83Family.residue + clock83Family.modulus * i.val) % 1024 ≠ 0 →
    (clock83Charts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 1024)) = true := by
  decide

private def clock82Family : TriplingAffineCofactorFamily := ⟨2187, 1586, 2 ^ 26, 2, 7, 18, 5⟩

private def clock82Charts : List TriplingAffineCofactorChart := [
  ⟨1, 1, [⟨80569, 7, 0, 0, true, 2, 7, true⟩, ⟨40285, 6, 0, 0, true, 3, 2, true⟩, ⟨80571, 7, 0, 1, true, 3, 4, true⟩, ⟨40287, 6, 0, 1, true, 3, 2, true⟩, ⟨5031, 3, 0, 2, false, 5, 2, true⟩, ⟨60373, 5, 1, 0, false, 3, 5, true⟩, ⟨120745, 6, 1, 0, false, 2, 3, true⟩], (6, 2)⟩,
  ⟨2, 0, [⟨33913, 8, 0, 0, true, 3, 8, true⟩, ⟨16957, 7, 0, 0, true, 3, 2, true⟩, ⟨33915, 8, 0, 1, true, 3, 4, true⟩, ⟨16959, 7, 0, 1, true, 3, 2, true⟩, ⟨2115, 4, 0, 2, false, 6, 3, true⟩, ⟨8461, 6, 0, 0, false, 4, 6, true⟩, ⟨25381, 6, 1, 0, false, 5, 5, true⟩], (6, 3)⟩,
  ⟨3, 6, [⟨313849, 9, 0, 0, true, 4, 9, true⟩, ⟨156925, 8, 0, 0, true, 3, 2, true⟩, ⟨313851, 9, 0, 1, true, 3, 4, true⟩, ⟨156927, 8, 0, 1, true, 3, 2, true⟩, ⟨5020407, 13, 0, 3, false, 8, 13, true⟩, ⟨10040787, 14, 0, 3, false, 2, 3, true⟩, ⟨1255098, 11, 0, 1, false, 4, 1, true⟩, ⟨66187, 2, 3, 0, true, 10, 1, true⟩], (2, 4)⟩,
  ⟨4, 2, [⟨127225, 10, 0, 0, true, 5, 10, true⟩, ⟨63613, 9, 0, 0, true, 3, 2, true⟩, ⟨127227, 10, 0, 1, true, 3, 4, true⟩, ⟨63615, 9, 0, 1, true, 3, 2, true⟩, ⟨2034423, 14, 0, 3, false, 7, 12, true⟩, ⟨20116, 1, 4, 0, true, 13, 0, true⟩], (1, 5)⟩,
  ⟨5, 26, [⟨3156409, 6, 4, 0, true, 6, 6, true⟩, ⟨1578205, 5, 4, 0, true, 3, 2, true⟩, ⟨1052137, 6, 3, 0, true, 3, 4, true⟩, ⟨526069, 5, 3, 0, true, 3, 2, true⟩, ⟨4987602, 13, 0, 3, false, 5, 13, true⟩, ⟨311725, 9, 0, 0, false, 4, 0, true⟩, ⟨131509, 3, 3, 0, false, 6, 0, true⟩], (3, 6)⟩,
  ⟨6, 10, [⟨500475, 12, 0, 1, true, 7, 12, true⟩, ⟨250239, 11, 0, 1, true, 3, 2, true⟩, ⟨8006391, 16, 0, 3, false, 7, 12, true⟩, ⟨79165, 3, 4, 0, true, 15, 2, true⟩], (3, 7)⟩,
  ⟨7, 106, [⟨79671033, 17, 0, 4, true, 8, 17, true⟩, ⟨19917765, 15, 0, 3, false, 2, 0, true⟩, ⟨19917522, 15, 0, 3, false, 13, 13, true⟩, ⟨1244845, 11, 0, 0, false, 4, 0, true⟩, ⟨525169, 5, 3, 0, false, 6, 0, true⟩], (5, 8)⟩,
  ⟨8, 170, [⟨78760, 1, 4, 0, true, 9, 1, true⟩, ⟨105013, 3, 3, 0, false, 1, 3, true⟩, ⟨210025, 4, 3, 0, false, 2, 3, true⟩, ⟨315037, 3, 4, 0, false, 4, 3, true⟩, ⟨630073, 4, 4, 0, false, 2, 3, true⟩], (4, 9)⟩,
  ⟨9, 42, [⟨19711, 2, 4, 0, true, 10, 2, true⟩, ⟨26281, 4, 3, 0, false, 0, 2, true⟩, ⟨39421, 3, 4, 0, false, 4, 3, true⟩, ⟨78841, 4, 4, 0, false, 2, 3, true⟩, ⟨118261, 3, 5, 0, false, 4, 3, true⟩], (3, 10)⟩,
  ⟨10, 810, [⟨997345, 6, 3, 0, false, 11, 6, true⟩, ⟨1122013, 3, 5, 0, false, 3, 0, true⟩, ⟨2244025, 4, 5, 0, false, 2, 3, true⟩], (4, 11)⟩
]

private theorem clock82Charts_checked : clock82Charts.all (·.checked clock82Family) = true := by decide

private theorem clock82Charts_found : ∀ i : Fin 1024,
    (clock82Family.residue + clock82Family.modulus * i.val) % 1024 ≠ 0 →
    (clock82Charts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 1024)) = true := by
  decide

/-- Ten exact affine paths cover the clock-83 cofactors outside the positive tail. -/
theorem triplingLateClock83_shortCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 246) (hshort : w % 1024 ≠ 0)
    (hprice : 2 ^ 26 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 4) ↔ P (18 * w + 7) :=
  clockLinearCharts_sound hp hW clock83Charts_checked clock83Charts_found hres hshort hprice hbelow

/-- Ten exact affine paths cover the clock-82 cofactors outside the positive tail. -/
theorem triplingLateClock82_shortCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 1586) (hshort : w % 1024 ≠ 0)
    (hprice : 2 ^ 26 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 7) ↔ P (18 * w + 5) :=
  clockLinearCharts_sound hp hW clock82Charts_checked clock82Charts_found hres hshort hprice hbelow

#print axioms triplingLateClock83_shortCofactor
#print axioms triplingLateClock82_shortCofactor

end CollatzConjecture
