import Collatz.Ledger.TriplingAffineCofactorCharts

namespace CollatzConjecture

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- A finite residue test selects a checked affine row. Each selected row
then applies to the entire infinite cofactor progression. -/
theorem triplingAgreement_of_affineCofactorTable {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w span : ℕ} {f : TriplingAffineCofactorFamily}
    {charts : List TriplingAffineCofactorChart} {guard : ℕ → Prop}
    (hspan : 0 < span) (hchecked : charts.all (·.checked f) = true)
    (hfind : ∀ i : Fin span, guard ((f.residue + f.modulus * i.val) % span) →
      (charts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ span)) = true)
    (hres : w % f.modulus = f.residue) (hguard : guard (w % span))
    (hprice : f.price * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (f.leftMultiplier * w + f.leftOffset) ↔ P (f.rightMultiplier * w + f.rightOffset) := by
  let n := w / f.modulus
  let i : Fin span := ⟨n % span, Nat.mod_lt _ hspan⟩
  have hw : w = f.residue + f.modulus * n := by
    dsimp only [n]
    rw [← hres]
    exact (Nat.mod_add_div w f.modulus).symm
  have hni : Nat.ModEq span i.val n := by
    change (n % span) % span = n % span
    simp
  have hh := (hni.mul_left f.modulus).add_left f.residue
  have he : (f.residue + f.modulus * i.val) % span = w % span := by
    rw [hw]
    exact hh
  obtain ⟨r, hmem, hmatch⟩ := List.any_eq_true.mp (hfind i (he.symm ▸ hguard))
  obtain ⟨hidx, hdvd⟩ := of_decide_eq_true hmatch
  have hidx' : r.index = n % 2 ^ r.precision := by
    rw [hidx]
    exact Nat.mod_mod_of_dvd n hdvd
  exact triplingAgreement_of_affineCofactorChart hp hW ((List.all_eq_true.mp hchecked) _ hmem)
    hres hidx' hprice hbelow

private def clock81RangeFamily : TriplingAffineCofactorFamily :=
  ⟨729, 693, 2 ^ 30, 2, 4, 54, 1⟩

private def clock81Guard (z : ℕ) : Prop := (z % 4 ≠ 2 ∧ z ≠ 0)

private def clock81RangeCharts : List TriplingAffineCofactorChart := [
  ⟨1, 0, [⟨177660, 9, 0, 3, false, 2, 9, true⟩, ⟨355321, 10, 0, 0, true, 5, 6, true⟩, ⟨710643, 11, 0, 1, true, 2, 3, true⟩, ⟨11370294, 15, 0, 4, true, 0, 4, true⟩, ⟨710316, 11, 0, 3, false, 15, 11, true⟩, ⟨88722, 8, 0, 3, false, 10, 7, true⟩, ⟨177417, 9, 0, 3, false, 4, 5, true⟩, ⟨22177, 6, 0, 0, false, 3, 0, true⟩, ⟨24949, 3, 2, 0, false, 3, 0, true⟩], (3, 2)⟩,
  ⟨3, 7, [⟨92754, 7, 0, 2, false, 4, 7, true⟩, ⟨4348, 1, 1, 0, true, 6, 0, true⟩, ⟨5797, 3, 0, 0, false, 1, 3, true⟩, ⟨741906, 10, 0, 3, false, 2, 9, true⟩, ⟨46369, 6, 0, 0, false, 4, 0, true⟩, ⟨52165, 3, 2, 0, false, 3, 0, true⟩, ⟨104329, 4, 2, 0, false, 2, 3, true⟩, ⟨156493, 3, 3, 0, false, 4, 3, true⟩], (3, 4)⟩
]

private theorem clock81RangeCharts_checked :
    clock81RangeCharts.all (·.checked clock81RangeFamily) = true := by decide

private theorem clock81RangeCharts_found : ∀ i : Fin 8,
    clock81Guard ((clock81RangeFamily.residue + clock81RangeFamily.modulus * i.val) % 8) →
    (clock81RangeCharts.any fun r =>
      decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 8)) = true := by
  unfold clock81Guard
  decide

/-- Exact comparison paths on the short cofactor bands selected at clock 81. -/
theorem triplingLateClock81_rangeCharts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 729 = 693) (h8 : w % 8 ≠ 0) (h4 : w % 4 ≠ 2)
    (hprice : 2 ^ 30 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 4) ↔ P (54 * w + 1) := by
  have hcheck : clock81Guard (w % 8) := by
    unfold clock81Guard
    rw [Nat.mod_mod_of_dvd w (by decide : 4 ∣ 8)]
    exact ⟨h4, h8⟩
  exact triplingAgreement_of_affineCofactorTable hp hW (by decide) clock81RangeCharts_checked
    clock81RangeCharts_found hres hcheck hprice hbelow

private def clock80RangeFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 292, 2 ^ 29, 2, 9, 54, 29⟩

private def clock80Guard (z : ℕ) : Prop := (z % 8 = 0 ∧ z ≠ 0)

private def clock80RangeCharts : List TriplingAffineCofactorChart := [
  ⟨4, 12, [⟨636985, 7, 2, 0, true, 5, 7, true⟩, ⟨318493, 6, 2, 0, true, 3, 2, true⟩, ⟨212329, 7, 1, 0, true, 3, 4, true⟩, ⟨106165, 6, 1, 0, true, 3, 2, true⟩, ⟨6793335, 12, 1, 3, false, 5, 11, true⟩, ⟨13586643, 13, 1, 3, false, 2, 3, true⟩, ⟨1698330, 10, 1, 1, false, 4, 1, true⟩, ⟨59707, 2, 3, 0, true, 10, 2, true⟩, ⟨636877, 7, 2, 0, false, 1, 6, true⟩], (7, 5)⟩,
  ⟨5, 4, [⟨217081, 8, 2, 0, true, 6, 8, true⟩, ⟨108541, 7, 2, 0, true, 3, 2, true⟩, ⟨72361, 8, 1, 0, true, 3, 4, true⟩, ⟨36181, 7, 1, 0, true, 3, 2, true⟩, ⟨2314359, 13, 1, 3, false, 7, 13, true⟩, ⟨325459, 7, 3, 0, true, 12, 6, true⟩], (7, 6)⟩,
  ⟨6, 52, [⟨2736505, 9, 2, 0, true, 7, 9, true⟩, ⟨1368253, 8, 2, 0, true, 3, 2, true⟩, ⟨912169, 9, 1, 0, true, 3, 4, true⟩, ⟨456085, 8, 1, 0, true, 3, 2, true⟩, ⟨29188215, 14, 1, 3, false, 6, 12, true⟩], (14, 7)⟩,
  ⟨7, 84, [⟨23552670, 14, 1, 1, true, 8, 14, true⟩, ⟨47104119, 15, 1, 3, false, 11, 12, true⟩, ⟨6624019, 9, 3, 0, true, 14, 8, true⟩], (9, 8)⟩,
  ⟨8, 148, [⟨2591785, 11, 1, 0, true, 9, 11, true⟩, ⟨1295893, 10, 1, 0, true, 3, 2, true⟩, ⟨82935927, 16, 1, 3, false, 6, 12, true⟩, ⟨11662867, 10, 3, 0, true, 16, 10, true⟩], (10, 9)⟩,
  ⟨9, 276, [⟨19325070, 14, 1, 2, false, 10, 14, true⟩, ⟨169849, 4, 3, 0, false, 12, 2, true⟩, ⟨254773, 3, 4, 0, false, 4, 3, true⟩, ⟨509545, 4, 4, 0, false, 2, 3, true⟩, ⟨14493709, 12, 2, 0, false, 4, 12, true⟩], (12, 10)⟩,
  ⟨10, 532, [⟨184114, 1, 5, 0, true, 11, 1, true⟩, ⟨327313, 5, 3, 0, false, 1, 5, true⟩, ⟨490969, 4, 4, 0, false, 3, 2, true⟩, ⟨736453, 3, 5, 0, false, 4, 3, true⟩, ⟨1472905, 4, 5, 0, false, 2, 3, true⟩, ⟨1657018, 1, 7, 0, false, 4, 1, true⟩], (1, 11)⟩,
  ⟨11, 20, [⟨6967, 2, 5, 0, true, 12, 2, true⟩, ⟨12385, 6, 3, 0, false, 0, 4, true⟩, ⟨18577, 5, 4, 0, false, 3, 2, true⟩, ⟨27865, 4, 5, 0, false, 3, 2, true⟩, ⟨41797, 3, 6, 0, false, 4, 3, true⟩, ⟨62695, 2, 7, 0, false, 2, 1, true⟩], (2, 12)⟩,
  ⟨12, 1044, [⟨963361, 6, 4, 0, false, 13, 6, true⟩, ⟨1083781, 3, 6, 0, false, 3, 0, true⟩, ⟨2167561, 4, 6, 0, false, 2, 3, true⟩, ⟨3251341, 3, 7, 0, false, 4, 3, true⟩], (3, 13)⟩
]

private theorem clock80RangeCharts_checked :
    clock80RangeCharts.all (·.checked clock80RangeFamily) = true := by decide

private theorem clock80RangeCharts_found : ∀ i : Fin 4096,
    clock80Guard ((clock80RangeFamily.residue + clock80RangeFamily.modulus * i.val) % 4096) →
    (clock80RangeCharts.any fun r =>
      decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 4096)) = true := by
  unfold clock80Guard
  decide

/-- Exact comparison paths on the short cofactor bands selected at clock 80. -/
theorem triplingLateClock80_rangeCharts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 292) (h8 : w % 8 = 0) (hshort : w % 4096 ≠ 0)
    (hprice : 2 ^ 29 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 9) ↔ P (54 * w + 29) := by
  have hcheck : clock80Guard (w % 4096) := by
    unfold clock80Guard
    rw [Nat.mod_mod_of_dvd w (by decide : 8 ∣ 4096)]
    exact ⟨h8, hshort⟩
  exact triplingAgreement_of_affineCofactorTable hp hW (by decide) clock80RangeCharts_checked
    clock80RangeCharts_found hres hcheck hprice hbelow

private def clock79RangeFamily : TriplingAffineCofactorFamily :=
  ⟨2187, 2017, 2 ^ 28, 2, 6, 162, 85⟩

private def clock79Guard (z : ℕ) : Prop := z ≠ 0

private def clock79RangeCharts : List TriplingAffineCofactorChart := [
  ⟨1, 0, [⟨86187, 8, 0, 1, true, 2, 8, true⟩, ⟨43095, 7, 0, 1, true, 3, 2, true⟩, ⟨86193, 8, 0, 2, true, 3, 4, true⟩, ⟨43101, 7, 0, 2, true, 3, 2, true⟩, ⟨172125, 9, 0, 4, false, 5, 7, true⟩, ⟨1009, 0, 1, 0, false, 9, 0, true⟩, ⟨43041, 7, 0, 1, false, 0, 7, true⟩, ⟨48421, 4, 2, 0, false, 3, 0, true⟩, ⟨72631, 3, 3, 0, false, 2, 1, true⟩], (3, 2)⟩,
  ⟨2, 3, [⟨366129, 9, 0, 2, true, 3, 9, true⟩, ⟨183069, 8, 0, 2, true, 3, 2, true⟩, ⟨731997, 10, 0, 4, false, 5, 7, true⟩, ⟨365985, 9, 0, 3, false, 2, 1, true⟩, ⟨183009, 8, 0, 1, false, 9, 8, true⟩, ⟨205885, 5, 2, 0, false, 3, 0, true⟩, ⟨308827, 4, 3, 0, false, 2, 1, true⟩], (4, 3)⟩,
  ⟨3, 1, [⟨179505, 10, 0, 2, true, 4, 10, true⟩, ⟨89757, 9, 0, 2, true, 3, 2, true⟩, ⟨358749, 11, 0, 4, false, 5, 7, true⟩, ⟨44850, 8, 0, 1, false, 8, 5, true⟩, ⟨89697, 9, 0, 1, false, 6, 7, true⟩, ⟨100909, 6, 2, 0, false, 3, 0, true⟩, ⟨42571, 0, 5, 0, false, 6, 0, true⟩], (0, 4)⟩,
  ⟨4, 5, [⟨552753, 11, 0, 2, true, 5, 11, true⟩, ⟨276381, 10, 0, 2, true, 3, 2, true⟩, ⟨276318, 10, 0, 3, false, 5, 5, true⟩, ⟨310861, 7, 2, 0, false, 9, 6, true⟩, ⟨466291, 6, 3, 0, false, 2, 1, true⟩], (6, 5)⟩,
  ⟨5, 13, [⟨1299249, 12, 0, 2, true, 6, 12, true⟩, ⟨649629, 11, 0, 2, true, 3, 2, true⟩, ⟨649566, 11, 0, 3, false, 5, 5, true⟩, ⟨51382, 1, 4, 0, false, 11, 1, true⟩], (1, 6)⟩,
  ⟨6, 29, [⟨2792241, 13, 0, 2, true, 7, 13, true⟩, ⟨1396125, 12, 0, 2, true, 3, 2, true⟩, ⟨1396062, 12, 0, 3, false, 5, 5, true⟩, ⟨110431, 2, 4, 0, false, 10, 0, true⟩], (2, 7)⟩,
  ⟨7, 125, [⟨11750193, 14, 0, 2, true, 8, 14, true⟩, ⟨5875101, 13, 0, 2, true, 3, 2, true⟩, ⟨5875038, 13, 0, 3, false, 5, 5, true⟩, ⟨619633, 5, 3, 0, false, 8, 0, true⟩], (5, 8)⟩
]

private theorem clock79RangeCharts_checked :
    clock79RangeCharts.all (·.checked clock79RangeFamily) = true := by decide

private theorem clock79RangeCharts_found : ∀ i : Fin 128,
    clock79Guard ((clock79RangeFamily.residue + clock79RangeFamily.modulus * i.val) % 128) →
    (clock79RangeCharts.any fun r =>
      decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 128)) = true := by
  unfold clock79Guard
  decide

/-- Exact comparison paths on the short cofactor bands selected at clock 79. -/
theorem triplingLateClock79_rangeCharts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hres : w % 2187 = 2017) (hshort : w % 128 ≠ 0)
    (hprice : 2 ^ 28 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 6) ↔ P (162 * w + 85) := by
  have hcheck : clock79Guard (w % 128) := hshort
  exact triplingAgreement_of_affineCofactorTable hp hW (by decide) clock79RangeCharts_checked
    clock79RangeCharts_found hres hcheck hprice hbelow

#print axioms triplingAgreement_of_affineCofactorTable
#print axioms triplingLateClock81_rangeCharts
#print axioms triplingLateClock80_rangeCharts
#print axioms triplingLateClock79_rangeCharts

end CollatzConjecture
