import Collatz.Community.Ledger.Row314AnchorTwoHelper
import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.Row314TwoFamilyPrice
import Collatz.Community.Ledger.Row314MiddleFootprints

/-! Row 314 own height one, anchor `h = -2/3`: Floor-priced helper chains (floor23; note n-24de860707).

For balls 0, 1, 3, 4, 5 of the drift-zero centre, a chain of helpers each of fee 1 under the current
weight `Row314MiddleRaise.weight E L` for every promotion set `E`, valid on the whole class `h ≡ hb mod 3^b`, `2^K ∣ 3h+2`
(`K = 43, 43, 40, 40, 44`), i.e. on every shell `s ≥ K` with `2^s ∥ 3h+2` and every odd cofactor.
Unlike `Row314AnchorTwoHelper` (ExtraCheap helpers, price left as hypotheses), the price here is proved:

* `unit_of_low`: a helper `c` with `LowDonors c`, `c ≡ 2098 mod 2304`, not `Raised`, `Live` has
  `Row314MiddleRaise.weight E L c = c` for every `E` (the proof of `Row314DirectChainPrices.unit`,
  for any `LowDonors` witness). The fee 1 comes from `Row314StratifiedPrice.of_A`, i.e. from the
  `LowDonors` clause of `Floor` itself, never from the 127-image clause: every helper here is a
  `Row314JointInterior` receipt (`low_cX`), except ball 3's `cA`, which is `Row314FootCallerCheap.Called`
  (`of729_76`; its definition asks `Foot` at the paired caller, so it survives a change of `Floor`'s
  127-image clause as long as `LowDonors` itself is unchanged).
* `caller_fee`: a live caller `b ≡ 82 mod 576` has `2^30·b ≤ weight E L b` (fee `low = 2^30` if
  `Shield b`, else a grade factor `≥ low`).
* Each helper satisfies `c < 2^30·B`, so `W c < W B`; hence `chained` (a `Row314AnchorTwoHelper.Chain`)
  and `pay` / `pay_class` with no price hypotheses. Balls 0, 1, 3 use three helpers, balls 4, 5 two.

Everything is stated for `Row314MiddleRaise.weight E L` with `E` arbitrary, so it does not import
`Row314BuyerFootprints` (not building on the runner at the time of writing). The pending instance is
`E := Row314BuyerFootprints.Allowed L`, since `Row314BuyerFootprints.weight L` is by definition
`Row314MiddleRaise.weight (Allowed L) L`. At the current Middle rank (`E := Row314MiddleFootprints.Allowed`)
the five classes form one cut, `Cut`, paid by `cut_pay` in the shape of `Row314MiddleCombinedCuts.cut_pay`. -/

namespace CollatzConjecture.Row314AnchorFloorChains

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314SmallerTransfers (Meets)
open Row314CommonRank (parent)
open Row314AnchorTwoHelper (Chain chain_pay)
open Row314LocalizedFootprints (LowDonors)
open ThreeHeightSixGateCertificates (Form value)
open private joinEq live_of class_gen from Collatz.Community.Ledger.Row314AnchorTwoHelper

/-- A `LowDonors` helper on row 2098 mod 2304 costs exactly its value, at every promotion set `E`. -/
theorem unit_of_low {b : ℕ} (low : LowDonors b) (five : b%2304=2098)
    (nr : ¬Row314OwnThreeFourFive.Raised b) (live : Live b) (E : ℕ → Prop) (L : ℕ) :
    Row314MiddleRaise.weight E L b = b := by
  have fee : Row314MiddleRaise.price E b = 1 := by
    rw [Row314MiddleRaise.at_floor (Or.inl low)]
    unfold Row314MiddleRaise.old
    rw [Row314TwoFamilyPrice.off_six Row314OwnOneFullGradeTable.grade (by omega),
      Row314FlexiblePrice.at_not_one Row314OwnOneFullGradeTable.grade (by omega)]
    exact Row314StratifiedPrice.of_A _ five nr low
  change ThreeRow314Price.weight L (Row314MiddleRaise.price E) _ b = b
  rw [ThreeRow314Price.at_open314 live (by omega), fee, Nat.one_mul]

/-- A live own-one caller pays at least `2^30` per unit, Shield or not. -/
theorem caller_fee {b : ℕ} (row : b%576=82) (live : Live b) (E : ℕ → Prop) (L : ℕ) :
    2^30*b ≤ Row314MiddleRaise.weight E L b := by
  classical
  have fee : 2^30 ≤ Row314MiddleRaise.price E b := by
    rw [Row314MiddleRaise.non_five (by omega)]
    unfold Row314MiddleRaise.old
    rw [Row314TwoFamilyPrice.off_six Row314OwnOneFullGradeTable.grade (by omega)]
    have base : 2^30 ≤ Row314FootRank.low := by decide
    by_cases hit : Row314TwoFamilyIndependentFootprints.Shield b
    · rw [Row314FlexiblePrice.at_low _ row hit]; exact base
    rw [Row314FlexiblePrice.at_grade _ row hit]
    exact base.trans ((Nat.le_mul_of_pos_right Row314FootRank.low
      (by decide : 0<Row314CompSixRank.scale)).trans (Row314FootRank.factor_ge _))
  change 2^30*b ≤ ThreeRow314Price.weight L (Row314MiddleRaise.price E) _ b
  rw [ThreeRow314Price.at_open314 live (by omega)]
  exact Nat.mul_le_mul_right _ fee

/-- Hence a priced helper below `2^30·b` is strictly cheaper than the caller. -/
theorem below_caller {b c : ℕ} (row : b%576=82) (liveb : Live b) (low : LowDonors c)
    (five : c%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised c) (livec : Live c) (lt : c < 2^30*b)
    (E : ℕ → Prop) (L : ℕ) : Row314MiddleRaise.weight E L c < Row314MiddleRaise.weight E L b := by
  rw [unit_of_low low five nr livec]
  exact lt.trans_le (caller_fee row liveb E L)

private theorem interior_of {rs : List Row314FootInterior.Receipt} (tag : Row314JointInterior.PathData rs)
    (i : ℕ) (hi : i < rs.length) {K S c : ℕ} (form : (rs[i]'hi).gate.form = ⟨K,S⟩)
    (cong : c % S = K % S) : LowDonors c := by
  refine Or.inr (Or.inl ⟨rs, tag, rs[i]'hi, List.getElem_mem .., ?_⟩)
  rw [form]; exact cong

private theorem foot_of {gs : List ThreeHeightSixGateCertificates.Gate} (book : Row314FootRank.CompanionBook gs)
    (i : ℕ) (hi : i < gs.length) {K S n : ℕ} (form : (gs[i]'hi).form = ⟨K,S⟩)
    (cong : n % S = K % S) : Row314FootRank.Foot n := by
  refine ⟨gs, book, gs[i]'hi, List.getElem_mem .., ?_⟩
  rw [form]; exact cong

private theorem called_of {f : Form} {gs : List ThreeHeightSixGateCertificates.Gate}
    (pair : Row314FootCallerCheap.Paired f gs) (i : ℕ) (hi : i < gs.length) {K S c t : ℕ}
    (form : (gs[i]'hi).form = ⟨K,S⟩) (foot : Row314FootRank.Foot (value f t)) (eq : c = K+S*t) :
    LowDonors c := by
  refine Or.inl ⟨f, gs, pair, gs[i]'hi, List.getElem_mem .., t, foot, ?_⟩
  rw [form]; exact eq


/-! ### Ball 0: `h ≡ 509778 mod 3^12`, `2^43 ∣ 3h+2`, 3 helpers
The class is `h = 347193519710579370 + 4674604471815241728·z`; `B = 82+288h`. -/
namespace Ball0

abbrev hh (z : ℕ) : ℕ := 347193519710579370+4674604471815241728*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 331374402786682173523965490+4461616295151514883576561664*z
abbrev cC (z : ℕ) : ℕ := 16756908071780866451922210610+225614572159760555100365389824*z
abbrev cB (z : ℕ) : ℕ := 279597152351263083900161842+3764488749034090683017723904*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^43 = 0 ∧ h % 3^12 = 509778) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem liveB (z : ℕ) : Live (BB z) :=
  live_of (hh z) (by simp only [hh]; omega) (by simp only [hh]; omega) (by simp only [hh]; omega)

theorem rowB (z : ℕ) : BB z % 576 = 82 := by simp only [BB, hh]; omega

/-- `3^4·cA + 24619506222 = 2^28·(B+110)`. -/
theorem form_cA (z : ℕ) : 3^4*cA z + 24619506222 = 2^28*(BB z+110) := by
  rw [show (3:ℕ)^4 = 81 by norm_num, show (2:ℕ)^28 = 268435456 by norm_num]
  simp only [cA, BB, hh]; omega

/-- `cA` is in `LowDonors`: JointInterior receipt `b41472_23218[9]` (`≡ 120591431218 mod 77309411328`). -/
theorem low_cA (z : ℕ) : LowDonors (cA z) :=
  interior_of Row314JointInterior.PathData.b41472_23218Path 9 (by decide) rfl (by simp only [cA]; omega)

theorem facts_cA (z : ℕ) : 0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ cA z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(1150605565231535324735991+15491723247053871123529728*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cA (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cA z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cA z
  exact below_caller (rowB z) (liveB z) (low_cA z) five nr (live_cA z) lt E L

/-- `3^8·cC + 112867048083342 = 2^40·(B+110)`. -/
theorem form_cC (z : ℕ) : 3^8*cC z + 112867048083342 = 2^40*(BB z+110) := by
  rw [show (3:ℕ)^8 = 6561 by norm_num, show (2:ℕ)^40 = 1099511627776 by norm_num]
  simp only [cC, BB, hh]; omega

/-- `cC` is in `LowDonors`: JointInterior receipt `b41472_37042[0]` (`≡ 571723570 mod 301989888`). -/
theorem low_cC (z : ℕ) : LowDonors (cC z) :=
  interior_of Row314JointInterior.PathData.b41472_37042Path 0 (by decide) rfl (by simp only [cC]; omega)

theorem facts_cC (z : ℕ) : 0 < cC z ∧ cC z % 9 = 1 ∧ cC z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cC z) ∧ cC z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cC, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cC (z : ℕ) : Live (cC z) := by
  rw [show cC z = 82+288*(58183708582572452958063231+783383931110279705209602048*z) by simp only [cC]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cC (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cC z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cC z
  exact below_caller (rowB z) (liveB z) (low_cC z) five nr (live_cC z) lt E L

/-- `3^1·cB + 801411690 = 2^23·(B+110)`. -/
theorem form_cB (z : ℕ) : 3^1*cB z + 801411690 = 2^23*(BB z+110) := by
  rw [show (3:ℕ)^1 = 3 by norm_num, show (2:ℕ)^23 = 8388608 by norm_num]
  simp only [cB, BB, hh]; omega

/-- `cB` is in `LowDonors`: JointInterior receipt `b41472_37042[0]` (`≡ 571723570 mod 301989888`). -/
theorem low_cB (z : ℕ) : LowDonors (cB z) :=
  interior_of Row314JointInterior.PathData.b41472_37042Path 0 (by decide) rfl (by simp only [cB]; omega)

theorem facts_cB (z : ℕ) : 0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cB z) ∧ cB z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(970823445664107930208895+13071141489701703760478208*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cB (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cB z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cB z
  exact below_caller (rowB z) (liveB z) (low_cB z) five nr (live_cB z) lt E L

private abbrev fB : TriplingLowerAffineForm := ⟨99991733676646858642,1346286087882789617664⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨899925603089821727777,12116574790945106558976⟩
private abbrev gA : TriplingLowerAffineForm := ⟨331374402786682173523965490,4461616295151514883576561664⟩
private abbrev gAu : TriplingLowerAffineForm := ⟨2982369625080139561715689409,40154546656363633952189054976⟩
private abbrev gC : TriplingLowerAffineForm := ⟨16756908071780866451922210610,225614572159760555100365389824⟩
private abbrev gCu : TriplingLowerAffineForm := ⟨150812172646027798067299895489,2030531149437844995903288508416⟩
private abbrev gB : TriplingLowerAffineForm := ⟨279597152351263083900161842,3764488749034090683017723904⟩
private abbrev gBu : TriplingLowerAffineForm := ⟨2516374371161367755101456577,33880398741306816147159515136⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_hA (z : ℕ) : cA z = gA.value z := by
  rfl
private theorem e_hAu (z : ℕ) : 9*cA z-1 = gAu.value z := by
  dsimp [cA, gAu, TriplingLowerAffineForm.value]; omega
private theorem e_hC (z : ℕ) : cC z = gC.value z := by
  rfl
private theorem e_hCu (z : ℕ) : 9*cC z-1 = gCu.value z := by
  dsimp [cC, gCu, TriplingLowerAffineForm.value]; omega
private theorem e_hB (z : ℕ) : cB z = gB.value z := by
  rfl
private theorem e_hBu (z : ℕ) : 9*cB z-1 = gBu.value z := by
  dsimp [cB, gBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[33] (BB z) = shortcutStep^[61] (9*cA z-1) := by
  rw [e_B, e_hAu]; exact joinEq (i:=33) (j:=61) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[76] (cA z) = shortcutStep^[88] (cC z) := by
  rw [e_hA, e_hC]; exact joinEq (i:=76) (j:=88) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[85] (9*cC z-1) = shortcutStep^[68] (9*cB z-1) := by
  rw [e_hCu, e_hBu]; exact joinEq (i:=85) (j:=68) (by decide +kernel) z

theorem meet4 (z : ℕ) : shortcutStep^[68] (cB z) = shortcutStep^[45] (9*BB z-1) := by
  rw [e_hB, e_Bu]; exact joinEq (i:=68) (j:=45) (by decide +kernel) z

/-- The cell's chain at every `Row314MiddleRaise.weight E L`, prices proved. -/
theorem chained (E : ℕ → Prop) (L z : ℕ) :
    Chain (Row314MiddleRaise.weight E L) (parent (hh z)) (parent (hh z)) [(cA z, true), (cC z, false), (cB z, true)] :=
  ⟨(facts_cA z).1, (facts_cA z).2.1, lt_cA E L z, ⟨_,_,meet1 z⟩, (facts_cC z).1, (facts_cC z).2.1, lt_cC E L z, ⟨_,_,meet2 z⟩, (facts_cB z).1, (facts_cB z).2.1, lt_cB E L z, ⟨_,_,meet3 z⟩, ⟨_,_,meet4 z⟩⟩

/-- Agreement below the caller at the current weight gives `Q` at the caller. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent (hh z))) :
    Q P (parent (hh z)) :=
  chain_pay inv (chained E L z) below

/-- The same, for every `h` in the class (every shell `s ≥ 43`). -/
theorem pay_class {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cls : (3*h+2) % 2^43 = 0) (ball : h % 3^12 = 509778)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) : Q P (parent h) := by
  obtain ⟨z, rfl⟩ := (class_iff h).mp ⟨cls, ball⟩
  exact pay inv E L z below

end Ball0

/-! ### Ball 1: `h ≡ 1218366 mod 3^13`, `2^43 ∣ 3h+2`, 3 helpers
The class is `h = 3463596500920740522 + 14023813415445725184·z`; `B = 82+288h`. -/
namespace Ball1

abbrev hh (z : ℕ) : ℕ := 3463596500920740522+14023813415445725184*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 3305785266221025429241673266+13384848885454544650729684992*z
abbrev cC (z : ℕ) : ℕ := 167166622844954569852165803826+676843716479281665301096169472*z
abbrev cB (z : ℕ) : ℕ := 2789256318373990205911977778+11293466247102272049053171712*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^43 = 0 ∧ h % 3^13 = 1218366) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem liveB (z : ℕ) : Live (BB z) :=
  live_of (hh z) (by simp only [hh]; omega) (by simp only [hh]; omega) (by simp only [hh]; omega)

theorem rowB (z : ℕ) : BB z % 576 = 82 := by simp only [BB, hh]; omega

/-- `3^4·cA + 24619506222 = 2^28·(B+110)`. -/
theorem form_cA (z : ℕ) : 3^4*cA z + 24619506222 = 2^28*(BB z+110) := by
  rw [show (3:ℕ)^4 = 81 by norm_num, show (2:ℕ)^28 = 268435456 by norm_num]
  simp only [cA, BB, hh]; omega

/-- `cA` is in `LowDonors`: JointInterior receipt `b41472_23218[9]` (`≡ 120591431218 mod 77309411328`). -/
theorem low_cA (z : ℕ) : LowDonors (cA z) :=
  interior_of Row314JointInterior.PathData.b41472_23218Path 9 (by decide) rfl (by simp only [cA]; omega)

theorem facts_cA (z : ℕ) : 0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ cA z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(11478421063267449407089143+46475169741161613370589184*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cA (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cA z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cA z
  exact below_caller (rowB z) (liveB z) (low_cA z) five nr (live_cA z) lt E L

/-- `3^8·cC + 112867048083342 = 2^40·(B+110)`. -/
theorem form_cC (z : ℕ) : 3^8*cC z + 112867048083342 = 2^40*(BB z+110) := by
  rw [show (3:ℕ)^8 = 6561 by norm_num, show (2:ℕ)^40 = 1099511627776 by norm_num]
  simp only [cC, BB, hh]; omega

/-- `cC` is in `LowDonors`: JointInterior receipt `b41472_37042[0]` (`≡ 571723570 mod 301989888`). -/
theorem low_cC (z : ℕ) : LowDonors (cC z) :=
  interior_of Row314JointInterior.PathData.b41472_37042Path 0 (by decide) rfl (by simp only [cC]; omega)

theorem facts_cC (z : ℕ) : 0 < cC z ∧ cC z % 9 = 1 ∧ cC z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cC z) ∧ cC z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cC, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cC (z : ℕ) : Live (cC z) := by
  rw [show cC z = 82+288*(580439662656092256431131263+2350151793330839115628806144*z) by simp only [cC]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cC (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cC z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cC z
  exact below_caller (rowB z) (liveB z) (low_cC z) five nr (live_cC z) lt E L

/-- `3^1·cB + 801411690 = 2^23·(B+110)`. -/
theorem form_cB (z : ℕ) : 3^1*cB z + 801411690 = 2^23*(BB z+110) := by
  rw [show (3:ℕ)^1 = 3 by norm_num, show (2:ℕ)^23 = 8388608 by norm_num]
  simp only [cB, BB, hh]; omega

/-- `cB` is in `LowDonors`: JointInterior receipt `b41472_37042[0]` (`≡ 571723570 mod 301989888`). -/
theorem low_cB (z : ℕ) : LowDonors (cB z) :=
  interior_of Row314JointInterior.PathData.b41472_37042Path 0 (by decide) rfl (by simp only [cB]; omega)

theorem facts_cB (z : ℕ) : 0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cB z) ∧ cB z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(9684917772131910437194367+39213424469105111281434624*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cB (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cB z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cB z
  exact below_caller (rowB z) (liveB z) (low_cB z) five nr (live_cB z) lt E L

private abbrev fB : TriplingLowerAffineForm := ⟨997515792265173270418,4038858263648368852992⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨8977642130386559433761,36349724372835319676928⟩
private abbrev gA : TriplingLowerAffineForm := ⟨3305785266221025429241673266,13384848885454544650729684992⟩
private abbrev gAu : TriplingLowerAffineForm := ⟨29752067395989228863175059393,120463639969090901856567164928⟩
private abbrev gC : TriplingLowerAffineForm := ⟨167166622844954569852165803826,676843716479281665301096169472⟩
private abbrev gCu : TriplingLowerAffineForm := ⟨1504499605604591128669492234433,6091593448313534987709865525248⟩
private abbrev gB : TriplingLowerAffineForm := ⟨2789256318373990205911977778,11293466247102272049053171712⟩
private abbrev gBu : TriplingLowerAffineForm := ⟨25103306865365911853207800001,101641196223920448441478545408⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_hA (z : ℕ) : cA z = gA.value z := by
  rfl
private theorem e_hAu (z : ℕ) : 9*cA z-1 = gAu.value z := by
  dsimp [cA, gAu, TriplingLowerAffineForm.value]; omega
private theorem e_hC (z : ℕ) : cC z = gC.value z := by
  rfl
private theorem e_hCu (z : ℕ) : 9*cC z-1 = gCu.value z := by
  dsimp [cC, gCu, TriplingLowerAffineForm.value]; omega
private theorem e_hB (z : ℕ) : cB z = gB.value z := by
  rfl
private theorem e_hBu (z : ℕ) : 9*cB z-1 = gBu.value z := by
  dsimp [cB, gBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[33] (BB z) = shortcutStep^[61] (9*cA z-1) := by
  rw [e_B, e_hAu]; exact joinEq (i:=33) (j:=61) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[76] (cA z) = shortcutStep^[88] (cC z) := by
  rw [e_hA, e_hC]; exact joinEq (i:=76) (j:=88) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[85] (9*cC z-1) = shortcutStep^[68] (9*cB z-1) := by
  rw [e_hCu, e_hBu]; exact joinEq (i:=85) (j:=68) (by decide +kernel) z

theorem meet4 (z : ℕ) : shortcutStep^[68] (cB z) = shortcutStep^[45] (9*BB z-1) := by
  rw [e_hB, e_Bu]; exact joinEq (i:=68) (j:=45) (by decide +kernel) z

/-- The cell's chain at every `Row314MiddleRaise.weight E L`, prices proved. -/
theorem chained (E : ℕ → Prop) (L z : ℕ) :
    Chain (Row314MiddleRaise.weight E L) (parent (hh z)) (parent (hh z)) [(cA z, true), (cC z, false), (cB z, true)] :=
  ⟨(facts_cA z).1, (facts_cA z).2.1, lt_cA E L z, ⟨_,_,meet1 z⟩, (facts_cC z).1, (facts_cC z).2.1, lt_cC E L z, ⟨_,_,meet2 z⟩, (facts_cB z).1, (facts_cB z).2.1, lt_cB E L z, ⟨_,_,meet3 z⟩, ⟨_,_,meet4 z⟩⟩

/-- Agreement below the caller at the current weight gives `Q` at the caller. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent (hh z))) :
    Q P (parent (hh z)) :=
  chain_pay inv (chained E L z) below

/-- The same, for every `h` in the class (every shell `s ≥ 43`). -/
theorem pay_class {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cls : (3*h+2) % 2^43 = 0) (ball : h % 3^13 = 1218366)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) : Q P (parent h) := by
  obtain ⟨z, rfl⟩ := (class_iff h).mp ⟨cls, ball⟩
  exact pay inv E L z below

end Ball1

/-! ### Ball 3: `h ≡ 3344935 mod 3^15`, `2^40 ∣ 3h+2`, 3 helpers
The class is `h = 8823222005607869098 + 15776790092376440832·z`; `B = 82+288h`. -/
namespace Ball3

abbrev hh (z : ℕ) : ℕ := 8823222005607869098+15776790092376440832*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 831724553293461209933120818+1487205431717171627858853888*z
abbrev cC (z : ℕ) : ℕ := 1077915021068325728073888338482+1927418239505454429705074638848*z
abbrev cB (z : ℕ) : ℕ := 1818981598052799666124446894130+3252518279165454350127313453056*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^40 = 0 ∧ h % 3^15 = 3344935) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem liveB (z : ℕ) : Live (BB z) :=
  live_of (hh z) (by simp only [hh]; omega) (by simp only [hh]; omega) (by simp only [hh]; omega)

theorem rowB (z : ℕ) : BB z % 576 = 82 := by simp only [BB, hh]; omega

/-- `3^8·cA + 208009910670 = 2^31·(B+110)`. -/
theorem form_cA (z : ℕ) : 3^8*cA z + 208009910670 = 2^31*(BB z+110) := by
  rw [show (3:ℕ)^8 = 6561 by norm_num, show (2:ℕ)^31 = 2147483648 by norm_num]
  simp only [cA, BB, hh]; omega

/-- `cA` is in `LowDonors`: Called (`of729_76`). -/
theorem low_cA (z : ℕ) : LowDonors (cA z) :=
  called_of (t:=176265409955652281428+315179916321896792064*z) Row314FootCallerCheap.Paired.of729_76 0 (by decide) rfl
    (foot_of Row314FootRank.CompanionBook.of81_28 0 (by decide) rfl
      (by simp only [value]; omega)) (by simp only [cA]; ring)

theorem facts_cA (z : ℕ) : 0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ cA z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(2887932476713406978934447+5163907749017957041176576*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cA (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cA z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cA z
  exact below_caller (rowB z) (liveB z) (low_cA z) five nr (live_cA z) lt E L

/-- `3^4·cC + 3282494144046 = 2^35·(B+110)`. -/
theorem form_cC (z : ℕ) : 3^4*cC z + 3282494144046 = 2^35*(BB z+110) := by
  rw [show (3:ℕ)^4 = 81 by norm_num, show (2:ℕ)^35 = 34359738368 by norm_num]
  simp only [cC, BB, hh]; omega

/-- `cC` is in `LowDonors`: JointInterior receipt `b41472_12772[0]` (`≡ 1579979314 mod 1207959552`). -/
theorem low_cC (z : ℕ) : LowDonors (cC z) :=
  interior_of Row314JointInterior.PathData.b41472_12772Path 0 (by decide) rfl (by simp only [cC]; omega)

theorem facts_cC (z : ℕ) : 0 < cC z ∧ cC z % 9 = 1 ∧ cC z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cC z) ∧ cC z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cC, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cC (z : ℕ) : Live (cC z) := by
  rw [show cC z = 82+288*(3742760489820575444701001175+6692424442727272325364842496*z) by simp only [cC]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cC (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cC z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cC z
  exact below_caller (rowB z) (liveB z) (low_cC z) five nr (live_cC z) lt E L

/-- `3^1·cB + 205874915178 = 2^31·(B+110)`. -/
theorem form_cB (z : ℕ) : 3^1*cB z + 205874915178 = 2^31*(BB z+110) := by
  rw [show (3:ℕ)^1 = 3 by norm_num, show (2:ℕ)^31 = 2147483648 by norm_num]
  simp only [cB, BB, hh]; omega

/-- `cB` is in `LowDonors`: JointInterior receipt `b41472_22194[0]` (`≡ 463603762 mod 301989888`). -/
theorem low_cB (z : ℕ) : LowDonors (cB z) :=
  interior_of Row314JointInterior.PathData.b41472_22194Path 0 (by decide) rfl (by simp only [cB]; omega)

theorem facts_cB (z : ℕ) : 0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cB z) ∧ cB z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(6315908326572221062932107271+11293466247102272049053171712*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cB (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cB z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cB z
  exact below_caller (rowB z) (liveB z) (low_cB z) five nr (live_cB z) lt E L

private abbrev fB : TriplingLowerAffineForm := ⟨2541087937615066300306,4543715546604414959616⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨22869791438535596702753,40893439919439734636544⟩
private abbrev gA : TriplingLowerAffineForm := ⟨831724553293461209933120818,1487205431717171627858853888⟩
private abbrev gAu : TriplingLowerAffineForm := ⟨7485520979641150889398087361,13384848885454544650729684992⟩
private abbrev gC : TriplingLowerAffineForm := ⟨1077915021068325728073888338482,1927418239505454429705074638848⟩
private abbrev gCu : TriplingLowerAffineForm := ⟨9701235189614931552664995046337,17346764155549089867345671749632⟩
private abbrev gB : TriplingLowerAffineForm := ⟨1818981598052799666124446894130,3252518279165454350127313453056⟩
private abbrev gBu : TriplingLowerAffineForm := ⟨16370834382475196995120022047169,29272664512489089151145821077504⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_hA (z : ℕ) : cA z = gA.value z := by
  rfl
private theorem e_hAu (z : ℕ) : 9*cA z-1 = gAu.value z := by
  dsimp [cA, gAu, TriplingLowerAffineForm.value]; omega
private theorem e_hC (z : ℕ) : cC z = gC.value z := by
  rfl
private theorem e_hCu (z : ℕ) : 9*cC z-1 = gCu.value z := by
  dsimp [cC, gCu, TriplingLowerAffineForm.value]; omega
private theorem e_hB (z : ℕ) : cB z = gB.value z := by
  rfl
private theorem e_hBu (z : ℕ) : 9*cB z-1 = gBu.value z := by
  dsimp [cB, gBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[30] (BB z) = shortcutStep^[61] (cA z) := by
  rw [e_B, e_hA]; exact joinEq (i:=30) (j:=61) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[74] (9*cA z-1) = shortcutStep^[78] (cC z) := by
  rw [e_hAu, e_hC]; exact joinEq (i:=74) (j:=78) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[80] (9*cC z-1) = shortcutStep^[76] (9*cB z-1) := by
  rw [e_hCu, e_hBu]; exact joinEq (i:=80) (j:=76) (by decide +kernel) z

theorem meet4 (z : ℕ) : shortcutStep^[76] (cB z) = shortcutStep^[45] (9*BB z-1) := by
  rw [e_hB, e_Bu]; exact joinEq (i:=76) (j:=45) (by decide +kernel) z

/-- The cell's chain at every `Row314MiddleRaise.weight E L`, prices proved. -/
theorem chained (E : ℕ → Prop) (L z : ℕ) :
    Chain (Row314MiddleRaise.weight E L) (parent (hh z)) (parent (hh z)) [(cA z, false), (cC z, false), (cB z, true)] :=
  ⟨(facts_cA z).1, (facts_cA z).2.1, lt_cA E L z, ⟨_,_,meet1 z⟩, (facts_cC z).1, (facts_cC z).2.1, lt_cC E L z, ⟨_,_,meet2 z⟩, (facts_cB z).1, (facts_cB z).2.1, lt_cB E L z, ⟨_,_,meet3 z⟩, ⟨_,_,meet4 z⟩⟩

/-- Agreement below the caller at the current weight gives `Q` at the caller. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent (hh z))) :
    Q P (parent (hh z)) :=
  chain_pay inv (chained E L z) below

/-- The same, for every `h` in the class (every shell `s ≥ 40`). -/
theorem pay_class {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cls : (3*h+2) % 2^40 = 0) (ball : h % 3^15 = 3344935)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) : Q P (parent h) := by
  obtain ⟨z, rfl⟩ := (class_iff h).mp ⟨cls, ball⟩
  exact pay inv E L z below

end Ball3

/-! ### Ball 4: `h ≡ 9649223 mod 3^15`, `2^40 ∣ 3h+2`, 2 helpers
The class is `h = 13568518478019340970 + 15776790092376440832·z`; `B = 82+288h`. -/
namespace Ball4

abbrev hh (z : ℕ) : ℕ := 13568518478019340970+15776790092376440832*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 1079191539227125265241772594+1254829583011363561005907968*z
abbrev cB (z : ℕ) : ℕ := 1438922052302833686988486450+1673106110681818081341210624*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^40 = 0 ∧ h % 3^15 = 9649223) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem liveB (z : ℕ) : Live (BB z) :=
  live_of (hh z) (by simp only [hh]; omega) (by simp only [hh]; omega) (by simp only [hh]; omega)

theorem rowB (z : ℕ) : BB z % 576 = 82 := by simp only [BB, hh]; omega

/-- `3^5·cA + 6437288586 = 2^26·(B+110)`. -/
theorem form_cA (z : ℕ) : 3^5*cA z + 6437288586 = 2^26*(BB z+110) := by
  rw [show (3:ℕ)^5 = 243 by norm_num, show (2:ℕ)^26 = 67108864 by norm_num]
  simp only [cA, BB, hh]; omega

/-- `cA` is in `LowDonors`: JointInterior receipt `b41472_33508[0]` (`≡ 2183959090 mod 1207959552`). -/
theorem low_cA (z : ℕ) : LowDonors (cA z) :=
  interior_of Row314JointInterior.PathData.b41472_33508Path 0 (by decide) rfl (by simp only [cA]; omega)

theorem facts_cA (z : ℕ) : 0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ cA z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(3747192844538629393200599+4357047163233901253492736*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cA (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cA z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cA z
  exact below_caller (rowB z) (liveB z) (low_cA z) five nr (live_cA z) lt E L

/-- `3^6·cB + 26145493662 = 2^28·(B+110)`. -/
theorem form_cB (z : ℕ) : 3^6*cB z + 26145493662 = 2^28*(BB z+110) := by
  rw [show (3:ℕ)^6 = 729 by norm_num, show (2:ℕ)^28 = 268435456 by norm_num]
  simp only [cB, BB, hh]; omega

/-- `cB` is in `LowDonors`: JointInterior receipt `b124416_60594[0]` (`≡ 1502115634 mod 603979776`). -/
theorem low_cB (z : ℕ) : LowDonors (cB z) :=
  interior_of Row314JointInterior.PathData.b124416_60594Path 0 (by decide) rfl (by simp only [cB]; omega)

theorem facts_cB (z : ℕ) : 0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cB z) ∧ cB z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(4996257126051505857598911+5809396217645201671323648*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cB (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cB z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cB z
  exact below_caller (rowB z) (liveB z) (low_cB z) five nr (live_cB z) lt E L

private abbrev fB : TriplingLowerAffineForm := ⟨3907733321669570199442,4543715546604414959616⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨35169599895026131794977,40893439919439734636544⟩
private abbrev gA : TriplingLowerAffineForm := ⟨1079191539227125265241772594,1254829583011363561005907968⟩
private abbrev gAu : TriplingLowerAffineForm := ⟨9712723853044127387175953345,11293466247102272049053171712⟩
private abbrev gB : TriplingLowerAffineForm := ⟨1438922052302833686988486450,1673106110681818081341210624⟩
private abbrev gBu : TriplingLowerAffineForm := ⟨12950298470725503182896378049,15057954996136362732070895616⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_hA (z : ℕ) : cA z = gA.value z := by
  rfl
private theorem e_hAu (z : ℕ) : 9*cA z-1 = gAu.value z := by
  dsimp [cA, gAu, TriplingLowerAffineForm.value]; omega
private theorem e_hB (z : ℕ) : cB z = gB.value z := by
  rfl
private theorem e_hBu (z : ℕ) : 9*cB z-1 = gBu.value z := by
  dsimp [cB, gBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[30] (BB z) = shortcutStep^[56] (cA z) := by
  rw [e_B, e_hA]; exact joinEq (i:=30) (j:=56) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[71] (9*cA z-1) = shortcutStep^[73] (9*cB z-1) := by
  rw [e_hAu, e_hBu]; exact joinEq (i:=71) (j:=73) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[68] (cB z) = shortcutStep^[40] (9*BB z-1) := by
  rw [e_hB, e_Bu]; exact joinEq (i:=68) (j:=40) (by decide +kernel) z

/-- The cell's chain at every `Row314MiddleRaise.weight E L`, prices proved. -/
theorem chained (E : ℕ → Prop) (L z : ℕ) :
    Chain (Row314MiddleRaise.weight E L) (parent (hh z)) (parent (hh z)) [(cA z, false), (cB z, true)] :=
  ⟨(facts_cA z).1, (facts_cA z).2.1, lt_cA E L z, ⟨_,_,meet1 z⟩, (facts_cB z).1, (facts_cB z).2.1, lt_cB E L z, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Agreement below the caller at the current weight gives `Q` at the caller. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent (hh z))) :
    Q P (parent (hh z)) :=
  chain_pay inv (chained E L z) below

/-- The same, for every `h` in the class (every shell `s ≥ 40`). -/
theorem pay_class {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cls : (3*h+2) % 2^40 = 0) (ball : h % 3^15 = 9649223)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) : Q P (parent h) := by
  obtain ⟨z, rfl⟩ := (class_iff h).mp ⟨cls, ball⟩
  exact pay inv E L z below

end Ball4

/-! ### Ball 5: `h ≡ 31090187 mod 3^17`, `2^44 ∣ 3h+2`, 2 helpers
The class is `h = 2010727080764507859626 + 2271857773302207479808·z`; `B = 82+288h`. -/
namespace Ball5

abbrev hh (z : ℕ) : ℕ := 2010727080764507859626+2271857773302207479808*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 23029352141506965159013505175346+26020146233323634801018507624448*z
abbrev cB (z : ℕ) : ℕ := 2274503915210564460149481235762+2569890986007272572940099518464*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^44 = 0 ∧ h % 3^17 = 31090187) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem liveB (z : ℕ) : Live (BB z) :=
  live_of (hh z) (by simp only [hh]; omega) (by simp only [hh]; omega) (by simp only [hh]; omega)

theorem rowB (z : ℕ) : BB z % 576 = 82 := by simp only [BB, hh]; omega

/-- `3^3·cA + 102791669178 = 2^30·(B+110)`. -/
theorem form_cA (z : ℕ) : 3^3*cA z + 102791669178 = 2^30*(BB z+110) := by
  rw [show (3:ℕ)^3 = 27 by norm_num, show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, BB, hh]; omega

/-- `cA` is in `LowDonors`: JointInterior receipt `b124416_65202[2]` (`≡ 439051751218 mod 173946175488`). -/
theorem low_cA (z : ℕ) : LowDonors (cA z) :=
  interior_of Row314JointInterior.PathData.b124416_65202Path 2 (by decide) rfl (by simp only [cA]; omega)

theorem facts_cA (z : ℕ) : 0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ cA z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(79963028269121406802130226303+90347729976818176392425373696*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cA (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cA z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cA z
  exact below_caller (rowB z) (liveB z) (low_cA z) five nr (live_cA z) lt E L

/-- `3^7·cB + 823988616666 = 2^33·(B+110)`. -/
theorem form_cB (z : ℕ) : 3^7*cB z + 823988616666 = 2^33*(BB z+110) := by
  rw [show (3:ℕ)^7 = 2187 by norm_num, show (2:ℕ)^33 = 8589934592 by norm_num]
  simp only [cB, BB, hh]; omega

/-- `cB` is in `LowDonors`: JointInterior receipt `b41472_28338[0]` (`≡ 1620665650 mod 603979776`). -/
theorem low_cB (z : ℕ) : LowDonors (cB z) :=
  interior_of Row314JointInterior.PathData.b41472_28338Path 0 (by decide) rfl (by simp only [cB]; omega)

theorem facts_cB (z : ℕ) : 0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cB z) ∧ cB z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(7897583038925571042185698735+8923232590303029767153123328*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cB (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cB z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cB z
  exact below_caller (rowB z) (liveB z) (low_cB z) five nr (live_cB z) lt E L

private abbrev fB : TriplingLowerAffineForm := ⟨579089399260178263572370,654295038711035754184704⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨5211804593341604372151329,5888655348399321787662336⟩
private abbrev gA : TriplingLowerAffineForm := ⟨23029352141506965159013505175346,26020146233323634801018507624448⟩
private abbrev gAu : TriplingLowerAffineForm := ⟨207264169273562686431121546578113,234181316099912713209166568620032⟩
private abbrev gB : TriplingLowerAffineForm := ⟨2274503915210564460149481235762,2569890986007272572940099518464⟩
private abbrev gBu : TriplingLowerAffineForm := ⟨20470535236895080141345331121857,23129018874065453156460895666176⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_hA (z : ℕ) : cA z = gA.value z := by
  rfl
private theorem e_hAu (z : ℕ) : 9*cA z-1 = gAu.value z := by
  dsimp [cA, gAu, TriplingLowerAffineForm.value]; omega
private theorem e_hB (z : ℕ) : cB z = gB.value z := by
  rfl
private theorem e_hBu (z : ℕ) : 9*cB z-1 = gBu.value z := by
  dsimp [cB, gBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[30] (BB z) = shortcutStep^[60] (cA z) := by
  rw [e_B, e_hA]; exact joinEq (i:=30) (j:=60) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[60] (9*cA z-1) = shortcutStep^[63] (9*cB z-1) := by
  rw [e_hAu, e_hBu]; exact joinEq (i:=60) (j:=63) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[82] (cB z) = shortcutStep^[49] (9*BB z-1) := by
  rw [e_hB, e_Bu]; exact joinEq (i:=82) (j:=49) (by decide +kernel) z

/-- The cell's chain at every `Row314MiddleRaise.weight E L`, prices proved. -/
theorem chained (E : ℕ → Prop) (L z : ℕ) :
    Chain (Row314MiddleRaise.weight E L) (parent (hh z)) (parent (hh z)) [(cA z, false), (cB z, true)] :=
  ⟨(facts_cA z).1, (facts_cA z).2.1, lt_cA E L z, ⟨_,_,meet1 z⟩, (facts_cB z).1, (facts_cB z).2.1, lt_cB E L z, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Agreement below the caller at the current weight gives `Q` at the caller. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent (hh z))) :
    Q P (parent (hh z)) :=
  chain_pay inv (chained E L z) below

/-- The same, for every `h` in the class (every shell `s ≥ 44`). -/
theorem pay_class {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cls : (3*h+2) % 2^44 = 0) (ball : h % 3^17 = 31090187)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) : Q P (parent h) := by
  obtain ⟨z, rfl⟩ := (class_iff h).mp ⟨cls, ball⟩
  exact pay inv E L z below

end Ball5

/-- The five ball classes at `h* = -2/3` (each a whole progression `h = hh z`). -/
def Cut (h : ℕ) : Prop :=
    ((3*h+2) % 2^43 = 0 ∧ h % 3^12 = 509778) ∨
    ((3*h+2) % 2^43 = 0 ∧ h % 3^13 = 1218366) ∨
    ((3*h+2) % 2^40 = 0 ∧ h % 3^15 = 3344935) ∨
    ((3*h+2) % 2^40 = 0 ∧ h % 3^15 = 9649223) ∨
    ((3*h+2) % 2^44 = 0 ∧ h % 3^17 = 31090187)

/-- Every cut index is paid at every `Row314MiddleRaise.weight E L`. -/
theorem cut_pay_at {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cut : Cut h) (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) :
    Q P (parent h) := by
  rcases cut with ⟨c,b⟩|⟨c,b⟩|⟨c,b⟩|⟨c,b⟩|⟨c,b⟩
  exacts [Ball0.pay_class inv E L c b below, Ball1.pay_class inv E L c b below, Ball3.pay_class inv E L c b below, Ball4.pay_class inv E L c b below, Ball5.pay_class inv E L c b below]

/-- The same at the current Middle rank, in the shape of `Row314MiddleCombinedCuts.cut_pay`. -/
theorem cut_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ} (cut : Cut h)
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Row314TariffBottom.parent h)) :
    P (Row314TariffBottom.parent h) ↔ P (9 * Row314TariffBottom.parent h - 1) :=
  cut_pay_at inv Row314MiddleFootprints.Allowed L cut below

#print axioms Ball0.pay_class
#print axioms Ball1.pay_class
#print axioms Ball3.pay_class
#print axioms Ball4.pay_class
#print axioms Ball5.pay_class
#print axioms cut_pay
#print axioms below_caller
end CollatzConjecture.Row314AnchorFloorChains
