import Collatz.Community.Ledger.Row314AnchorFloorChains

/-! Row 314 own height one, anchor `h = -2/3`: the shallow shells (follow-up to `Row314AnchorFloorChains`).

`Row314AnchorFloorChains` pays balls 0, 1, 3, 4, 5 of the drift-zero centre from `2^K ∣ 3h+2` with
`K = 43, 43, 40, 40, 44`, and ball 2 only had `Row314AnchorTwoHelper`'s chain, whose helper prices are
hypotheses. Here balls 0, 1, 2, 5 get new chains valid on the whole class `2^40 ∣ 3h+2` (every shell
`s ≥ 40`, every odd cofactor), each helper of fee 1 at `Row314MiddleRaise.weight E L` for every `E`, with
the price proved exactly as in `Row314AnchorFloorChains` (`unit_of_low`, `caller_fee`, `below_caller`):

* balls 0, 1: two helpers, both `Row314JointInterior` receipts;
* ball 2: a single `Row314JointInterior` helper;
* ball 5: two helpers, one `Row314JointInterior` receipt and one `Row314DirectSupport` gate.

The helpers were found by an exact join on the cell's affine forms (signature `(T^v c₀, 3^o·D/2^v)` at
`v = v₂ D`), not by the centre-anchored cycle join, which is what lets the clocks fit at `K = 40`.
`Cut`/`cut_pay` have the shape of `Row314AnchorFloorChains.cut_pay`. The union, `full_coverage`, pays all
six Shield balls on `2^40 ∣ 3h+2`, using `Row314AnchorFloorChains.Ball3`/`Ball4` for balls 3 and 4. -/

namespace CollatzConjecture.Row314AnchorFloorChainsShallow

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314SmallerTransfers (Meets)
open Row314CommonRank (parent)
open Row314AnchorTwoHelper (Chain chain_pay)
open Row314LocalizedFootprints (LowDonors)
open Row314AnchorFloorChains (below_caller)
open private joinEq live_of class_gen from Collatz.Community.Ledger.Row314AnchorTwoHelper

private theorem interior_of {rs : List Row314FootInterior.Receipt} (tag : Row314JointInterior.PathData rs)
    (i : ℕ) (hi : i < rs.length) {K S c : ℕ} (form : (rs[i]'hi).gate.form = ⟨K,S⟩)
    (cong : c % S = K % S) : LowDonors c := by
  refine Or.inr (Or.inl ⟨rs, tag, rs[i]'hi, List.getElem_mem .., ?_⟩)
  rw [form]; exact cong


/-! ### Ball 0: `h ≡ 509778 mod 3^12`, `2^40 ∣ 3h+2`, 2 helpers
The class is `h = 347193519710579370 + 584325558976905216·z`; `B = 82+288h`. -/
namespace Ball0

abbrev hh (z : ℕ) : ℕ := 347193519710579370+584325558976905216*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 59580117588554191832088365362+100273143182115802266829062144*z
abbrev cB (z : ℕ) : ℕ := 16756908071780866451922210610+28201821519970069387545673728*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^40 = 0 ∧ h % 3^12 = 509778) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem liveB (z : ℕ) : Live (BB z) :=
  live_of (hh z) (by simp only [hh]; omega) (by simp only [hh]; omega) (by simp only [hh]; omega)

theorem rowB (z : ℕ) : BB z % 576 = 82 := by simp only [BB, hh]; omega

/-- `3^10·cA + 3432731614396926 = 2^45·(B+110)`. -/
theorem form_cA (z : ℕ) : 3^10*cA z + 3432731614396926 = 2^45*(BB z+110) := by
  rw [show (3:ℕ)^10 = 59049 by norm_num, show (2:ℕ)^45 = 35184372088832 by norm_num]
  simp only [cA, BB, hh]; omega

/-- `cA` is in `LowDonors`: JointInterior receipt `b124416_23730[0]` (`≡ 11506862386 mod 9663676416`). -/
theorem low_cA (z : ℕ) : LowDonors (cA z) :=
  interior_of Row314JointInterior.PathData.b124416_23730Path 0 (by decide) rfl (by simp only [cA]; omega)

theorem facts_cA (z : ℕ) : 0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ cA z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(206875408293590943861417935+348170636049013202315378688*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cA (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cA z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cA z
  exact below_caller (rowB z) (liveB z) (low_cA z) five nr (live_cA z) lt E L

/-- `3^8·cB + 112867048083342 = 2^40·(B+110)`. -/
theorem form_cB (z : ℕ) : 3^8*cB z + 112867048083342 = 2^40*(BB z+110) := by
  rw [show (3:ℕ)^8 = 6561 by norm_num, show (2:ℕ)^40 = 1099511627776 by norm_num]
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
  rw [show cB z = 82+288*(58183708582572452958063231+97922991388784963151200256*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cB (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cB z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cB z
  exact below_caller (rowB z) (liveB z) (low_cB z) five nr (live_cB z) lt E L

private abbrev fB : TriplingLowerAffineForm := ⟨99991733676646858642,168285760985348702208⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨899925603089821727777,1514571848868138319872⟩
private abbrev gA : TriplingLowerAffineForm := ⟨59580117588554191832088365362,100273143182115802266829062144⟩
private abbrev gAu : TriplingLowerAffineForm := ⟨536221058296987726488795288257,902458288639042220401461559296⟩
private abbrev gB : TriplingLowerAffineForm := ⟨16756908071780866451922210610,28201821519970069387545673728⟩
private abbrev gBu : TriplingLowerAffineForm := ⟨150812172646027798067299895489,253816393679730624487911063552⟩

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

theorem meet1 (z : ℕ) : shortcutStep^[22] (BB z) = shortcutStep^[67] (9*cA z-1) := by
  rw [e_B, e_hAu]; exact joinEq (i:=22) (j:=67) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[88] (cA z) = shortcutStep^[83] (cB z) := by
  rw [e_hA, e_hB]; exact joinEq (i:=88) (j:=83) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[70] (9*cB z-1) = shortcutStep^[30] (9*BB z-1) := by
  rw [e_hBu, e_Bu]; exact joinEq (i:=70) (j:=30) (by decide +kernel) z

/-- The cell's chain at every `Row314MiddleRaise.weight E L`, prices proved. -/
theorem chained (E : ℕ → Prop) (L z : ℕ) :
    Chain (Row314MiddleRaise.weight E L) (parent (hh z)) (parent (hh z)) [(cA z, true), (cB z, false)] :=
  ⟨(facts_cA z).1, (facts_cA z).2.1, lt_cA E L z, ⟨_,_,meet1 z⟩, (facts_cB z).1, (facts_cB z).2.1, lt_cB E L z, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent (hh z))) :
    Q P (parent (hh z)) :=
  chain_pay inv (chained E L z) below

/-- Every `h` of ball 0 with `2^40 ∣ 3h+2` (every shell `s ≥ 40`). -/
theorem pay_class {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cls : (3*h+2) % 2^40 = 0) (ball : h % 3^12 = 509778)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) : Q P (parent h) := by
  obtain ⟨z, rfl⟩ := (class_iff h).mp ⟨cls, ball⟩
  exact pay inv E L z below

end Ball0

/-! ### Ball 1: `h ≡ 1218366 mod 3^13`, `2^40 ∣ 3h+2`, 2 helpers
The class is `h = 1710619823990024874 + 1752976676930715648·z`; `B = 82+288h`. -/
namespace Ball1

abbrev hh (z : ℕ) : ℕ := 1710619823990024874+1752976676930715648*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 293550785013491063788022843698+300819429546347406800487186432*z
abbrev cB (z : ℕ) : ℕ := 82561158285044361689528782642+84605464559910208162637021184*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^40 = 0 ∧ h % 3^13 = 1218366) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem liveB (z : ℕ) : Live (BB z) :=
  live_of (hh z) (by simp only [hh]; omega) (by simp only [hh]; omega) (by simp only [hh]; omega)

theorem rowB (z : ℕ) : BB z % 576 = 82 := by simp only [BB, hh]; omega

/-- `3^10·cA + 3432731614396926 = 2^45·(B+110)`. -/
theorem form_cA (z : ℕ) : 3^10*cA z + 3432731614396926 = 2^45*(BB z+110) := by
  rw [show (3:ℕ)^10 = 59049 by norm_num, show (2:ℕ)^45 = 35184372088832 by norm_num]
  simp only [cA, BB, hh]; omega

/-- `cA` is in `LowDonors`: JointInterior receipt `b124416_23730[0]` (`≡ 11506862386 mod 9663676416`). -/
theorem low_cA (z : ℕ) : LowDonors (cA z) :=
  interior_of Row314JointInterior.PathData.b124416_23730Path 0 (by decide) rfl (by simp only [cA]; omega)

theorem facts_cA (z : ℕ) : 0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ cA z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(1019273559074621749263968207+1044511908147039606946136064*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cA (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cA z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cA z
  exact below_caller (rowB z) (liveB z) (low_cA z) five nr (live_cA z) lt E L

/-- `3^8·cB + 112867048083342 = 2^40·(B+110)`. -/
theorem form_cB (z : ℕ) : 3^8*cB z + 112867048083342 = 2^40*(BB z+110) := by
  rw [show (3:ℕ)^8 = 6561 by norm_num, show (2:ℕ)^40 = 1099511627776 by norm_num]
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
  rw [show cB z = 82+288*(286670688489737366977530495+293768974166354889453600768*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cB (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cB z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cB z
  exact below_caller (rowB z) (liveB z) (low_cB z) five nr (live_cB z) lt E L

private abbrev fB : TriplingLowerAffineForm := ⟨492658509309127163794,504857282956046106624⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨4433926583782144474145,4543715546604414959616⟩
private abbrev gA : TriplingLowerAffineForm := ⟨293550785013491063788022843698,300819429546347406800487186432⟩
private abbrev gAu : TriplingLowerAffineForm := ⟨2641957065121419574092205593281,2707374865917126661204384677888⟩
private abbrev gB : TriplingLowerAffineForm := ⟨82561158285044361689528782642,84605464559910208162637021184⟩
private abbrev gBu : TriplingLowerAffineForm := ⟨743050424565399255205759043777,761449181039191873463733190656⟩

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

theorem meet1 (z : ℕ) : shortcutStep^[22] (BB z) = shortcutStep^[67] (9*cA z-1) := by
  rw [e_B, e_hAu]; exact joinEq (i:=22) (j:=67) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[88] (cA z) = shortcutStep^[83] (cB z) := by
  rw [e_hA, e_hB]; exact joinEq (i:=88) (j:=83) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[70] (9*cB z-1) = shortcutStep^[30] (9*BB z-1) := by
  rw [e_hBu, e_Bu]; exact joinEq (i:=70) (j:=30) (by decide +kernel) z

/-- The cell's chain at every `Row314MiddleRaise.weight E L`, prices proved. -/
theorem chained (E : ℕ → Prop) (L z : ℕ) :
    Chain (Row314MiddleRaise.weight E L) (parent (hh z)) (parent (hh z)) [(cA z, true), (cB z, false)] :=
  ⟨(facts_cA z).1, (facts_cA z).2.1, lt_cA E L z, ⟨_,_,meet1 z⟩, (facts_cB z).1, (facts_cB z).2.1, lt_cB E L z, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent (hh z))) :
    Q P (parent (hh z)) :=
  chain_pay inv (chained E L z) below

/-- Every `h` of ball 1 with `2^40 ∣ 3h+2` (every shell `s ≥ 40`). -/
theorem pay_class {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cls : (3*h+2) % 2^40 = 0) (ball : h % 3^13 = 1218366)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) : Q P (parent h) := by
  obtain ⟨z, rfl⟩ := (class_iff h).mp ⟨cls, ball⟩
  exact pay inv E L z below

end Ball1

/-! ### Ball 2: `h ≡ 2502526 mod 3^14`, `2^40 ∣ 3h+2`, 1 helper
The class is `h = 4948964142278683306 + 5258930030792146944·z`; `B = 82+288h`. -/
namespace Ball2

abbrev hh (z : ℕ) : ℕ := 4948964142278683306+5258930030792146944*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 8846527248702967220814350386+9400607173323356462515224576*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^40 = 0 ∧ h % 3^14 = 2502526) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem liveB (z : ℕ) : Live (BB z) :=
  live_of (hh z) (by simp only [hh]; omega) (by simp only [hh]; omega) (by simp only [hh]; omega)

theorem rowB (z : ℕ) : BB z % 576 = 82 := by simp only [BB, hh]; omega

/-- `3^11·cA + 104050951651578 = 2^40·(B+110)`. -/
theorem form_cA (z : ℕ) : 3^11*cA z + 104050951651578 = 2^40*(BB z+110) := by
  rw [show (3:ℕ)^11 = 177147 by norm_num, show (2:ℕ)^40 = 1099511627776 by norm_num]
  simp only [cA, BB, hh]; omega

/-- `cA` is in `LowDonors`: JointInterior receipt `b41472_22194[0]` (`≡ 463603762 mod 301989888`). -/
theorem low_cA (z : ℕ) : LowDonors (cA z) :=
  interior_of Row314JointInterior.PathData.b41472_22194Path 0 (by decide) rfl (by simp only [cA]; omega)

theorem facts_cA (z : ℕ) : 0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ cA z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(30717108502440858405605383+32640997129594987717066752*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cA (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cA z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cA z
  exact below_caller (rowB z) (liveB z) (low_cA z) five nr (live_cA z) lt E L

private abbrev fB : TriplingLowerAffineForm := ⟨1425301672976260792210,1514571848868138319872⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨12827715056786347129889,13631146639813244878848⟩
private abbrev gA : TriplingLowerAffineForm := ⟨8846527248702967220814350386,9400607173323356462515224576⟩
private abbrev gAu : TriplingLowerAffineForm := ⟨79618745238326704987329153473,84605464559910208162637021184⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_hA (z : ℕ) : cA z = gA.value z := by
  rfl
private theorem e_hAu (z : ℕ) : 9*cA z-1 = gAu.value z := by
  dsimp [cA, gAu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[27] (BB z) = shortcutStep^[67] (9*cA z-1) := by
  rw [e_B, e_hAu]; exact joinEq (i:=27) (j:=67) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[83] (cA z) = shortcutStep^[43] (9*BB z-1) := by
  rw [e_hA, e_Bu]; exact joinEq (i:=83) (j:=43) (by decide +kernel) z

/-- The cell's chain at every `Row314MiddleRaise.weight E L`, prices proved. -/
theorem chained (E : ℕ → Prop) (L z : ℕ) :
    Chain (Row314MiddleRaise.weight E L) (parent (hh z)) (parent (hh z)) [(cA z, true)] :=
  ⟨(facts_cA z).1, (facts_cA z).2.1, lt_cA E L z, ⟨_,_,meet1 z⟩, ⟨_,_,meet2 z⟩⟩

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent (hh z))) :
    Q P (parent (hh z)) :=
  chain_pay inv (chained E L z) below

/-- Every `h` of ball 2 with `2^40 ∣ 3h+2` (every shell `s ≥ 40`). -/
theorem pay_class {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cls : (3*h+2) % 2^40 = 0) (ball : h % 3^14 = 2502526)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) : Q P (parent h) := by
  obtain ⟨z, rfl⟩ := (class_iff h).mp ⟨cls, ball⟩
  exact pay inv E L z below

end Ball2

/-! ### Ball 5: `h ≡ 31090187 mod 3^17`, `2^40 ∣ 3h+2`, 2 helpers
The class is `h = 22851529125076314794 + 141991110831387967488·z`; `B = 82+288h`. -/
namespace Ball5

abbrev hh (z : ℕ) : ℕ := 22851529125076314794+141991110831387967488*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 25849302454200958826894157106+160618186625454535808756219904*z
abbrev cB (z : ℕ) : ℕ := 245089682528720202210555601714+1522898362078383746927466381312*z

theorem class_iff (h : ℕ) :
    ((3*h+2) % 2^40 = 0 ∧ h % 3^17 = 31090187) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem liveB (z : ℕ) : Live (BB z) :=
  live_of (hh z) (by simp only [hh]; omega) (by simp only [hh]; omega) (by simp only [hh]; omega)

theorem rowB (z : ℕ) : BB z % 576 = 82 := by simp only [BB, hh]; omega

/-- `3^7·cA + 823988616666 = 2^33·(B+110)`. -/
theorem form_cA (z : ℕ) : 3^7*cA z + 823988616666 = 2^33*(BB z+110) := by
  rw [show (3:ℕ)^7 = 2187 by norm_num, show (2:ℕ)^33 = 8589934592 by norm_num]
  simp only [cA, BB, hh]; omega

/-- `cA` is in `LowDonors`: JointInterior receipt `b41472_28338[0]` (`≡ 1620665650 mod 603979776`). -/
theorem low_cA (z : ℕ) : LowDonors (cA z) :=
  interior_of Row314JointInterior.PathData.b41472_28338Path 0 (by decide) rfl (by simp only [cA]; omega)

theorem facts_cA (z : ℕ) : 0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ cA z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(89754522410419995926715823+557702036893939360447070208*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cA (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cA z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cA z
  exact below_caller (rowB z) (liveB z) (low_cA z) five nr (live_cA z) lt E L

/-- `3^10·cB + 210728887506942 = 2^41·(B+110)`. -/
theorem form_cB (z : ℕ) : 3^10*cB z + 210728887506942 = 2^41*(BB z+110) := by
  rw [show (3:ℕ)^10 = 59049 by norm_num, show (2:ℕ)^41 = 2199023255552 by norm_num]
  simp only [cB, BB, hh]; omega

/-- `cB` is in `LowDonors`: DirectSupport `gate5` (`14296163122+9663676416·t`). -/
theorem low_cB (z : ℕ) : LowDonors (cB z) :=
  Or.inr (Or.inr (Or.inl (by
    rw [show cB z = 14296163122+9663676416*(25361950460481995737+157589958160948396032*z) by simp only [cB]; ring]
    exact Row314DirectSupport.Donors.gate5 _)))

theorem facts_cB (z : ℕ) : 0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (cB z) ∧ cB z < 2^30 * BB z := by
  unfold Row314OwnThreeFourFive.Raised
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(851005842113611813231095839+5287841534994388010164813824*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem lt_cB (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (cB z) < Row314MiddleRaise.weight E L (BB z) := by
  obtain ⟨_,_,five,nr,lt⟩ := facts_cB z
  exact below_caller (rowB z) (liveB z) (low_cB z) five nr (live_cB z) lt E L

private abbrev fB : TriplingLowerAffineForm := ⟨6581240388021978660754,40893439919439734636544⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨59231163492197807946785,368040959274957611728896⟩
private abbrev gA : TriplingLowerAffineForm := ⟨25849302454200958826894157106,160618186625454535808756219904⟩
private abbrev gAu : TriplingLowerAffineForm := ⟨232643722087808629442047413953,1445563679629090822278805979136⟩
private abbrev gB : TriplingLowerAffineForm := ⟨245089682528720202210555601714,1522898362078383746927466381312⟩
private abbrev gBu : TriplingLowerAffineForm := ⟨2205807142758481819895000415425,13706085258705453722347197431808⟩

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

theorem meet1 (z : ℕ) : shortcutStep^[24] (BB z) = shortcutStep^[57] (9*cA z-1) := by
  rw [e_B, e_hAu]; exact joinEq (i:=24) (j:=57) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[77] (cA z) = shortcutStep^[85] (cB z) := by
  rw [e_hA, e_hB]; exact joinEq (i:=77) (j:=85) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[86] (9*cB z-1) = shortcutStep^[45] (9*BB z-1) := by
  rw [e_hBu, e_Bu]; exact joinEq (i:=86) (j:=45) (by decide +kernel) z

/-- The cell's chain at every `Row314MiddleRaise.weight E L`, prices proved. -/
theorem chained (E : ℕ → Prop) (L z : ℕ) :
    Chain (Row314MiddleRaise.weight E L) (parent (hh z)) (parent (hh z)) [(cA z, true), (cB z, false)] :=
  ⟨(facts_cA z).1, (facts_cA z).2.1, lt_cA E L z, ⟨_,_,meet1 z⟩, (facts_cB z).1, (facts_cB z).2.1, lt_cB E L z, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L z : ℕ)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent (hh z))) :
    Q P (parent (hh z)) :=
  chain_pay inv (chained E L z) below

/-- Every `h` of ball 5 with `2^40 ∣ 3h+2` (every shell `s ≥ 40`). -/
theorem pay_class {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cls : (3*h+2) % 2^40 = 0) (ball : h % 3^17 = 31090187)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) : Q P (parent h) := by
  obtain ⟨z, rfl⟩ := (class_iff h).mp ⟨cls, ball⟩
  exact pay inv E L z below

end Ball5

/-- The four new ball classes at `h* = -2/3`, each the whole progression `2^40 ∣ 3h+2`. -/
def Cut (h : ℕ) : Prop :=
    ((3*h+2) % 2^40 = 0 ∧ h % 3^12 = 509778) ∨
    ((3*h+2) % 2^40 = 0 ∧ h % 3^13 = 1218366) ∨
    ((3*h+2) % 2^40 = 0 ∧ h % 3^14 = 2502526) ∨
    ((3*h+2) % 2^40 = 0 ∧ h % 3^17 = 31090187)

theorem cut_pay_at {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cut : Cut h) (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) :
    Q P (parent h) := by
  rcases cut with ⟨c,b⟩|⟨c,b⟩|⟨c,b⟩|⟨c,b⟩
  exacts [Ball0.pay_class inv E L c b below, Ball1.pay_class inv E L c b below, Ball2.pay_class inv E L c b below, Ball5.pay_class inv E L c b below]

/-- The same at the current Middle rank, in the shape of `Row314MiddleCombinedCuts.cut_pay`. -/
theorem cut_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ} (cut : Cut h)
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Row314TariffBottom.parent h)) :
    P (Row314TariffBottom.parent h) ↔ P (9 * Row314TariffBottom.parent h - 1) :=
  cut_pay_at inv Row314MiddleFootprints.Allowed L cut below

/-- **All six Shield balls of the drift-zero centre are paid on `2^40 ∣ 3h+2`**, every shell `s ≥ 40` and
every odd cofactor, at `Row314MiddleRaise.weight E L` for every `E`, with every helper price proved
(balls 3, 4 from `Row314AnchorFloorChains`, the others from this file). -/
theorem full_coverage {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ) {h : ℕ}
    (cls : (3*h+2) % 2^40 = 0)
    (ball : h % 3^12 = 509778 ∨ h % 3^13 = 1218366 ∨ h % 3^14 = 2502526 ∨ h % 3^15 = 3344935 ∨
      h % 3^15 = 9649223 ∨ h % 3^17 = 31090187)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) : Q P (parent h) := by
  rcases ball with b|b|b|b|b|b
  · exact Ball0.pay_class inv E L cls b below
  · exact Ball1.pay_class inv E L cls b below
  · exact Ball2.pay_class inv E L cls b below
  · exact Row314AnchorFloorChains.Ball3.pay_class inv E L cls b below
  · exact Row314AnchorFloorChains.Ball4.pay_class inv E L cls b below
  · exact Ball5.pay_class inv E L cls b below

/-- `full_coverage` at the current Middle rank. -/
theorem full_coverage_middle {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ}
    (cls : (3*h+2) % 2^40 = 0)
    (ball : h % 3^12 = 509778 ∨ h % 3^13 = 1218366 ∨ h % 3^14 = 2502526 ∨ h % 3^15 = 3344935 ∨
      h % 3^15 = 9649223 ∨ h % 3^17 = 31090187)
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Row314TariffBottom.parent h)) :
    P (Row314TariffBottom.parent h) ↔ P (9 * Row314TariffBottom.parent h - 1) :=
  full_coverage inv Row314MiddleFootprints.Allowed L cls ball below

#print axioms Ball0.pay_class
#print axioms Ball1.pay_class
#print axioms Ball2.pay_class
#print axioms Ball5.pay_class
#print axioms cut_pay
#print axioms full_coverage
#print axioms full_coverage_middle
end CollatzConjecture.Row314AnchorFloorChainsShallow
