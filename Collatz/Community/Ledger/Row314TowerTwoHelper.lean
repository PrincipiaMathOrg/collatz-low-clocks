import Collatz.Community.Ledger.Row314AnchorTwoHelper
import Collatz.Community.Ledger.LowerLaneSiblingRays

/-!
# Row 314: the two-helper tower rule on `h ≡ -1 (mod 2^39)`

Formalizes parts (1)–(3) of the maintainers' part m-2c401a5c90a0 (rule R of @DreamingOfClouds,
n-efbf7f6153). For `h = 2^39·m − 1` (`m ≥ 1`, written `h = hh z` with `m = z + 1`),
`B = 82 + 288h`, `c1 = 2^15(B+206) − 79406`, `c2 = 8(B+206) − 1646` (`helper_formula`):
* `meet1/2/3`: `T^25 B = T^40 c1`, `T^59 (9c1−1) = T^47 c2`, `T^20 (9c2−1) = T^17 (9B−1)`
  for every `z` (affine replay, fixed clocks);
* `facts`: `0 < cᵢ`, `cᵢ ≡ 1 (mod 9)`, `cᵢ = 82 + 288·indexᵢ` with
  `index1 = 2^54 m − 276`, `index2 = 2^42 m − 6`;
* `chained` / `pay`: for every weight `W` with `W c1 < W B` and `W c2 < W B`, the two helpers
  form a `Row314AnchorTwoHelper.Chain`, so `chain_pay` gives `Q P (parent h)`.
The fee comparison at `Row314BuyerFootprints.weight L` (part (4)) is not in this file.
-/

namespace CollatzConjecture.Row314TowerTwoHelper
open ThreeLowPairRank (Q)
open Row314CommonRank (parent)
open Row314AnchorTwoHelper (Chain chain_pay)

set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

/-- `h = 2^39 (z+1) − 1`. -/
abbrev hh (z : ℕ) : ℕ := 549755813887 + 549755813888*z
abbrev BB (z : ℕ) : ℕ := 82 + 288*hh z
/-- `c1 = 2^15 (B+206) − 79406` (`helper_formula`). -/
abbrev c1 (z : ℕ) : ℕ := 5188146770730731986 + 5188146770730811392*z
/-- `c2 = 8 (B+206) − 1646` (`helper_formula`). -/
abbrev c2 (z : ℕ) : ℕ := 1266637395196306 + 1266637395197952*z

theorem helper_formula (z : ℕ) :
    c1 z = 2^15*(BB z + 206) - 79406 ∧ c2 z = 8*(BB z + 206) - 1646 := by
  rw [show (2:ℕ)^15 = 32768 by norm_num]
  simp only [c1, c2, BB, hh]; constructor <;> omega

/-- The class `h ≡ −1 (mod 2^39)` is exactly `h = hh z`. -/
theorem class_iff (h : ℕ) : h % 2^39 = 2^39 - 1 ↔ ∃ z, h = hh z := by
  rw [show (2:ℕ)^39 = 549755813888 by norm_num]
  constructor
  · intro e; exact ⟨h / 549755813888, by simp only [hh]; omega⟩
  · rintro ⟨z, rfl⟩; simp only [hh]; omega

/-- Helper indices: `c1 = 82 + 288 (2^54 (z+1) − 276)`, `c2 = 82 + 288 (2^42 (z+1) − 6)`. -/
theorem index_eq (z : ℕ) :
    c1 z = 82 + 288*(18014398509481708 + 18014398509481984*z) ∧
    c2 z = 82 + 288*(4398046511098 + 4398046511104*z) := by
  simp only [c1, c2, BB, hh]; constructor <;> omega

private theorem eB (z : ℕ) : BB z = 158329674399538 + 158329674399744*z := by
  simp only [BB, hh]; omega
private theorem eBu (z : ℕ) : 9*BB z - 1 = 1424967069595841 + 1424967069597696*z := by
  simp only [BB, hh]; omega
private theorem e1 (z : ℕ) : c1 z = 5188146770730731986 + 5188146770730811392*z := rfl
private theorem e1u (z : ℕ) : 9*c1 z - 1 = 46693320936576587873 + 46693320936577302528*z := by
  simp only [c1, BB, hh]; omega
private theorem e2 (z : ℕ) : c2 z = 1266637395196306 + 1266637395197952*z := rfl
private theorem e2u (z : ℕ) : 9*c2 z - 1 = 11399736556766753 + 11399736556781568*z := by
  simp only [c2]; omega

theorem meet1 (z : ℕ) : shortcutStep^[25] (BB z) = shortcutStep^[40] (c1 z) := by
  rw [e1, eB]; exact LowerLaneSiblingRays.replay _ _ _ _ 25 40 (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[59] (9*c1 z - 1) = shortcutStep^[47] (c2 z) := by
  rw [e1u, e2]; exact LowerLaneSiblingRays.replay _ _ _ _ 59 47 (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[20] (9*c2 z - 1) = shortcutStep^[17] (9*BB z - 1) := by
  rw [e2u, eBu]; exact LowerLaneSiblingRays.replay _ _ _ _ 20 17 (by decide +kernel) z

theorem facts (z : ℕ) :
    0 < c1 z ∧ c1 z % 9 = 1 ∧ c1 z % 288 = 82 ∧ 0 < c2 z ∧ c2 z % 9 = 1 ∧ c2 z % 288 = 82 := by
  simp only [c1, c2]; omega

/-- The two helpers form a chain at every weight that prices both below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ) (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(c1 z, false), (c2 z, false)] := by
  obtain ⟨p1, r1, _, p2, r2, _⟩ := facts z
  exact ⟨p1, r1, o1, ⟨25, 40, meet1 z⟩, p2, r2, o2, ⟨59, 47, meet2 z⟩, ⟨20, 17, meet3 z⟩⟩

/-- Rule R: agreement below the caller gives `Q` at the caller, for every `h ≡ −1 mod 2^39`. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (o1 : W (c1 z) < W (BB z)) (o2 : W (c2 z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z o1 o2) below

#print axioms class_iff
#print axioms index_eq
#print axioms chained
#print axioms pay

end CollatzConjecture.Row314TowerTwoHelper
