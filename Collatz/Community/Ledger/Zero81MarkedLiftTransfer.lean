import Collatz.Community.Ledger.Zero81RankPurchases

/-! # A formal transfer on a Nine-marked donor lift (part lean-c5fc992edc93)

On the 491 rows of `Zero81HeightThreeCells` where nine of the 27 donor lifts are marked, the old purchase
`Zero81RankPurchases.successor` fails. It needs `Safe (C w n)`, and the donor is `Nine`.
This file transfers one such lift.

The cell is `w = ⟨88987082104, 94143178827, 37414542165787, 39582418599936, 36,0,36,0, true, 550933569, 10460353203⟩`
(`Zero81HeightThreeTable1.block0`). On its lift `n = 9 + 27m` the donor is
`C = 393656309565211 + 1068725302198272 m ≡ 241435 (mod 248832)`, which is `Nine`.

The replacement uses two helpers `D = 18313291 + 18874368 t` and `E = 814843 + 839808 t`, with `C = 241435 + 248832 t`:
* `T^11 D = C`, `T^3 (9C-1) = E` and `T^19 (9D-1) = T^5 (9E-1)`. These are exact affine identities in `m`.
* `D ≡ 1099` and `E ≡ 379 (mod 1152)`, so both lie in row 303 with `¬ 64 ∣ 3x-1`.
  Both are `Safe` for every `m`, by a gcd-avoidance check against the nine marks and 11035.
  So `ThreeHeightSixRank.W D = 81 D` and `W E = 81 E` (`price81`).
* `floor57`: every row-224 bottom parent has `81·57·B ≤ ThreeHeightSixRank.W B`. The factor 57 comes from
  `ThreeHeightFourTransferRank` off row 303. On this lift `E < D < 57 B`, coefficientwise.

Hence `paid_marked_lift`: the strict `Below` at the actual parent `B` buys `Q(D)` and `Q(E)`, therefore `Q(C)`,
therefore `Q(B)` through the cell's contacts. The proof needs no budget at the marked donor `C`. -/

namespace CollatzConjecture.Zero81MarkedLiftTransfer
open Function Zero81HeightThreeCells TriplingNineStackedThree
open ThreeHeightFourNineRank (Nine)
open ThreeHeightSixGateCertificates (Form value upper endpoint Avoids)
open Zero81RankPurchases (Safe)
open private low303 from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private shared_bottom_ge from Collatz.Community.Ledger.ThreeDeepShiftRank
open private endpoint_value upper_value avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- The height-three wallet: `81·57·b ≤ W b` at every bottom parent off row 303. -/
theorem floor57 (b : ℕ) (bot : Bottom b) (row : b%144 ≠ 91) : 81*57*b ≤ ThreeHeightSixRank.W b := by
  have s := shared_bottom_ge b bot
  have t : ThreeHeightFourTransferRank.W b = 57*ThreeSharedEndpointRank.W b := by
    delta ThreeHeightFourTransferRank.W
    split
    · next h => exact absurd h.1 row
    · rfl
  calc
    81*57*b = 57*(81*b) := by ring
    _ ≤ 57*ThreeSharedEndpointRank.W b := Nat.mul_le_mul_left _ s
    _ = ThreeHeightFourTransferRank.W b := t.symm
    _ ≤ ThreeHeightFourNineRank.W b := by
      delta ThreeHeightFourNineRank.W
      split <;> omega
    _ ≤ ThreeAllRowsDropRank.W b := by
      delta ThreeAllRowsDropRank.W
      split <;> omega
    _ ≤ ThreeDeepShiftRank.W b := by
      delta ThreeDeepShiftRank.W
      split
      · exact le_rfl
      · exact Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ ThreeCompanionSevenRank.W b := by
      delta ThreeCompanionSevenRank.W
      split
      · exact le_rfl
      · exact Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ ThreeHeightSixRank.W b := by
      delta ThreeHeightSixRank.W
      split
      · exact le_rfl
      · exact Nat.le_mul_of_pos_left _ (by decide)

/-- The successor price `81 c` for a safe row-303 helper, off the `i ≡ 5 (mod 8)` stratum. -/
theorem price81 (c : ℕ) (row : c%144=91) (not64 : ¬64∣3*c-1) (ii : (c/144)%8≠5) (safe : Safe c) :
    ThreeHeightSixRank.W c=81*c := by
  obtain ⟨mark,nine⟩:=safe
  have not128 : ¬2^7∣3*c-1 := fun h=>not64 ((by decide : 64∣2^7).trans h)
  have not12 : ¬2^12∣3*c-1 := fun h=>not64 ((by decide : 64∣2^12).trans h)
  have not21 : ¬2^21∣3*c-1 := fun h=>not64 ((by decide : 64∣2^21).trans h)
  have cheap : ThreeCompanionSevenRank.Cheap7 c := Or.inr (Or.inl ⟨row,not128,mark,nine⟩)
  have low : ThreeDeepShiftRank.Cheap c := Or.inr (Or.inl ⟨row,not128,mark,nine⟩)
  have h6 : ¬ThreeHeightSixGateCertificates.Height6 c := fun h=>not64 h.2.1
  delta ThreeHeightSixRank.W
  rw [ite_eq_left ⟨cheap,h6⟩]
  delta ThreeCompanionSevenRank.W
  rw [ite_eq_left cheap]
  delta ThreeDeepShiftRank.W
  rw [ite_eq_left low]
  delta ThreeAllRowsDropRank.W
  rw [ite_eq_left (Or.inr (Or.inl ⟨row,not12,mark,nine⟩))]
  delta ThreeHeightFourNineRank.W
  rw [ite_eq_left (Or.inr (Or.inl ⟨row,not21,mark,nine⟩))]
  delta ThreeHeightFourTransferRank.W
  rw [ite_eq_left ⟨row,not21,mark⟩]
  let i:=c/144
  have e : c=91+144*i := by unfold i;omega
  have ih : ¬2^21∣272+432*i := by
    have eq : 272+432*i=3*c-1 := by omega
    rw [eq];exact not21
  have ii' : i%8≠5 := ii
  rw [e,low303 i ih,residueRank_303,ite_eq_right ii']

def nineList : List ℕ := [1819, 11035, 57115, 66331, 93979, 158491, 167707, 176923, 241435]

/-- A whole affine progression avoiding every mark is `Safe` at every point. -/
theorem safe_of {a s : ℕ} (h1 : ∀ r ∈ nineList, Avoids a s 248832 r) (h2 : Avoids a s 82944 11035)
    (m : ℕ) : Safe (a+s*m) := by
  refine ⟨avoids_at h2 m, fun nine => ?_⟩
  have mem : (a+s*m) % 248832 ∈ nineList := nine
  exact avoids_at (h1 _ mem) m rfl

/-- The cell `k = 88987082104` of `Zero81HeightThreeTable1.block0`. -/
def cell : Cell := ⟨88987082104,94143178827,37414542165787,39582418599936,36,0,36,0,true,550933569,10460353203⟩

theorem cell_good : good cell = true := by decide +kernel

def Bform : Form := ⟨539294798331316, 1464114717117504⟩
def Cform : Form := ⟨393656309565211, 1068725302198272⟩
def Dform : Form := ⟨29859560073687115, 81064793292668928⟩
def Eform : Form := ⟨1328590044782587, 3606947894919168⟩

private theorem vB (m : ℕ) : value Bform m = 539294798331316+1464114717117504*m := rfl
private theorem vC (m : ℕ) : value Cform m = 393656309565211+1068725302198272*m := rfl
private theorem vD (m : ℕ) : value Dform m = 29859560073687115+81064793292668928*m := rfl
private theorem vE (m : ℕ) : value Eform m = 1328590044782587+3606947894919168*m := rfl

theorem B_eq (m : ℕ) : B cell (9+27*m) = value Bform m := by
  show 244+576*88987082104+576*94143178827*(9+27*m) = 539294798331316+1464114717117504*m
  ring

theorem C_eq (m : ℕ) : C cell (9+27*m) = value Cform m := by
  show 37414542165787+39582418599936*(9+27*m) = 393656309565211+1068725302198272*m
  ring

/-- The old donor is marked on the whole lift. -/
theorem marked (m : ℕ) : Nine (C cell (9+27*m)) := by
  rw [C_eq]
  have r : value Cform m % 248832 = 241435 := by
    show (393656309565211+1068725302198272*m) % 248832 = 241435
    omega
  show value Cform m % 248832 ∈ nineList
  rw [r]
  decide

private theorem label {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k x : ℕ) :
    P x↔P (shortcutStep^[k] x) := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem meet {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {i j x y : ℕ}
    (e : shortcutStep^[i] x=shortcutStep^[j] y) : P x↔P y := by
  have a := label inv i x
  rw [e] at a
  exact a.trans (label inv j y).symm

theorem contacts (m : ℕ) :
    shortcutStep^[11] (value Dform m) = value Cform m ∧
    shortcutStep^[3] (9*value Cform m-1) = value Eform m ∧
    shortcutStep^[19] (9*value Dform m-1) = shortcutStep^[5] (9*value Eform m-1) := by
  have a : endpoint Dform 11 = Cform := by decide +kernel
  have b : endpoint (upper Cform) 3 = Eform := by decide +kernel
  have c : endpoint (upper Dform) 19 = endpoint (upper Eform) 5 := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · rw [endpoint_value Dform 11 m (by decide +kernel), a]
  · rw [← upper_value Cform m (by decide), endpoint_value (upper Cform) 3 m (by decide +kernel), b]
  · rw [← upper_value Dform m (by decide), ← upper_value Eform m (by decide),
      endpoint_value (upper Dform) 19 m (by decide +kernel), c,
      endpoint_value (upper Eform) 5 m (by decide +kernel)]

theorem safeD (m : ℕ) : Safe (value Dform m) :=
  safe_of (by decide +kernel) (by decide +kernel) m

theorem safeE (m : ℕ) : Safe (value Eform m) :=
  safe_of (by decide +kernel) (by decide +kernel) m

theorem priceD (m : ℕ) : ThreeHeightSixRank.W (value Dform m) = 81*value Dform m := by
  apply price81 _ _ _ _ (safeD m) <;>
    rw [vD]
  · omega
  · rintro ⟨u,hu⟩; omega
  · omega

theorem priceE (m : ℕ) : ThreeHeightSixRank.W (value Eform m) = 81*value Eform m := by
  apply price81 _ _ _ _ (safeE m) <;>
    rw [vE]
  · omega
  · rintro ⟨u,hu⟩; omega
  · omega

/-- The marked lift is paid at the actual successor wallet, with no budget at the marked donor. -/
theorem paid_marked_lift {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B cell (9+27*m))) :
    P (B cell (9+27*m)) ↔ P (9*B cell (9+27*m)-1) := by
  have bot : Bottom (B cell (9+27*m)) := Or.inl (by rw [physical]; omega)
  have wall := floor57 _ bot (by rw [physical]; omega)
  rw [B_eq] at wall below
  have dlt : value Dform m < 57*value Bform m := by rw [vD, vB]; omega
  have elt : value Eform m < value Dform m := by rw [vD, vE]; omega
  have qD : P (value Dform m) ↔ P (9*value Dform m-1) := by
    apply below _ (by rw [vD]; omega) (by rw [vD]; omega)
    rw [priceD]
    calc 81*value Dform m < 81*(57*value Bform m) := Nat.mul_lt_mul_of_pos_left dlt (by decide)
      _ = 81*57*value Bform m := by ring
      _ ≤ _ := wall
  have qE : P (value Eform m) ↔ P (9*value Eform m-1) := by
    apply below _ (by rw [vE]; omega) (by rw [vE]; omega)
    rw [priceE]
    calc 81*value Eform m < 81*(57*value Bform m) :=
          Nat.mul_lt_mul_of_pos_left (elt.trans dlt) (by decide)
      _ = 81*57*value Bform m := by ring
      _ ≤ _ := wall
  obtain ⟨c1,c2,c3⟩ := contacts m
  have donor : P (C cell (9+27*m)) ↔ P (9*C cell (9+27*m)-1) := by
    rw [C_eq]
    exact (meet (j:=0) inv c1).symm.trans (qD.trans ((meet inv c3).trans (qE.symm.trans (meet (j:=0) inv c2).symm)))
  exact transfer cell_good inv (9+27*m) donor

#print axioms floor57
#print axioms price81
#print axioms marked
#print axioms paid_marked_lift
end CollatzConjecture.Zero81MarkedLiftTransfer
