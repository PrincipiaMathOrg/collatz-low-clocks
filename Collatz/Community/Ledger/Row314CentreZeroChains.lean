import Collatz.Community.Ledger.Row314AnchorTwoHelper

/-! Row 314, centre `h* = 0` (caller `B = 82+288h`): helper chains inside the bottom remnant
`h ≡ 0 mod 2^20` of ryanflynn's part "Close one of the three bottom callbacks", as standalone
payments (notes n-87b0e85147, n-9022260453; search `centre0b`). They pay only the deep shells:
every `h` with `2^65 ∣ h`, and on some classes mod 9 down to `2^56`; shells `20..55` stay open.
Each `pay` is conditional on `W cᵢ < W B` for its helpers.

Reuses `Row314AnchorTwoHelper.Chain` and `chain_pay` (imported, not copied).

**Cells.** Each cell is `h % 2^K = 0 ∧ h % 3^R = hc`, i.e. `h = hh z` (`class_iff`). The helpers
are explicit naturals affine in `z` (`helper_formula`: `3^a·c = P + 2^n·3^b·(B-82)`); each link is
a fixed-clock affine join (kernel-checked); `helper_facts` gives `0 < c`, `c ≡ 1 mod 9`,
`c ≡ 2098 mod 2304`, the JointInterior gate congruence and `c < 2^30·B`; also `Live c` and
not `Raised`. `pay`: for any `W` with `W cᵢ < W B`, `Below W P B → Q P B`, exactly as
`Row314AnchorTwoHelper.Ball0.pay`.
* `Single`: one helper, `2^78 ∣ h`.
* `Centre`: two helpers, `2^65 ∣ h`, every `h mod 3`.
* `Sub1`–`Sub13`: two helpers on sub-balls of `h mod 9`; the lowest shell reached per
  `h mod 9 = 0..8` is `59, 65, 59, 65, 62, 65, 65, 56, 56`. -/

namespace CollatzConjecture.Row314CentreZeroChains

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314SmallerTransfers (Meets)
open Row314CommonRank (parent)
open Row314AnchorTwoHelper (Chain chain_pay)
open private iterate_value from Collatz.Ledger.TriplingLowerPositiveAffine

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left,right,head,rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

/-- The row-314 index `82+288k` is live under the three seed conditions (as in
`Row314SmallerTransfers.donorLive`). -/
private theorem live_of (k : ℕ) (hv : ¬2^6∣46+162*k) (cv : ¬2^7∣56+216*k)
    (seed : ¬4^11∣3*(82+288*k)-278) : Live (82+288*k) := by
  refine ⟨Or.inr (Or.inr ⟨k,rfl,?_⟩),Or.inr (by omega)⟩
  rintro (e|e|⟨g,w,eq,_⟩)
  · exact hv e
  · exact cv e
  · apply seed
    obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow 4 (by omega : 11≤g+11))
    exact ⟨v*w,by rw [hv,Nat.mul_assoc] at eq; omega⟩

/-- A class `h ≡ 0 mod a`, `h ≡ r mod b` (`a`, `b` coprime) is one residue class `H mod a·b`. -/
private theorem class_gen {a b M H r : ℕ} (hM : a*b = M) (cop : Nat.Coprime a b)
    (lt : H < M) (hA : H % a = 0) (hB : H % b = r) (h : ℕ) :
    (h % a = 0 ∧ h % b = r) ↔ ∃ z, h = H + M*z := by
  subst hM
  constructor
  · rintro ⟨h1,h2⟩
    have m2 : h ≡ H [MOD a] := h1.trans hA.symm
    have m3 : h ≡ H [MOD b] := h2.trans hB.symm
    have m := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨m2, m3⟩
    unfold Nat.ModEq at m
    rw [Nat.mod_eq_of_lt lt] at m
    refine ⟨h/(a*b), ?_⟩
    have e := (Nat.div_add_mod h (a*b)).symm
    rw [m, add_comm] at e
    exact e
  · rintro ⟨z,rfl⟩
    constructor
    · rw [show H+a*b*z = H + a*(b*z) by ring, Nat.add_mul_mod_self_left]
      exact hA
    · rw [show H+a*b*z = H + b*(a*z) by ring, Nat.add_mul_mod_self_left]
      exact hB


/-! ### Single: `2^78 ∣ h` (all `h mod 3`), a 1-helper chain
The class is `h = 0 + 302231454903657293676544·z` (modulus `2^78·3^0`); `B = 82+288h`.
* `cA`: `cA = 9665136946 + 2^11·3^10·(B-82)`, gate `cA ≡ 152455474 mod 339738624` (JointInterior: list `b41472_18610`, entry ⟨831932722, 339738624⟩).
* Links: `T^64(B) = T^75(cA)`, `T^94(9cA-1) = T^83(9B-1)`. -/
namespace Single

abbrev hh (z : ℕ) : ℕ := 0+302231454903657293676544*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 9665136946+10526273478685788458762647627628544*z

theorem class_iff (h : ℕ) :
    (h % 2^78 = 0 ∧ h % 3^0 = 0) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    cA z = 9665136946 + 2^11*3^10*(BB z-82) := by
  simp only [cA, BB, hh]; first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 339738624 = 152455474 ∧ cA z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, BB, hh]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨82,87042659012253300578844672⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨737,783383931110279705209602048⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨9665136946,10526273478685788458762647627628544⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨86986232513,94736461308172096128863828648656896⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[64] (BB z) = shortcutStep^[75] (cA z) := by
  rw [e_B, e_cA]; exact joinEq (i:=64) (j:=75) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[94] (9*cA z-1) = shortcutStep^[83] (9*BB z-1) := by
  rw [e_cAu, e_Bu]; exact joinEq (i:=94) (j:=83) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA]; omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(33559503+36549560689881209926259193151488*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, false)] := by
  obtain ⟨pcA,rcA,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, ⟨_,_,meet2 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA) below

end Single


/-! ### Centre: `2^65 ∣ h` (all `h mod 3`), a 2-helper chain
The class is `h = 0 + 36893488147419103232·z` (modulus `2^65·3^0`); `B = 82+288h`.
* `cA`: `cA = 36610806322 + 2^24·3^3·(B-82)`, gate `cA ≡ 372019762 mod 1207959552` (JointInterior (`interior_ds`)).
* `cB`: `cB = 9733706290 + 2^22·3^3·(B-82)`, gate `cB ≡ 70029874 mod 1207959552` (JointInterior (`interior_ds`)).
* Links: `T^64(B) = T^88(9cA-1)`, `T^94(cA) = T^92(cB)`, `T^82(9cB-1) = T^60(9B-1)`. -/
namespace Centre

abbrev hh (z : ℕ) : ℕ := 0+36893488147419103232*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 36610806322+4813110872741558508807794982912*z
abbrev cB (z : ℕ) : ℕ := 9733706290+1203277718185389627201948745728*z

theorem class_iff (h : ℕ) :
    (h % 2^65 = 0 ∧ h % 3^0 = 0) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    cA z = 36610806322 + 2^24*3^3*(BB z-82) ∧
      cB z = 9733706290 + 2^22*3^3*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 1207959552 = 372019762 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 1207959552 = 70029874 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨82,10625324586456701730816⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨737,95627921278110315577344⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨36610806322,4813110872741558508807794982912⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨329497256897,43317997854674026579270154846208⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨9733706290,1203277718185389627201948745728⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨87603356609,10829499463668506644817538711552⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[64] (BB z) = shortcutStep^[88] (9*cA z-1) := by
  rw [e_B, e_cAu]; exact joinEq (i:=64) (j:=88) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[94] (cA z) = shortcutStep^[92] (cB z) := by
  rw [e_cA, e_cB]; exact joinEq (i:=94) (j:=92) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[82] (9*cB z-1) = shortcutStep^[60] (9*BB z-1) := by
  rw [e_cBu, e_Bu]; exact joinEq (i:=82) (j:=60) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(127120855+16712190530352633711138177024*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(33797591+4178047632588158427784544256*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, true), (cB z, false)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Centre


/-! ### Sub1: `2^59 ∣ h` and `h ≡ 0 mod 3^3`, a 2-helper chain
The class is `h = 0 + 15564440312192434176·z` (modulus `2^59·3^3`); `B = 82+288h`.
* `cA`: `cA = 65601835570 + 2^12·3^11·(B-82)`, gate `cA ≡ 372019762 mod 1207959552` (JointInterior (`interior_ds`)).
* `cB`: `3^3·cB = 368902205766 + 2^32·(B-82)`, gate `cB ≡ 3999368242 mod 4831838208` (JointInterior (`interior_ds`)).
* Links: `T^61(B) = T^73(cA)`, `T^76(9cA-1) = T^96(cB)`, `T^79(9cB-1) = T^47(9B-1)`. -/
namespace Sub1

abbrev hh (z : ℕ) : ℕ := 0+15564440312192434176*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 65601835570+3252518279165454350127313453056*z
abbrev cB (z : ℕ) : ℕ := 13663044658+713053462628379038341895553024*z

theorem class_iff (h : ℕ) :
    (h % 2^59 = 0 ∧ h % 3^3 = 0) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    cA z = 65601835570 + 2^12*3^11*(BB z-82) ∧
      3^3*cB z = 368902205766 + 2^32*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 1207959552 = 372019762 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 4831838208 = 3999368242 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨82,4482558809911421042688⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨737,40343029289202789384192⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨65601835570,3252518279165454350127313453056⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨590416520129,29272664512489089151145821077504⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨13663044658,713053462628379038341895553024⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨122967401921,6417481163655411345077059977216⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[61] (BB z) = shortcutStep^[73] (cA z) := by
  rw [e_B, e_cA]; exact joinEq (i:=61) (j:=73) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[76] (9*cA z-1) = shortcutStep^[96] (cB z) := by
  rw [e_cAu, e_cB]; exact joinEq (i:=76) (j:=96) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[79] (9*cB z-1) = shortcutStep^[47] (9*BB z-1) := by
  rw [e_cBu, e_Bu]; exact joinEq (i:=79) (j:=47) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(227784151+11293466247102272049053171712*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(47441127+2475880078570760549798248448*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, false), (cB z, false)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub1


/-! ### Sub2: `2^59 ∣ h` and `h ≡ 9 mod 3^3`, a 2-helper chain
The class is `h = 10376293541461622784 + 15564440312192434176·z` (modulus `2^59·3^3`); `B = 82+288h`.
* `cA`: `3^3·cA = 43525978182 + 2^29·(B-82)`, gate `cA ≡ 1460530 mod 603979776` (JointInterior (`interior_ds`)).
* `cB`: `3^3·cB = 1398388806 + 2^24·(B-82)`, gate `cB ≡ 454445362 mod 603979776` (JointInterior (`interior_ds`)).
* Links: `T^64(B) = T^93(9cA-1)`, `T^93(cA) = T^88(9cB-1)`, `T^49(cB) = T^25(9B-1)`. -/
namespace Sub2

abbrev hh (z : ℕ) : ℕ := 10376293541461622784+15564440312192434176*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 59421121885698253196770036018+89131682828547379792736944128*z
abbrev cB (z : ℕ) : ℕ := 1856910058928070412400478514+2785365088392105618523029504*z

theorem class_iff (h : ℕ) :
    (h % 2^59 = 0 ∧ h % 3^3 = 9) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    3^3*cA z = 43525978182 + 2^29*(BB z-82) ∧
      3^3*cB z = 1398388806 + 2^24*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 603979776 = 1460530 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 603979776 = 454445362 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨2988372539940947361874,4482558809911421042688⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨26895352859468526256865,40343029289202789384192⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨59421121885698253196770036018,89131682828547379792736944128⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨534790096971284278770930324161,802185145456926418134632497152⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨1856910058928070412400478514,2785365088392105618523029504⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨16712190530352633711604306625,25068285795528950566707265536⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[64] (BB z) = shortcutStep^[93] (9*cA z-1) := by
  rw [e_B, e_cAu]; exact joinEq (i:=64) (j:=93) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[93] (cA z) = shortcutStep^[88] (9*cB z-1) := by
  rw [e_cA, e_cBu]; exact joinEq (i:=93) (j:=88) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[49] (cB z) = shortcutStep^[25] (9*BB z-1) := by
  rw [e_cB, e_Bu]; exact joinEq (i:=49) (j:=25) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(206323339880896712488784847+309485009821345068724781056*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(6447604371278022265279439+9671406556917033397649408*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, true), (cB z, true)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub2


/-! ### Sub3: `2^59 ∣ h` and `h ≡ 18 mod 3^4`, a 2-helper chain
The class is `h = 20752587082923245568 + 46693320936577302528·z` (modulus `2^59·3^4`); `B = 82+288h`.
* `cA`: `3^2·cA = 724418316738 + 2^33·(B-82)`, gate `cA ≡ 161613874 mod 301989888` (JointInterior (`interior_ds`)).
* `cB`: `3^4·cB = 2953868253138 + 2^35·(B-82)`, gate `cB ≡ 161613874 mod 301989888` (JointInterior (`interior_ds`)).
* Links: `T^64(B) = T^97(9cA-1)`, `T^92(cA) = T^94(cB)`, `T^83(9cB-1) = T^48(9B-1)`. -/
namespace Sub3

abbrev hh (z : ℕ) : ℕ := 20752587082923245568+46693320936577302528*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 5704427701027032306815655348274+12834962327310822690154119954432*z
abbrev cB (z : ℕ) : ℕ := 2535301200456458803029873920050+5704427701027032306735164424192*z

theorem class_iff (h : ℕ) :
    (h % 2^59 = 0 ∧ h % 3^4 = 18) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    3^2*cA z = 724418316738 + 2^33*(BB z-82) ∧
      3^4*cB z = 2953868253138 + 2^35*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 301989888 = 161613874 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 301989888 = 161613874 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨5976745079881894723666,13447676429734263128064⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨53790705718937052512993,121029087867608368152576⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨5704427701027032306815655348274,12834962327310822690154119954432⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨51339849309243290761340898134465,115514660945797404211387079589888⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨2535301200456458803029873920050,5704427701027032306735164424192⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨22817710804108129227268865280449,51339849309243290760616479817728⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[64] (BB z) = shortcutStep^[97] (9*cA z-1) := by
  rw [e_B, e_cAu]; exact joinEq (i:=64) (j:=97) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[92] (cA z) = shortcutStep^[94] (cB z) := by
  rw [e_cA, e_cB]; exact joinEq (i:=92) (j:=94) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[83] (9*cB z-1) = shortcutStep^[48] (9*BB z-1) := by
  rw [e_cBu, e_Bu]; exact joinEq (i:=83) (j:=48) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(19807040628566084398665469959+44565841414273689896368472064*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(8803129168251593066075951111+19807040628566084398385987584*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, true), (cB z, false)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub3


/-! ### Sub4: `2^59 ∣ h` and `h ≡ 45 mod 3^4`, a 2-helper chain
The class is `h = 5188146770730811392 + 46693320936577302528·z` (modulus `2^59·3^4`); `B = 82+288h`.
* `cA`: `cA = 65601835570 + 2^12·3^11·(B-82)`, gate `cA ≡ 372019762 mod 1207959552` (JointInterior (`interior_ds`)).
* `cB`: `3^4·cB = 2944659043026 + 2^35·(B-82)`, gate `cB ≡ 122253161266 mod 154618822656` (JointInterior (`interior_ds`)).
* Links: `T^61(B) = T^73(cA)`, `T^76(9cA-1) = T^99(cB)`, `T^85(9cB-1) = T^50(9B-1)`. -/
namespace Sub4

abbrev hh (z : ℕ) : ℕ := 5188146770730811392+46693320936577302528*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 1084172759721818116774706319922+9757554837496363050381940359168*z
abbrev cB (z : ℕ) : ℕ := 633825300114114700784705418034+5704427701027032306735164424192*z

theorem class_iff (h : ℕ) :
    (h % 2^59 = 0 ∧ h % 3^4 = 45) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    cA z = 65601835570 + 2^12*3^11*(BB z-82) ∧
      3^4*cB z = 2944659043026 + 2^35*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 1207959552 = 372019762 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 154618822656 = 122253161266 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨1494186269970473680978,13447676429734263128064⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨13447676429734263128801,121029087867608368152576⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨1084172759721818116774706319922,9757554837496363050381940359168⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨9757554837496363050972356879297,87817993537467267453437463232512⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨633825300114114700784705418034,5704427701027032306735164424192⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨5704427701027032307062348762305,51339849309243290760616479817728⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[61] (BB z) = shortcutStep^[73] (cA z) := by
  rw [e_B, e_cA]; exact joinEq (i:=61) (j:=73) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[76] (9*cA z-1) = shortcutStep^[99] (cB z) := by
  rw [e_cAu, e_cB]; exact joinEq (i:=76) (j:=99) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[85] (9*cB z-1) = shortcutStep^[50] (9*BB z-1) := by
  rw [e_cBu, e_Bu]; exact joinEq (i:=85) (j:=50) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(3764488749034090683245508055+33880398741306816147159515136*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(2200782292062898266613560479+19807040628566084398385987584*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, false), (cB z, false)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub4


/-! ### Sub5: `2^59 ∣ h` and `h ≡ 72 mod 3^4`, a 2-helper chain
The class is `h = 36317027395115679744 + 46693320936577302528·z` (modulus `2^59·3^4`); `B = 82+288h`.
* `cA`: `3^4·cA = 2980911625938 + 2^35·(B-82)`, gate `cA ≡ 294156082 mod 603979776` (JointInterior (`interior_ds`)).
* `cB`: `cB = 69459134770 + 2^28·3^1·(B-82)`, gate `cB ≡ 152455474 mod 339738624` (JointInterior (`interior_ds`)).
* Links: `T^64(B) = T^99(cA)`, `T^99(9cA-1) = T^92(cB)`, `T^88(9cB-1) = T^60(9B-1)`. -/
namespace Sub5

abbrev hh (z : ℕ) : ℕ := 36317027395115679744+46693320936577302528*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 4436777100798802905275262596914+5704427701027032306735164424192*z
abbrev cB (z : ℕ) : ℕ := 8422944027297727390483100354866+10829499463668506644817538711552*z

theorem class_iff (h : ℕ) :
    (h % 2^59 = 0 ∧ h % 3^4 = 72) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    3^4*cA z = 2980911625938 + 2^35*(BB z-82) ∧
      cB z = 69459134770 + 2^28*3^1*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 603979776 = 294156082 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 339738624 = 152455474 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨10459303889793315766354,13447676429734263128064⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨94133735008139841897185,121029087867608368152576⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨4436777100798802905275262596914,5704427701027032306735164424192⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨39930993907189226147477363372225,51339849309243290760616479817728⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨8422944027297727390483100354866,10829499463668506644817538711552⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨75806496245679546514347903193793,97465495173016559803357848403968⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[64] (BB z) = shortcutStep^[99] (cA z) := by
  rw [e_B, e_cA]; exact joinEq (i:=64) (j:=99) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[99] (9*cA z-1) = shortcutStep^[92] (cB z) := by
  rw [e_cAu, e_cB]; exact joinEq (i:=99) (j:=92) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[88] (9*cB z-1) = shortcutStep^[60] (9*BB z-1) := by
  rw [e_cBu, e_Bu]; exact joinEq (i:=88) (j:=60) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(15405476044440287865539106239+19807040628566084398385987584*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(29246333428117108994732987343+37602428693293425850060898304*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, false), (cB z, false)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub5


/-! ### Sub6: `2^59 ∣ h` and `h ≡ 2 mod 3^2`, a 2-helper chain
The class is `h = 2305843009213693952 + 5188146770730811392·z` (modulus `2^59·3^2`); `B = 82+288h`.
* `cA`: `3^2·cA = 181166769090 + 2^31·(B-82)`, gate `cA ≡ 2949771826 mod 4831838208` (JointInterior (`interior_ds`)).
* `cB`: `cB = 25480062514 + 2^25·3^2·(B-82)`, gate `cB ≡ 25480062514 mod 154618822656` (JointInterior (`interior_ds`)).
* Links: `T^64(B) = T^95(cA)`, `T^95(9cA-1) = T^89(9cB-1)`, `T^56(cB) = T^31(9B-1)`. -/
namespace Sub6

abbrev hh (z : ℕ) : ℕ := 2305843009213693952+5188146770730811392*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 158456325028528675207217541682+356526731314189519170947776512*z
abbrev cB (z : ℕ) : ℕ := 200546286364231604559138186802+451229144319521110200730779648*z

theorem class_iff (h : ℕ) :
    (h % 2^59 = 0 ∧ h % 3^2 = 2) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    3^2*cA z = 181166769090 + 2^31*(BB z-82) ∧
      cB z = 25480062514 + 2^25*3^2*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 4831838208 = 2949771826 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 154618822656 = 25480062514 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨664082786653543858258,1494186269970473680896⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨5976745079881894724321,13447676429734263128064⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨158456325028528675207217541682,356526731314189519170947776512⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨1426106925256758076864957875137,3208740581827705672538529988608⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨200546286364231604559138186802,451229144319521110200730779648⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨1804916577278084441032243681217,4061062298875689991806577016832⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[64] (BB z) = shortcutStep^[95] (cA z) := by
  rw [e_B, e_cA]; exact joinEq (i:=64) (j:=95) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[95] (9*cA z-1) = shortcutStep^[89] (9*cB z-1) := by
  rw [e_cAu, e_cBu]; exact joinEq (i:=95) (j:=89) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[56] (cB z) = shortcutStep^[31] (9*BB z-1) := by
  rw [e_cB, e_Bu]; exact joinEq (i:=56) (j:=31) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(550195573015724566691727575+1237940039285380274899124224*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(696341272098026404719229815+1566767862220559410419204096*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, false), (cB z, true)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub6


/-! ### Sub7: `2^62 ∣ h` and `h ≡ 4 mod 3^3`, a 2-helper chain
The class is `h = 87622034350120370176 + 124515522497539473408·z` (modulus `2^62·3^3`); `B = 82+288h`.
* `cA`: `3^3·cA = 1501161172038 + 2^34·(B-82)`, gate `cA ≡ 412706098 mod 603979776` (JointInterior (`interior_ds`)).
* `cB`: `cB = 69459134770 + 2^28·3^1·(B-82)`, gate `cB ≡ 1460530 mod 603979776` (JointInterior (`interior_ds`)).
* Links: `T^47(B) = T^81(9cA-1)`, `T^101(cA) = T^95(cB)`, `T^88(9cB-1) = T^60(9B-1)`. -/
namespace Sub7

abbrev hh (z : ℕ) : ℕ := 87622034350120370176+124515522497539473408*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 16056907602890905752347172496690+22817710804108129226940657696768*z
abbrev cB (z : ℕ) : ℕ := 20322023684908802592813482395954+28878665236449351052846769897472*z

theorem class_iff (h : ℕ) :
    (h % 2^62 = 0 ∧ h % 3^3 = 4) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    3^3*cA z = 1501161172038 + 2^34*(BB z-82) ∧
      cB z = 69459134770 + 2^28*3^1*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 603979776 = 412706098 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 603979776 = 1460530 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨25235145892834666610770,35860470479291368341504⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨227116313035511999496929,322744234313622315073536⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨16056907602890905752347172496690,22817710804108129226940657696768⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨144512168426018151771124552470209,205359397236973163042465919270912⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨20322023684908802592813482395954,28878665236449351052846769897472⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨182898213164179223335321341563585,259907987128044159475620929077248⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[47] (BB z) = shortcutStep^[81] (9*cA z-1) := by
  rw [e_B, e_cAu]; exact joinEq (i:=47) (j:=81) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[101] (cA z) = shortcutStep^[95] (cB z) := by
  rw [e_cA, e_cB]; exact joinEq (i:=101) (j:=95) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[88] (9*cB z-1) = shortcutStep^[60] (9*BB z-1) := by
  rw [e_cBu, e_Bu]; exact joinEq (i:=88) (j:=60) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(55753151398926756084538793391+79228162514264337593543950336*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(70562582239266675669491258319+100273143182115802266829062144*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, true), (cB z, false)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub7


/-! ### Sub8: `2^62 ∣ h` and `h ≡ 13 mod 3^3`, a 2-helper chain
The class is `h = 4611686018427387904 + 124515522497539473408·z` (modulus `2^62·3^3`); `B = 82+288h`.
* `cA`: `3^3·cA = 1500439144518 + 2^34·(B-82)`, gate `cA ≡ 2600556850 mod 38654705664` (JointInterior (`interior_ds`)).
* `cB`: `cB = 6913073458 + 2^12·3^9·(B-82)`, gate `cB ≡ 797778226 mod 3057647616` (JointInterior (`interior_ds`)).
* Links: `T^47(B) = T^81(9cA-1)`, `T^101(cA) = T^79(cB)`, `T^62(9cB-1) = T^50(9B-1)`. -/
namespace Sub8

abbrev hh (z : ℕ) : ℕ := 4611686018427387904+124515522497539473408*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 845100400152152934386707290418+22817710804108129226940657696768*z
abbrev cB (z : ℕ) : ℕ := 107078791083636357212750553394+2891127359258181644557611958272*z

theorem class_iff (h : ℕ) :
    (h % 2^62 = 0 ∧ h % 3^3 = 13) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    3^3*cA z = 1500439144518 + 2^34*(BB z-82) ∧
      cB z = 6913073458 + 2^12*3^9*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 38654705664 = 2600556850 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 3057647616 = 797778226 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨1328165573307087716434,35860470479291368341504⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨11953490159763789447905,322744234313622315073536⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨845100400152152934386707290418,22817710804108129226940657696768⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨7605903601369376409480365613761,205359397236973163042465919270912⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨107078791083636357212750553394,2891127359258181644557611958272⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨963709119752727214914754980545,26020146233323634801018507624448⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[47] (BB z) = shortcutStep^[81] (9*cA z-1) := by
  rw [e_B, e_cAu]; exact joinEq (i:=47) (j:=81) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[101] (cA z) = shortcutStep^[79] (cB z) := by
  rw [e_cA, e_cB]; exact joinEq (i:=101) (j:=79) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[62] (9*cB z-1) = shortcutStep^[50] (9*BB z-1) := by
  rw [e_cBu, e_Bu]; exact joinEq (i:=62) (j:=50) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(2934376389417197688842733647+79228162514264337593543950336*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(371801357929292906988717199+10038636664090908488047263744*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, true), (cB z, false)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub8


/-! ### Sub9: `2^62 ∣ h` and `h ≡ 22 mod 3^4`, a 2-helper chain
The class is `h = 295147905179352825856 + 373546567492618420224·z` (modulus `2^62·3^4`); `B = 82+288h`.
* `cA`: `3^4·cA = 6001077666258 + 2^36·(B-82)`, gate `cA ≡ 372019762 mod 1207959552` (JointInterior (`interior_ds`)).
* `cB`: `cB = 69459134770 + 2^28·3^1·(B-82)`, gate `cB ≡ 1460530 mod 603979776` (JointInterior (`interior_ds`)).
* Links: `T^34(B) = T^70(cA)`, `T^103(9cA-1) = T^95(cB)`, `T^88(9cB-1) = T^60(9B-1)`. -/
namespace Sub9

abbrev hh (z : ℕ) : ℕ := 295147905179352825856+373546567492618420224*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 72115234146317050396330980839986+91270843216432516907762630787072*z
abbrev cB (z : ℕ) : ℕ := 68453132412324387680891432225074+86635995709348053158540309692416*z

theorem class_iff (h : ℕ) :
    (h % 2^62 = 0 ∧ h % 3^4 = 22) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    3^4*cA z = 6001077666258 + 2^36*(BB z-82) ∧
      cB z = 69459134770 + 2^28*3^1*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 1207959552 = 372019762 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 603979776 = 1460530 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨85002596691653613846610,107581411437874105024512⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨765023370224882524619489,968232702940866945220608⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨72115234146317050396330980839986,91270843216432516907762630787072⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨649037107316853453566978827559873,821437588947892652169863677083648⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨68453132412324387680891432225074,86635995709348053158540309692416⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨616078191710919489128022890025665,779723961384132478426862787231744⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[34] (BB z) = shortcutStep^[70] (cA z) := by
  rw [e_B, e_cA]; exact joinEq (i:=34) (j:=70) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[103] (9*cA z-1) = shortcutStep^[95] (cB z) := by
  rw [e_cAu, e_cB]; exact joinEq (i:=103) (j:=95) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[88] (9*cB z-1) = shortcutStep^[60] (9*BB z-1) := by
  rw [e_cBu, e_Bu]; exact joinEq (i:=88) (j:=60) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(250400118563600869431704794583+316912650057057350374175801344*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(237684487542793012780873028559+300819429546347406800487186432*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, false), (cB z, false)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub9


/-! ### Sub10: `2^62 ∣ h` and `h ≡ 49 mod 3^4`, a 2-helper chain
The class is `h = 46116860184273879040 + 373546567492618420224·z` (modulus `2^62·3^4`); `B = 82+288h`.
* `cA`: `3^4·cA = 2999298179538 + 2^35·(B-82)`, gate `cA ≡ 372019762 mod 1207959552` (JointInterior (`interior_ds`)).
* `cB`: `cB = 69459134770 + 2^28·3^1·(B-82)`, gate `cB ≡ 1460530 mod 603979776` (JointInterior (`interior_ds`)).
* Links: `T^32(B) = T^67(cA)`, `T^102(9cA-1) = T^95(cB)`, `T^88(9cB-1) = T^60(9B-1)`. -/
namespace Sub10

abbrev hh (z : ℕ) : ℕ := 46116860184273879040+373546567492618420224*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 5634002667681019562244598174258+45635421608216258453881315393536*z
abbrev cB (z : ℕ) : ℕ := 10695801939425685575197892430130+86635995709348053158540309692416*z

theorem class_iff (h : ℕ) :
    (h % 2^62 = 0 ∧ h % 3^4 = 49) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    3^4*cA z = 2999298179538 + 2^35*(BB z-82) ∧
      cB z = 69459134770 + 2^28*3^1*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 1207959552 = 372019762 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 603979776 = 1460530 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨13281655733070877163602,107581411437874105024512⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨119534901597637894472417,968232702940866945220608⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨5634002667681019562244598174258,45635421608216258453881315393536⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨50706024009129176060201383568321,410718794473946326084931838541824⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨10695801939425685575197892430130,86635995709348053158540309692416⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨96262217454831170176781031871169,779723961384132478426862787231744⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[32] (BB z) = shortcutStep^[67] (cA z) := by
  rw [e_B, e_cA]; exact joinEq (i:=32) (j:=67) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[102] (9*cA z-1) = shortcutStep^[95] (cB z) := by
  rw [e_cAu, e_cB]; exact joinEq (i:=102) (j:=95) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[88] (9*cB z-1) = shortcutStep^[60] (9*BB z-1) := by
  rw [e_cBu, e_Bu]; exact joinEq (i:=88) (j:=60) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(19562509262781317924460410327+158456325028528675187087900672*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(37138201178561408247214904271+300819429546347406800487186432*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, false), (cB z, false)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub10


/-! ### Sub11: `2^62 ∣ h` and `h ≡ 76 mod 3^4`, a 2-helper chain
The class is `h = 170632382681813352448 + 373546567492618420224·z` (modulus `2^62·3^4`); `B = 82+288h`.
* `cA`: `3^4·cA = 5796499068882 + 2^36·(B-82)`, gate `cA ≡ 161613874 mod 301989888` (JointInterior (`interior_ds`)).
* `cB`: `cB = 25480062514 + 2^25·3^2·(B-82)`, gate `cB ≡ 25480062514 mod 154618822656` (JointInterior (`interior_ds`)).
* Links: `T^64(B) = T^100(9cA-1)`, `T^103(cA) = T^92(9cB-1)`, `T^56(cB) = T^31(9B-1)`. -/
namespace Sub11

abbrev hh (z : ℕ) : ℕ := 170632382681813352448+373546567492618420224*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 41691619740839544760407578249266+91270843216432516907762630787072*z
abbrev cB (z : ℕ) : ℕ := 14840425190953138735516181259826+32488498391005519934452616134656*z

theorem class_iff (h : ℕ) :
    (h % 2^62 = 0 ∧ h % 3^4 = 76) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    3^4*cA z = 5796499068882 + 2^36*(BB z-82) ∧
      cB z = 25480062514 + 2^25*3^2*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 301989888 = 161613874 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 154618822656 = 25480062514 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨49142126212362245505106,107581411437874105024512⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨442279135911260209545953,968232702940866945220608⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨41691619740839544760407578249266,91270843216432516907762630787072⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨375224577667555902843668204243393,821437588947892652169863677083648⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨14840425190953138735516181259826,32488498391005519934452616134656⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨133563826718578248619645631338433,292396485519049679410073545211904⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[64] (BB z) = shortcutStep^[100] (9*cA z-1) := by
  rw [e_B, e_cAu]; exact joinEq (i:=64) (j:=100) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[103] (cA z) = shortcutStep^[92] (9*cB z-1) := by
  rw [e_cA, e_cBu]; exact joinEq (i:=103) (j:=92) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[56] (cB z) = shortcutStep^[31] (9*BB z-1) := by
  rw [e_cB, e_Bu]; exact joinEq (i:=56) (j:=31) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(144762568544581752640304091143+316912650057057350374175801344*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(51529254135253953942764518263+112807286079880277550182694912*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, true), (cB z, true)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub11


/-! ### Sub12: `2^56 ∣ h` and `h ≡ 7 mod 3^2`, a 2-helper chain
The class is `h = 288230376151711744 + 648518346341351424·z` (modulus `2^56·3^2`); `B = 82+288h`.
* `cA`: `cA = 65601835570 + 2^12·3^11·(B-82)`, gate `cA ≡ 372019762 mod 1207959552` (JointInterior (`interior_ds`)).
* `cB`: `3^2·cB = 184451104962 + 2^31·(B-82)`, gate `cB ≡ 37674436402 mod 38654705664` (JointInterior (`interior_ds`)).
* Links: `T^61(B) = T^73(cA)`, `T^73(9cA-1) = T^92(cB)`, `T^78(9cB-1) = T^47(9B-1)`. -/
namespace Sub12

abbrev hh (z : ℕ) : ℕ := 288230376151711744+648518346341351424*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 60231819984545450993885418034+135521594965227264588638060544*z
abbrev cB (z : ℕ) : ℕ := 19807040628566084418880554802+44565841414273689896368472064*z

theorem class_iff (h : ℕ) :
    (h % 2^56 = 0 ∧ h % 3^2 = 7) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    cA z = 65601835570 + 2^12*3^11*(BB z-82) ∧
      3^2*cB z = 184451104962 + 2^31*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 1207959552 = 372019762 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 38654705664 = 37674436402 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨83010348331692982354,186773283746309210112⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨747093134985236841185,1680959553716782891008⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨60231819984545450993885418034,135521594965227264588638060544⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨542086379860909058944968762305,1219694354687045381297742544896⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨19807040628566084418880554802,44565841414273689896368472064⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨178263365657094759769924993217,401092572728463209067316248576⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[61] (BB z) = shortcutStep^[73] (cA z) := by
  rw [e_B, e_cA]; exact joinEq (i:=61) (j:=73) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[73] (9*cA z-1) = shortcutStep^[92] (cB z) := by
  rw [e_cAu, e_cB]; exact joinEq (i:=73) (j:=92) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[78] (9*cB z-1) = shortcutStep^[47] (9*BB z-1) := by
  rw [e_cBu, e_Bu]; exact joinEq (i:=78) (j:=47) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(209138263835227260395435479+470561093629261335377215488*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(68774446626965570898890815+154742504910672534362390528*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, false), (cB z, false)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub12


/-! ### Sub13: `2^56 ∣ h` and `h ≡ 8 mod 3^2`, a 2-helper chain
The class is `h = 144115188075855872 + 648518346341351424·z` (modulus `2^56·3^2`); `B = 82+288h`.
* `cA`: `cA = 65601835570 + 2^12·3^11·(B-82)`, gate `cA ≡ 372019762 mod 1207959552` (JointInterior (`interior_ds`)).
* `cB`: `3^2·cB = 2882048706 + 2^25·(B-82)`, gate `cB ≡ 454445362 mod 603979776` (JointInterior (`interior_ds`)).
* Links: `T^61(B) = T^73(cA)`, `T^73(9cA-1) = T^86(cB)`, `T^72(9cB-1) = T^47(9B-1)`. -/
namespace Sub13

abbrev hh (z : ℕ) : ℕ := 144115188075855872+648518346341351424*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z

abbrev cA (z : ℕ) : ℕ := 30115909992272725529743626802+135521594965227264588638060544*z
abbrev cB (z : ℕ) : ℕ := 154742504910672534682618162+696341272098026404630757376*z

theorem class_iff (h : ℕ) :
    (h % 2^56 = 0 ∧ h % 3^2 = 8) ↔ ∃ z, h = hh z :=
  class_gen (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

/-- The helpers as affine functions of the caller `B`. -/
theorem helper_formula (z : ℕ) :
    cA z = 65601835570 + 2^12*3^11*(BB z-82) ∧
      3^2*cB z = 2882048706 + 2^25*(BB z-82) := by
  simp only [cA, cB, BB, hh]; refine ⟨?_,?_⟩ <;> first | (norm_num <;> omega) | omega

/-- Positivity, the row/unit residues, the gate congruences and the price bound `c < 2^30 B`. -/
theorem helper_facts (z : ℕ) :
    0 < cA z ∧ cA z % 9 = 1 ∧ cA z % 2304 = 2098 ∧ cA z % 1207959552 = 372019762 ∧ cA z < 2^30 * BB z ∧
    0 < cB z ∧ cB z % 9 = 1 ∧ cB z % 2304 = 2098 ∧ cB z % 603979776 = 454445362 ∧ cB z < 2^30 * BB z := by
  rw [show (2:ℕ)^30 = 1073741824 by norm_num]
  simp only [cA, cB, BB, hh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private abbrev fB : TriplingLowerAffineForm := ⟨41505174165846491218,186773283746309210112⟩
private abbrev fBu : TriplingLowerAffineForm := ⟨373546567492618420961,1680959553716782891008⟩
private abbrev fcA : TriplingLowerAffineForm := ⟨30115909992272725529743626802,135521594965227264588638060544⟩
private abbrev fcAu : TriplingLowerAffineForm := ⟨271043189930454529767692641217,1219694354687045381297742544896⟩
private abbrev fcB : TriplingLowerAffineForm := ⟨154742504910672534682618162,696341272098026404630757376⟩
private abbrev fcBu : TriplingLowerAffineForm := ⟨1392682544196052812143563457,6267071448882237641676816384⟩

private theorem e_B (z : ℕ) : BB z = fB.value z := by
  dsimp [BB, hh, fB, TriplingLowerAffineForm.value]; omega
private theorem e_Bu (z : ℕ) : 9*BB z-1 = fBu.value z := by
  dsimp [BB, hh, fBu, TriplingLowerAffineForm.value]; omega
private theorem e_cA (z : ℕ) : cA z = fcA.value z := by
  rfl
private theorem e_cAu (z : ℕ) : 9*cA z-1 = fcAu.value z := by
  dsimp [cA, fcAu, TriplingLowerAffineForm.value]; omega
private theorem e_cB (z : ℕ) : cB z = fcB.value z := by
  rfl
private theorem e_cBu (z : ℕ) : 9*cB z-1 = fcBu.value z := by
  dsimp [cB, fcBu, TriplingLowerAffineForm.value]; omega

theorem meet1 (z : ℕ) : shortcutStep^[61] (BB z) = shortcutStep^[73] (cA z) := by
  rw [e_B, e_cA]; exact joinEq (i:=61) (j:=73) (by decide +kernel) z

theorem meet2 (z : ℕ) : shortcutStep^[73] (9*cA z-1) = shortcutStep^[86] (cB z) := by
  rw [e_cAu, e_cB]; exact joinEq (i:=73) (j:=86) (by decide +kernel) z

theorem meet3 (z : ℕ) : shortcutStep^[72] (9*cB z-1) = shortcutStep^[47] (9*BB z-1) := by
  rw [e_cBu, e_Bu]; exact joinEq (i:=72) (j:=47) (by decide +kernel) z

theorem not_raised (z : ℕ) :
    ¬Row314OwnThreeFourFive.Raised (cA z) ∧ ¬Row314OwnThreeFourFive.Raised (cB z) := by
  unfold Row314OwnThreeFourFive.Raised; simp only [cA, cB]; refine ⟨?_,?_⟩ <;> omega

theorem live_cA (z : ℕ) : Live (cA z) := by
  rw [show cA z = 82+288*(104569131917613630311609815+470561093629261335377215488*z) by simp only [cA]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live_cB (z : ℕ) : Live (cB z) := by
  rw [show cB z = 82+288*(537300364273168523203535+2417851639229258349412352*z) by simp only [cB]; omega]
  exact live_of _ (by omega) (by omega) (by omega)

/-- The cell's chain, at every weight ordering each helper below the caller. -/
theorem chained {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z)) :
    Chain W (parent (hh z)) (parent (hh z)) [(cA z, false), (cB z, false)] := by
  obtain ⟨pcA,rcA,_,_,_,pcB,rcB,_,_,_⟩ := helper_facts z
  exact ⟨pcA, rcA, ocA, ⟨_,_,meet1 z⟩, pcB, rcB, ocB, ⟨_,_,meet2 z⟩, ⟨_,_,meet3 z⟩⟩

/-- Hence agreement below the caller gives `Q` at the caller (as `Row314CommonRank.pay`). -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (z : ℕ)
    (ocA : W (cA z) < W (BB z)) (ocB : W (cB z) < W (BB z))
    (below : Row314CommonRank.Below W P (parent (hh z))) : Q P (parent (hh z)) :=
  chain_pay inv (chained z ocA ocB) below

end Sub13

#print axioms Single.pay
#print axioms Centre.pay
#print axioms Sub1.pay
#print axioms Sub2.pay
#print axioms Sub3.pay
#print axioms Sub4.pay
#print axioms Sub5.pay
#print axioms Sub6.pay
#print axioms Sub7.pay
#print axioms Sub8.pay
#print axioms Sub9.pay
#print axioms Sub10.pay
#print axioms Sub11.pay
#print axioms Sub12.pay
#print axioms Sub13.pay
end CollatzConjecture.Row314CentreZeroChains
