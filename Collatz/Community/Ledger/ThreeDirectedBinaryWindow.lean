import Collatz.Community.Ledger.DeepTowerBinaryBudget
import Collatz.Community.Ledger.ThreeRow303EvenShellForm
import Collatz.Community.Ledger.NativeBottom1024
import Collatz.Community.Ledger.ThreeOriginalPrices
import Collatz.Ledger.MixedResiduesMore

/-!
# Directed binary comparisons on the three original physical rows

The finite directed descent in `DeepTowerBinaryBudget` supplies all positive
labels through a physical representative bound. On all three rows, a failed
callback under the original Three rank therefore supplies an actual directed
failure for the normalized label `P n ↔ P 1`. Its upper endpoint lies outside
the interval from `NativeBottom1024.native_interval`.

Ordinary orbit identities give a parameter below half the parent on every
secondary shell in the following own-height ranges: row 224 at heights at least
16, row 303 at odd heights at least 17 or even heights at least 26, and row 314
at even heights at least 16 or odd heights at least 25. The odd row-303
factor-three form also appears as `ThreeRowsUnfundedIsCollatz.q303_odd_times_three`.
The half-parent comparison on the deep secondary shells of even row 314 appears
in `ThreeRow314EvenBinaryPrice.row_of_smaller_binary`.
-/

namespace CollatzConjecture.ThreeDirectedBinaryWindow

open Function
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))

set_option maxRecDepth 8000

include hp

private theorem orbitLabel (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) :=
  ThreeRow303EvenShellForm.iter_label hp j n

private theorem fixedJoin (i j a b p q k : ℕ)
    (point : shortcutStep^[i] a = shortcutStep^[j] b)
    (slope : shortcutSlope i a * p = shortcutSlope j b * q) :
    P (a + (2^i*p)*k) ↔ P (b + (2^j*q)*k) := by
  apply (orbitLabel hp i _).trans
  apply Iff.trans _ (orbitLabel hp j _).symm
  rw [Nat.mul_assoc, Nat.mul_assoc, shortcutIterate_add_pow, shortcutIterate_add_pow,
    point, ← Nat.mul_assoc, ← Nat.mul_assoc, slope]

/-- Ordinary representatives on the entire physical row, independent of both heights. -/
theorem row224_representatives (k : ℕ) :
    (P (244+288*k) ↔ P (9*(244+288*k)-1)) ↔
      (P (15+18*k) ↔ P (487+576*k)) := by
  rw [show 9*(244+288*k)-1 = 2195+2592*k by omega]
  exact iff_congr (fixedJoin hp 5 1 244 15 9 9 k (by decide) (by decide))
    (fixedJoin hp 4 5 2195 487 162 18 k (by decide) (by decide))

theorem row303_representatives (k : ℕ) :
    (P (91+144*k) ↔ P (9*(91+144*k)-1)) ↔
      (P (91+144*k) ↔ P (307+486*k)) := by
  rw [show 9*(91+144*k)-1 = 818+1296*k by omega]
  exact iff_congr Iff.rfl (fixedJoin hp 3 0 818 307 162 486 k (by decide) (by decide))

theorem row314_representatives (k : ℕ) :
    (P (82+288*k) ↔ P (9*(82+288*k)-1)) ↔
      (P (27+96*k) ↔ P (327+1152*k)) := by
  rw [show 9*(82+288*k)-1 = 737+2592*k by omega]
  exact iff_congr (fixedJoin hp 1 1 82 27 144 48 k (by decide) (by decide))
    (fixedJoin hp 0 2 737 327 2592 288 k (by decide) (by decide))

/-- A failed label comparison yields one directed binary failure simultaneously at
the raw and rounded prices, outside the lower paid interval. -/
theorem localize {B x y M N : ℕ} (hx : 0<x) (hy : 0<y) (hxM : x≤M) (hyM : y≤M)
    (hMN : M≤N) (hN : N%9=0) (fail : ¬(P x ↔ P y))
    (paid : ∀ n : ℕ, 0<n → 1024*n<B → (P n ↔ P 1)) :
    ∃ u : ℕ, 0<u ∧ u≤3*M ∧ 177147*u≤524288*N ∧ B≤1024*(8*u-1) ∧
      (P (4*u-1) ↔ P 1) ∧ ¬(P (8*u-1) ↔ P 1) := by
  classical
  let L (n : ℕ) := (P n ↔ P 1)
  have step (n : ℕ) : L n ↔ L (shortcutStep n) := iff_congr (hp n) Iff.rfl
  by_contra no
  have edge (u : ℕ) (hu : 0<u) (lo : u≤3*M) (hi : 177147*u≤524288*N) :
      L (4*u-1) → L (8*u-1) := by
    intro hlow
    by_contra hup
    apply no
    refine ⟨u,hu,lo,hi,?_,hlow,hup⟩
    by_contra! cash
    exact hup (paid _ (by omega) cash)
  have allPaid (n : ℕ) (npos : 0<n) (nbound : n≤M) : L n := by
    by_cases small : 177147*(3*M) ≤ 524288*N
    · exact DeepTowerBinaryBudget.label_below_three step M Iff.rfl
        (fun u hu h => edge u hu h (by omega)) n npos nbound
    · exact DeepTowerBinaryBudget.label_below_nine_multiple step N hN Iff.rfl
        (fun u hu h => edge u hu (by omega) h) n npos (le_trans nbound hMN)
  exact fail ((allPaid x hx hxM).trans (allPaid y hy hyM).symm)

/-- The actual Three rank at a physical bottom parent supplies the paid interval. -/
theorem original_localize {B x y M N : ℕ} (bottom : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B)
    (hx : 0<x) (hy : 0<y) (hxM : x≤M) (hyM : y≤M)
    (hMN : M≤N) (hN : N%9=0) (fail : ¬(P x ↔ P y)) :
    ∃ u : ℕ, 0<u ∧ u≤3*M ∧ 177147*u≤524288*N ∧ B≤1024*(8*u-1) ∧
      (P (4*u-1) ↔ P 1) ∧ ¬(P (8*u-1) ↔ P 1) := by
  apply localize hp hx hy hxM hyM hMN hN fail
  intro n npos hfee
  exact NativeBottom1024.native_interval hp below npos ((ThreeOriginalPrices.rank_bottom B bottom).symm ▸ hfee)


private theorem climb (h m : ℕ) : P (1+4^h*m) ↔ P (1+3^h*m) := by
  simpa only [ThreeRow303EvenShellForm.ladder] using (orbitLabel hp (2*h) (1+4^h*m))

/-- All own heights, with the final odd/even factor included in m. -/
theorem row303_ladder (k h m : ℕ) (height : 272+432*k = 2*(4^h*m)) :
    (P (91+144*k) ↔ P (9*(91+144*k)-1)) ↔
      (P (1+3^h*m) ↔ P (1+3*(3^h*m))) := by
  have low := fixedJoin hp 1 0 91 137 72 216 k (by decide) (by decide)
  have high := fixedJoin hp 1 0 818 409 648 648 k (by decide) (by decide)
  change P (91+144*k) ↔ P (137+216*k) at low
  change P (818+1296*k) ↔ P (409+648*k) at high
  rw [show 9*(91+144*k)-1 = 818+1296*k by omega]
  rw [show 137+216*k = 1+4^h*m by omega] at low
  rw [show 409+648*k = 1+4^h*(3*m) by
    rw [show 4^h*(3*m)=3*(4^h*m) by ring]; omega] at high
  exact iff_congr (low.trans (climb hp h m))
    (by simpa only [show 3^h*(3*m)=3*(3^h*m) by ring] using high.trans (climb hp h (3*m)))

theorem row314_ladder (k h m : ℕ) (height : 46+162*k = 4^h*m) :
    (P (82+288*k) ↔ P (9*(82+288*k)-1)) ↔
      (P (1+3^h*m) ↔ P (1+9*(3^h*m))) := by
  have low := fixedJoin hp 4 0 82 47 18 162 k (by decide) (by decide)
  change P (82+288*k) ↔ P (47+162*k) at low
  rw [show 47+162*k = 1+4^h*m by omega] at low
  have upper : 9*(82+288*k)-1=1+4^(h+2)*m := by
    rw [show 4^(h+2)*m=16*(4^h*m) by ring]
    omega
  rw [upper]
  exact iff_congr (low.trans (climb hp h m))
    (by simpa only [show 3^(h+2)*m=9*(3^h*m) by ring] using climb hp (h+2) m)

omit hp in
private theorem oddMultiple (h n : ℕ) (hn : n%2=1) : (3^h*n)%2=1 := by
  have h3 : 3^h%2=1 := by rw [Nat.pow_mod]; simp
  rw [Nat.mul_mod, h3, hn]

private theorem tripleLabel (v : ℕ) (hv : v%2=1) : P (1+3*v) ↔ P v := by
  have eqs : shortcutStep (1+3*v) = shortcutStep v := by
    unfold shortcutStep
    rw [ite_eq_left (Nat.even_iff.mpr (by omega)), ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  exact (hp _).trans (eqs ▸ (hp v).symm)

/-- At every even own height, ordinary steps reduce row 314 to a factor-nine comparison. -/
theorem row314_even (k g n : ℕ) (hn : n%2=1) (height : 46+162*k = 4^(g+1)*n) :
    (P (82+288*k) ↔ P (9*(82+288*k)-1)) ↔
      (P (3^g*n) ↔ P (3^(g+2)*n)) := by
  apply (row314_ladder hp k (g+1) n height).trans
  apply iff_congr
  · rw [show 3^(g+1)*n=3*(3^g*n) by ring]
    exact tripleLabel hp _ (oddMultiple g n hn)
  · rw [show 9*(3^(g+1)*n)=3*(3^(g+2)*n) by ring]
    exact tripleLabel hp _ (oddMultiple (g+2) n hn)

/-- At every odd own height at least three, ordinary steps give a factor-three comparison. -/
theorem row303_odd (k g n : ℕ) (hn : n%2=1) (height : 272+432*k = 2*(4^(g+1)*n)) :
    (P (91+144*k) ↔ P (9*(91+144*k)-1)) ↔
      (P (3^g*n) ↔ P (3^(g+1)*n)) := by
  apply (row303_ladder hp k (g+1) n height).trans
  apply iff_congr
  · rw [show 3^(g+1)*n=3*(3^g*n) by ring]
    exact tripleLabel hp _ (oddMultiple g n hn)
  · exact tripleLabel hp _ (oddMultiple (g+1) n hn)


/-- Positive representatives of both arms below a multiple of nine affordable
using directed binary comparisons at parameters strictly below half the parent. -/
def HalfWindow (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∃ x y N : ℕ, ((P B ↔ P (9*B-1)) ↔ (P x ↔ P y)) ∧
    0<x ∧ 0<y ∧ x≤N ∧ y≤N ∧ N%9=0 ∧ 1048576*N<177147*B

/-- All comparisons in this upper-price condition are directed. -/
theorem of_half_binary {B : ℕ} (window : HalfWindow P B) (one : P 1)
    (binary : ∀ u : ℕ, 0<u → 2*u<B → P (4*u-1) → P (8*u-1)) :
    P B ↔ P (9*B-1) := by
  obtain ⟨x,y,N,compare,hx,hy,xN,yN,divnine,price⟩ := window
  have fund := DeepTowerBinaryBudget.label_below_nine_multiple hp N divnine one
    (fun u hu fee => binary u hu (by omega))
  exact compare.mpr ⟨fun _ => fund y hy yN, fun _ => fund x hx xN⟩

/-- An original-rank failure in such a window yields a failed upper label outside
the native paid interval, at a parameter strictly below half the physical parent. -/
theorem half_failure {B : ℕ} (bottom : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B)
    (window : HalfWindow P B) (fail : ¬(P B ↔ P (9*B-1))) :
    ∃ u : ℕ, 0<u ∧ 2*u<B ∧ B≤1024*(8*u-1) ∧
      (P (4*u-1) ↔ P 1) ∧ ¬(P (8*u-1) ↔ P 1) := by
  obtain ⟨x,y,N,e,hx,hy,xN,yN,divnine,price⟩ := window
  obtain ⟨u,hu,_,fee,unpaid,lo,hi⟩ := original_localize hp bottom below
    hx hy xN yN le_rfl divnine (fun both => fail (e.mpr both))
  exact ⟨u,hu,by omega,unpaid,lo,hi⟩

omit hp in
private theorem growth (s n : ℕ) : 3^s*n ≤ 4^s*n :=
  Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by decide) s)

/-- All row-224 heights at least sixteen; the upper physical arm meets
the odd visitor 3+39366m after eighteen steps against one. -/
theorem row224_half (k m : ℕ) (height : 56+72*k=65536*m) :
    HalfWindow P (244+288*k) := by
  have B : 244+288*k=20+262144*m := by omega
  have U : 9*(244+288*k)-1=179+2359296*m := by omega
  have low := fixedJoin hp 5 1 244 15 9 9 k (by decide) (by decide)
  have high := fixedJoin hp 18 1 179 3 9 19683 m (by decide) (by decide)
  change P (244+288*k) ↔ P (15+18*k) at low
  change P (179+2359296*m) ↔ P (3+39366*m) at high
  rw [← U] at high
  refine ⟨15+18*k,3+39366*m,9+39366*m,iff_congr low high,?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- The odd row-303 own heights from 17 onward, with no secondary-shell restriction. -/
theorem row303_odd_half (k g n : ℕ) (hg : 7≤g) (hn : n%2=1)
    (height : 272+432*k=2*(4^(g+1)*n)) : HalfWindow P (91+144*k) := by
  obtain ⟨s,rfl⟩ : ∃ s, g=s+7 := ⟨g-7,by omega⟩
  have eqv := row303_odd hp k (s+7) n hn height
  let a := 3^s*n
  let d := 4^s*n
  have ad : a≤d := growth s n
  have apos : 0<a := Nat.mul_pos (by positivity) (by omega)
  have lo : 3^(s+7)*n=2187*a := by dsimp [a]; ring
  have hi : 3^(s+7+1)*n=6561*a := by dsimp [a]; ring
  have hd : 2*(4^(s+7+1)*n)=131072*d := by dsimp [d]; ring
  rw [hd] at height
  rw [lo,hi] at eqv
  exact ⟨_,_,6561*a,eqv,by omega,by omega,by omega,le_rfl,by omega,by omega⟩

/-- The even row-314 own heights from 16 onward, with no secondary-shell restriction. -/
theorem row314_even_half (k g n : ℕ) (hg : 7≤g) (hn : n%2=1)
    (height : 46+162*k=4^(g+1)*n) : HalfWindow P (82+288*k) := by
  obtain ⟨s,rfl⟩ : ∃ s, g=s+7 := ⟨g-7,by omega⟩
  have eqv := row314_even hp k (s+7) n hn height
  let a := 3^s*n
  let d := 4^s*n
  have ad : a≤d := growth s n
  have apos : 0<a := Nat.mul_pos (by positivity) (by omega)
  have lo : 3^(s+7)*n=2187*a := by dsimp [a]; ring
  have hi : 3^(s+7+2)*n=19683*a := by dsimp [a]; ring
  have hd : 4^(s+7+1)*n=65536*d := by dsimp [d]; ring
  rw [hd] at height
  rw [lo,hi] at eqv
  exact ⟨_,_,19683*a,eqv,by omega,by omega,by omega,le_rfl,by omega,by omega⟩

/-- The even row-303 own heights from 26 onward. -/
theorem row303_even_half (k h n : ℕ) (hh : 13≤h) (hn : 0<n)
    (height : 272+432*k=4^h*n) : HalfWindow P (91+144*k) := by
  obtain ⟨s,rfl⟩ : ∃ s, h=s+13 := ⟨h-13,by omega⟩
  have eqv := row303_ladder hp k (s+12) (2*n) (by rw [height];ring)
  let a := 3^s*n
  let d := 4^s*n
  have ad : a≤d := growth s n
  have apos : 0<a := Nat.mul_pos (by positivity) hn
  have lo : 3^(s+12)*(2*n)=1062882*a := by dsimp [a]; ring
  have hd : 4^(s+13)*n=67108864*d := by dsimp [d]; ring
  rw [hd] at height
  rw [lo] at eqv
  refine ⟨_,_,9+3188646*a,eqv,?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- The odd row-314 own heights from 25 onward. -/
theorem row314_odd_half (k h n : ℕ) (hh : 12≤h) (hn : 0<n)
    (height : 46+162*k=2*(4^h*n)) : HalfWindow P (82+288*k) := by
  obtain ⟨s,rfl⟩ : ∃ s, h=s+12 := ⟨h-12,by omega⟩
  have eqv := row314_ladder hp k (s+12) (2*n) (by rw [height]; ring)
  let a := 3^s*n
  let d := 4^s*n
  have ad : a≤d := growth s n
  have apos : 0<a := Nat.mul_pos (by positivity) hn
  have lo : 3^(s+12)*(2*n)=1062882*a := by dsimp [a]; ring
  have hd : 2*(4^(s+12)*n)=33554432*d := by dsimp [d]; ring
  rw [hd] at height
  rw [lo] at eqv
  refine ⟨_,_,9+9565938*a,eqv,?_,?_,?_,?_,?_,?_⟩ <;> omega


/-- Simultaneous raw and rounded prices on a genuinely failed directed edge. -/
def FailureAt (P : ℕ → Prop) (B M N : ℕ) : Prop :=
  ∃ u : ℕ, 0<u ∧ u≤3*M ∧ 177147*u≤524288*N ∧ B≤1024*(8*u-1) ∧
    (P (4*u-1) ↔ P 1) ∧ ¬(P (8*u-1) ↔ P 1)

/-- The three physical rows, with the original Three Below hypothesis, at every
own height and every secondary valuation. -/
theorem original_physical_rows (k : ℕ) :
    (TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244+288*k) →
      ¬(P (244+288*k) ↔ P (9*(244+288*k)-1)) →
      FailureAt P (244+288*k) (487+576*k) (495+576*k)) ∧
    (TriplingAgreementBelowWith TriplingNineStackedThree.rank P (91+144*k) →
      ¬(P (91+144*k) ↔ P (9*(91+144*k)-1)) →
      FailureAt P (91+144*k) (307+486*k) (315+486*k)) ∧
    (TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82+288*k) →
      ¬(P (82+288*k) ↔ P (9*(82+288*k)-1)) →
      FailureAt P (82+288*k) (327+1152*k) (333+1152*k)) := by
  refine ⟨?_,?_,?_⟩
  · intro below fail
    exact original_localize hp (x:=15+18*k) (y:=487+576*k) (Or.inl (by omega)) below
      (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
      (fun both => fail ((row224_representatives hp k).mpr both))
  · intro below fail
    exact original_localize hp (x:=91+144*k) (y:=307+486*k) (Or.inr (Or.inl (by omega))) below
      (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
      (fun both => fail ((row303_representatives hp k).mpr both))
  · intro below fail
    exact original_localize hp (x:=27+96*k) (y:=327+1152*k) (Or.inr (Or.inr (by omega))) below
      (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
      (fun both => fail ((row314_representatives hp k).mpr both))

#print axioms original_physical_rows
#print axioms of_half_binary
#print axioms half_failure
#print axioms row224_half
#print axioms row303_odd_half
#print axioms row303_even_half
#print axioms row314_even_half
#print axioms row314_odd_half

end CollatzConjecture.ThreeDirectedBinaryWindow
