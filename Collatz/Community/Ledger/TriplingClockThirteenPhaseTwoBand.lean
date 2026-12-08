import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Ledger.TriplingUpperHalvingReturn
import Collatz.Ledger.GapTwoDyadicAdaptive

/-!
# A pair of light gates on the phase-two clock-13 band
For B=64K with B ≡ 10 modulo 27, write H=(B−7)/3. The clock-13 upper arm
meets 8K−1. This site joins H; then 9H−1 joins 9K−1. The two gates at H
and K are paid except in the stated three ternary parent classes. The original
parent interval funds K. The signed-site argument follows the clock-17
ordinary-donor construction with the fourteen-step clock-13 word.
-/
namespace CollatzConjecture.TriplingClockThirteenPhaseTwoBand
open Function
set_option maxHeartbeats 2000000
private theorem deepIntervalLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

set_option maxHeartbeats 2000000 in
/-- The clock-13 signed site meets the odd cofactor after fourteen fixed shortcuts. -/
theorem triplingClockThirteenFiveDonorLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {h u v : ℕ} (hu : 0 < u) (hv : Odd v)
    (hshape : 3 ^ (h + 5) * u = 1 + 2 ^ 13 * v) :
    P (2 ^ h * u - 1) ↔ P v := by
  let A := 3 ^ h * u
  let Y := A - 1
  let X := shortcutStep v
  have hA : 0 < A := Nat.mul_pos (by positivity) hu
  have hscale : 243 * A = 1 + 8192 * v := by
    rw [show 243 * A = 3 ^ (h + 5) * u by dsimp only [A]; rw [pow_add]; norm_num; ring]
    exact hshape
  have hv2 := Nat.odd_iff.mp hv
  have hX : 2 * X = 3 * v + 1 := by
    change 2 * shortcutStep v = 3 * v + 1
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    clear * - hv2
    omega
  have hYX : 16384 * X = 729 * Y + 8918 := by
    dsimp only [Y]
    clear * - hA hX hscale
    omega
  have hm : Nat.ModEq 16384 (729 * Y) (729 * 14394) := by
    change (729 * Y) % 16384 = (729 * 14394) % 16384
    clear * - hYX
    omega
  have hmod : Y % 16384 = 14394 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 729) hm
  let j := Y / 16384
  have hy : Y = 14394 + 2 ^ 14 * j := by dsimp only [j]; clear * - hmod; omega
  have hx : X = 641 + 729 * j := by clear * - hYX hy; omega
  have hstep : shortcutStep^[14] Y = X := by
    rw [hy, shortcutIterate_add_pow, show shortcutStep^[14] 14394 = 641 by decide,
      show shortcutSlope 14 14394 = 729 by decide, hx]
  have hfirst : shortcutStep^[h] (2 ^ h * u - 1) = Y := adaptive_odd_shift h u hu
  exact (deepIntervalLabel hp hfirst).trans ((deepIntervalLabel hp hstep).trans (hp v).symm)


private def bRay : EarlySignedAffine := ⟨64,1728⟩
private def nRay : EarlySignedAffine := ⟨7,216⟩
private def hRay : EarlySignedAffine := ⟨19,576⟩
private def huRay : EarlySignedAffine := ⟨170,5184⟩
private def kuRay : EarlySignedAffine := ⟨8,243⟩

private theorem joins : earlySignedCheck bRay hRay 0 (1,4) nRay []=true ∧
    earlySignedCheck bRay kuRay 0 (6,0) huRay []=true := by decide +kernel

/-- The two ordinary joins work for every positive B=64K with K=1 modulo 27.
Only the two indicated helper prices need to be discharged. -/
theorem triplingClockThirteenTwoGateTransfer {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (below : TriplingAgreementBelowWith W P (64+1728*j))
    (hH : W (19+576*j)<W (64+1728*j)) (hK : W (1+27*j)<W (64+1728*j)) :
    P (7+216*j) ↔ P 1 := by
  have a := earlySignedCheck_sound hp hw joins.1 j le_rfl below
  have c := earlySignedCheck_sound hp hw joins.2 j le_rfl below
  change P (7+216*j) ↔ P (19+576*j) at a
  change P (170+5184*j) ↔ P (8+243*j) at c
  have h := below (19+576*j) (by omega) (by omega) hH
  have k := below (1+27*j) (by omega) (by omega) hK
  rw [show 9*(19+576*j)-1=170+5184*j by omega] at h
  rw [show 9*(1+27*j)-1=8+243*j by omega] at k
  have rank := (extendedTriplingWeight_ge (64+1728*j)).trans (hw.1 _)
  have low := TriplingInitialInterval38.initial_interval hp hw below (show 0<1+27*j by omega)
    ((by omega : 38*(1+27*j)<64+1728*j).trans_le rank)
  exact a.trans (h.trans (c.trans (k.symm.trans low)))

private theorem light {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {x : ℕ}
    (bin : x%16=0 ∨ x%16=3) (top : x%1099511627776≠0)
    (one : x%4782969≠1) (minus : x%4782969≠4782952) : W x≤x := by
  have h4 : x%4≠1 := by clear * - bin; rcases bin with h|h <;> omega
  have h16 : x%16≠1 := by clear * - bin; rcases bin with h|h <;> omega
  have h8 : x%8192≠2031 := by clear * - bin; rcases bin with h|h <;> omega
  have h18 : x%262144≠194543 := by clear * - bin; rcases bin with h|h <;> omega
  have h1 : x%1099511627776≠1099511627775 := by clear * - bin; rcases bin with h|h <;> omega
  have h2 : x%1099511627776≠1099511627768 := by clear * - bin; rcases bin with h|h <;> omega
  have h3 : x%1099511627776≠1099511627759 := by clear * - bin; rcases bin with h|h <;> omega
  apply hw.2.2 x _ (.inl h4) h18
  simp [extendedTriplingWeight,h8,h16,h1,h2,h3,top,one,minus]

/-- Phase D=d+2, at depths 10 through 39, on the admitted band B=10 modulo 27
outside the three explicit helper surcharge classes. -/
theorem triplingClockThirteenPhaseTwoTenModTwentySeven {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {b d u v : ℕ} (hd : 10≤d) (hi : d≤39) (base : b=2^d*u)
    (band : b%27=10) (one : b%14348907≠10) (minus : b%14348907≠14348863)
    (small : b%4782969≠64) (oddv : Odd v) (physical : 3^(d+2)*u=1+2^13*v)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  have hu : 0<u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at physical <;> omega
  let e := d-6
  let K := 2^e*u
  have bK : b=64*K := by
    dsimp only [K]
    rw [base,show d=6+e by dsimp [e];omega,pow_add]
    ring
  have modK : K%27=1 := by clear * - bK band; omega
  let j := K/27
  have reprK : K=1+27*j := by dsimp [j];clear * - modK;omega
  have repB : b=64+1728*j := by clear * - bK reprK;omega
  let H := 19+576*j
  have bindH : b=3*H+7 := by dsimp [H];clear * - repB;omega
  have K16 : K%16=0 := Nat.mod_eq_zero_of_dvd
    ((Nat.pow_dvd_pow 2 (show 4≤e by dsimp [e];omega)).trans (dvd_mul_right _ _))
  have K40 : K%1099511627776≠0 := by
    intro hz
    have all : 1099511627776 ∣ K := Nat.dvd_of_mod_eq_zero hz
    have part : 2^e*2 ∣ 2^e*u := by
      rw [←pow_succ]
      exact (Nat.pow_dvd_pow 2 (show e+1≤40 by dsimp [e];omega)).trans all
    obtain ⟨w,he⟩ := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^e) part
    have ab : Even (3^(d+2)*u) := even_iff_two_dvd.mpr (dvd_mul_of_dvd_right ⟨w,he⟩ _)
    rw [physical] at ab
    rcases ab with ⟨t,ht⟩
    change 1+8192*v=t+t at ht
    omega
  have hk := light hw (Or.inl K16) K40
    (by clear * - bK small;omega) (by clear * - bK band;omega)
  have H16 : H%16=3 := by clear * - bK bindH;omega
  have hh := light hw (Or.inr H16) (by clear * - H16;omega)
    (by clear * - one bindH;omega) (by clear * - minus bindH;omega)
  have rank := (extendedTriplingWeight_ge b).trans (hw.1 b)
  have kpaid : W K<W b := hk.trans_lt ((by clear * - reprK bK;omega : K<b).trans_le rank)
  have hpaid : W H<W b := hh.trans_lt ((by clear * - bindH;omega : H<b).trans_le rank)
  have paid : P (8*K-1) ↔ P 1 := by
    rw [reprK,show 8*(1+27*j)-1=7+216*j by omega]
    rw [repB] at below hpaid kpaid
    rw [reprK] at kpaid
    exact triplingClockThirteenTwoGateTransfer hp hw j below hpaid kpaid
  let h := d-3
  have nrep : 2^h*u=8*K := by
    dsimp only [K]
    rw [show h=3+e by dsimp [h,e];omega,pow_add]
    ring
  have signed := triplingClockThirteenFiveDonorLabel hp hu oddv
    (show 3^(h+5)*u=1+2^13*v by rwa [show h+5=d+2 by dsimp [h];omega])
  rw [nrep] at signed
  have upper := triplingUpperHalving_upperLabel hp hu (by decide : 2≤13) (Or.inl rfl) physical
  rw [←base] at upper
  have hl := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 38<2^10)
    (Nat.pow_le_pow_right (by decide) hd)) hu
  rw [←base] at hl
  have lower := TriplingInitialInterval38.initial_interval hp hw below hu (hl.trans_le rank)
  have start := deepIntervalLabel hp (shortcutFork_halvings d u)
  rw [←base] at start
  exact start.trans (lower.trans (paid.symm.trans (signed.trans upper.symm)))

#print axioms triplingClockThirteenFiveDonorLabel
#print axioms triplingClockThirteenTwoGateTransfer
#print axioms triplingClockThirteenPhaseTwoTenModTwentySeven
end CollatzConjecture.TriplingClockThirteenPhaseTwoBand
