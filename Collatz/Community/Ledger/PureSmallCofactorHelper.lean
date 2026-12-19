import Collatz.Community.Ledger.Zero81MarkedLiftTransfer
import Collatz.Community.Ledger.Zero81LiveClasses
import Collatz.Community.Ledger.Row224SingleHelper1551304
import Collatz.Community.Ledger.ShortcutBasics
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.PureSmallCofactorHelper
open Function TriplingNineStackedThree

def B (n : ℕ) := 108532+124416*n
def C (n : ℕ) := 64315+73728*n
def X (t v : ℕ) := 2^(812+66*t)*v

private theorem affine (h a d r s : ℕ)
    (base : shortcutStep^[h] a = r) (slope : 3^shortcutOddCount h a*d = s)
    (n : ℕ) : shortcutStep^[h] (a+2^h*(d*n)) = r+s*n := by
  rw [shortcutIterate_add_two_pow_mul, base, ← mul_assoc, slope]

theorem contacts (n : ℕ) :
    shortcutStep^[9] (C n) = shortcutStep^[5] (B n) ∧
    shortcutStep^[8] (9*C n-1) = shortcutStep^[4] (9*B n-1) := by
  have cm := affine 9 64315 144 10175 11664 (by decide +kernel) (by decide +kernel) n
  have bm := affine 5 108532 3888 10175 11664 (by decide +kernel) (by decide +kernel) n
  have cu := affine 8 578834 2592 549443 629856 (by decide +kernel) (by decide +kernel) n
  have bu := affine 4 976787 69984 549443 629856 (by decide +kernel) (by decide +kernel) n
  have ec : 9*C n-1 = 578834+2^8*(2592*n) := by unfold C; omega
  have eb : 9*B n-1 = 976787+2^4*(69984*n) := by unfold B; omega
  have ec0 : C n = 64315+2^9*(144*n) := by unfold C; omega
  have eb0 : B n = 108532+2^5*(3888*n) := by unfold B; omega
  exact ⟨by rw [ec0,eb0,cm,bm], by rw [ec,eb,cu,bu]⟩

theorem smaller (n : ℕ) : 0<C n ∧ C n<B n ∧ C n%9=1 := by
  unfold B C
  omega

private theorem normalB (n : ℕ) : MersenneFiveWords.normal (B n) := by
  unfold MersenneFiveWords.normal
  left
  unfold B
  refine ⟨by omega, ?_, by omega⟩
  rintro ⟨q,hq⟩
  omega

private theorem normalC (n : ℕ) : MersenneFiveWords.normal (C n) := by
  unfold MersenneFiveWords.normal
  right
  unfold C
  refine ⟨by omega, ?_, by omega⟩
  rintro ⟨q,hq⟩
  omega

theorem ranks (n : ℕ) :
    EvenCoverActualParent.W (B n) = 81000*B n ∧
    EvenCoverActualParent.W (C n) = 81000*C n ∧
    ThreeHeightSixRank.W (B n) = 4617*B n ∧
    ThreeHeightSixRank.W (C n) = 81*C n := by
  refine ⟨MersenneAdjacentPrice.exact_fee (normalB n),
    MersenneAdjacentPrice.exact_fee (normalC n), ?_, ?_⟩
  · have e := Row224SingleHelper1551304.w_row224 (B n)
      (by unfold B; omega) (by unfold B; omega) (by unfold B; omega) (by unfold B; omega)
    rw [e]
    ring
  · exact Zero81MarkedLiftTransfer.price81 (C n) (by unfold C; omega)
      (by unfold C; rintro ⟨q,hq⟩; omega) (by unfold C; omega)
      (Zero81LiveClasses.safe_of_residue _ (by unfold C; omega))

private theorem sameLabel {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h j a b : ℕ} (meet : shortcutStep^[h] a = shortcutStep^[j] b) : P a ↔ P b := by
  have path (r x : ℕ) : P x ↔ P (shortcutStep^[r] x) := by
    induction r with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  have p := path h a
  rw [meet] at p
  exact p.trans (path j b).symm

private theorem pay {P : ℕ → Prop} {R : ℕ → ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ)
    (below : TriplingAgreementBelowWith R P (B n)) (cash : R (C n) < R (B n)) :
    P (B n) ↔ P (9*B n-1) := by
  obtain ⟨lo,hi⟩ := contacts n
  obtain ⟨pos,_,unit⟩ := smaller n
  exact (sameLabel inv lo).symm.trans
    ((below _ pos unit cash).trans (sameLabel inv hi))

theorem payW1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B n)) :
    P (B n) ↔ P (9*B n-1) := by
  apply pay inv n below
  rw [(ranks n).1,(ranks n).2.1]
  exact Nat.mul_lt_mul_of_pos_left (smaller n).2.1 (by decide)

theorem payCurrent {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B n)) :
    P (B n) ↔ P (9*B n-1) := by
  apply pay inv n below
  rw [(ranks n).2.2.1,(ranks n).2.2.2]
  have h := (smaller n).2.1
  omega

private theorem x_phase {t v : ℕ} (hv : v*46^t ≡ 163 [MOD 243]) :
    X t v ≡ 166 [MOD 243] := by
  unfold X
  rw [pow_add, pow_mul]
  have h0 : (2:ℕ)^812 ≡ 4 [MOD 243] := by decide +kernel
  have h1 : (2:ℕ)^66 ≡ 46 [MOD 243] := by decide +kernel
  calc
    _ ≡ (4*46^t)*v [MOD 243] := (h0.mul (h1.pow t)).mul_right v
    _ = 4*(v*46^t) := by ring
    _ ≡ 4*163 [MOD 243] := hv.mul_left 4
    _ ≡ 166 [MOD 243] := by decide +kernel

private theorem x_multiple (t v : ℕ) : 512 ∣ X t v := by
  unfold X
  rw [show 812+66*t=9+(803+66*t) by omega,pow_add,mul_assoc]
  exact ⟨_,rfl⟩

theorem physical (t v : ℕ) (hv : v*46^t ≡ 163 [MOD 243]) :
    ∃ n, X t v-12 = B n ∧ (16*X t v-199)/27 = C n := by
  have hx := x_phase hv
  obtain ⟨w,hw⟩ := x_multiple t v
  have b : w ≡ 212 [MOD 243] := calc
    _ ≡ (215*512)*w [MOD 243] := by simpa only [one_mul] using ((by decide : 215*512 ≡ 1 [MOD 243]).mul_right w).symm
    _ = 215*X t v := by rw [hw]; ring
    _ ≡ 215*166 [MOD 243] := hx.mul_left 215
    _ ≡ 212 [MOD 243] := by decide
  change w%243=212 at b
  have e := Nat.mod_add_div w 243
  rw [b] at e
  refine ⟨w/243, ?_, ?_⟩
  · unfold B
    rw [hw]
    omega
  · unfold C
    rw [hw]
    omega

def cofactor (t : ℕ) : ℕ := (163*Nat.powMod 46 (27-t%27) 243)%243

theorem selected (t : ℕ) : cofactor t*46^t ≡ 163 [MOD 243] := by
  have v : cofactor t ≡ 163*46^(27-t%27) [MOD 243] := by
    unfold cofactor
    rw [Nat.powMod_def]
    exact (Nat.mod_modEq _ _).trans
      ((Nat.mod_modEq _ _).mul_left 163)
  have hp : (46:ℕ)^27 ≡ 1 [MOD 243] := by decide +kernel
  have he : 27-t%27+t=27*(t/27+1) := by
    have e := Nat.mod_add_div t 27
    omega
  calc
    _ ≡ (163*46^(27-t%27))*46^t [MOD 243] := v.mul_right _
    _ = 163*((46^27)^(t/27+1)) := by rw [Nat.mul_assoc, ←pow_add, he, pow_mul]
    _ ≡ 163 [MOD 243] := by simpa only [one_pow,Nat.mul_one] using (hp.pow (t/27+1)).mul_left 163

theorem small_cofactor (t : ℕ) : 0<cofactor t ∧ cofactor t≤235 ∧ cofactor t%9=1 := by
  have hlt : cofactor t<243 := Nat.mod_lt _ (by decide)
  have congr := (selected t).of_dvd (by decide : 9 ∣ 243)
  have h46 : (46:ℕ) ≡ 1 [MOD 9] := by decide
  have e := (((h46.pow t).mul_left (cofactor t)).symm.trans congr)
  rw [one_pow,Nat.mul_one] at e
  change cofactor t%9=1 at e
  omega

theorem pure_selected (u : ℕ) : (1:ℕ)*46^(9+27*u) ≡ 163 [MOD 243] := by
  rw [one_mul,pow_add,pow_mul]
  have h0 : (46:ℕ)^9 ≡ 163 [MOD 243] := by decide
  have hp : (46:ℕ)^27 ≡ 1 [MOD 243] := by decide +kernel
  simpa only [one_pow,Nat.mul_one] using h0.mul (hp.pow u)


def PaysBoth (b : ℕ) : Prop :=
  ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
    (TriplingAgreementBelowWith EvenCoverActualParent.W P b →
      (P b ↔ P (9*b-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P b →
      (P b ↔ P (9*b-1)))

theorem cofactor_payment (t v : ℕ) (hv : v*46^t ≡ 163 [MOD 243]) :
    let b := X t v-12
    let c := (16*X t v-199)/27
    0<c ∧ c<b ∧ c%9=1 ∧ 27*c+7=16*b ∧ PaysBoth b := by
  obtain ⟨n, eB, eC⟩ := physical t v hv
  dsimp only
  rw [eB,eC]
  obtain ⟨pos, size, unit⟩ := smaller n
  refine ⟨pos,size,unit,?_,?_⟩
  · unfold B C
    omega
  · intro P inv
    exact ⟨payW1 inv n,payCurrent inv n⟩

theorem paid_at_every_grade (t : ℕ) :
    ∃ v, 0<v ∧ v≤235 ∧ v%9=1 ∧ PaysBoth (X t v-12) := by
  obtain ⟨pos,bound,unit⟩ := small_cofactor t
  exact ⟨cofactor t,pos,bound,unit,(cofactor_payment t (cofactor t) (selected t)).2.2.2.2⟩

theorem paid_pure_progression (u : ℕ) :
    PaysBoth (2^(812+66*(9+27*u))-12) := by
  intro P inv
  have paid := (cofactor_payment (9+27*u) 1 (pure_selected u)).2.2.2.2 (P:=P) inv
  simpa only [X,Nat.mul_one] using paid

#print axioms cofactor_payment
#print axioms paid_at_every_grade
#print axioms paid_pure_progression

#print axioms contacts
#print axioms payW1
#print axioms payCurrent
#print axioms physical
#print axioms small_cofactor
#print axioms pure_selected
end CollatzConjecture.PureSmallCofactorHelper
