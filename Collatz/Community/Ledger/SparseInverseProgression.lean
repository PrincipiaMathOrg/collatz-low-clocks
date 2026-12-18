import Collatz.Community.Ledger.SparseReverseClock
import Collatz.Community.Ledger.FitsCylinderSparse

/-!
# Exact criterion for a whole affine progression of affordable predecessors

The slope equality and inequality are necessary as well as sufficient
when the clock and the two strides are prescribed. Transfer the progression
to actual Fits buyers, with no clock limit. Applications from n-9d391052f2
give the constructive sides at depths 54 and 56. No optimality claim here.
-/
namespace CollatzConjecture.SparseInverseProgression

open SparseReverseBlocks
open SparseReverseClock (Short Mixed)
open SparseReversePaid (Paid)
open TriplingMersenneSupport (S)
set_option maxRecDepth 32000
set_option maxHeartbeats 1500000

def Cert (p m A y s : ℕ) : Prop :=
  0 < y ∧ 196609*y < buyer A ∧ shortcutStep^[p] y = 9*buyer A-1 ∧
  shortcutSlope p y*s = 1296*3^m ∧ 196609*2^p*s ≤ 144*3^m

def AllLifts (p m A y s : ℕ) : Prop :=
  ∀ i : ℕ, let z := y+2^p*(s*i)
           let B := buyer (A+3^m*i)
           0 < z ∧ 196609*z < B ∧ shortcutStep^[p] z = 9*B-1

private theorem lines (p m A y s i : ℕ) :
    buyer (A+3^m*i) = buyer A+(144*3^m)*i ∧
    196609*(y+2^p*(s*i)) = 196609*y+(196609*2^p*s)*i ∧
    shortcutStep^[p] (y+2^p*(s*i)) =
      shortcutStep^[p] y+(shortcutSlope p y*s)*i ∧
    9*buyer (A+3^m*i)-1 = 9*buyer A-1+(1296*3^m)*i := by
  have eq : buyer (A+3^m*i) = buyer A+(144*3^m)*i := by unfold buyer; ring
  refine ⟨eq,by ring,?_,?_⟩
  · rw [shortcutIterate_add_pow, Nat.mul_assoc (shortcutSlope p y) s i]
  · rw [eq, Nat.mul_add, ← Nat.mul_assoc 9 (144*3^m) i,
      ← Nat.mul_assoc 9 144 (3^m),show (9:ℕ)*144=1296 by decide]
    have pos : 0 < buyer A := by unfold buyer; omega
    omega

theorem allLifts_iff (p m A y s : ℕ) : AllLifts p m A y s ↔ Cert p m A y s := by
  constructor
  · intro h
    have base := h 0
    simp only [Nat.mul_zero,Nat.add_zero] at base
    obtain ⟨yp,fee,hit⟩ := base
    refine ⟨yp,fee,hit,?_,?_⟩
    · have t := (h 1).2.2
      obtain ⟨_,_,out,face⟩ := lines p m A y s 1
      rw [out,face,hit,Nat.mul_one,Nat.mul_one] at t
      exact Nat.add_left_cancel t
    · by_contra! bad
      let i := buyer A
      have t := (h i).2.1
      obtain ⟨eq,cost,_,_⟩ := lines p m A y s i
      rw [cost,eq] at t
      have too := Nat.mul_le_mul_right i
        (show 144*3^m+1 ≤ 196609*2^p*s from bad)
      rw [Nat.add_mul,Nat.one_mul] at too
      change 196609*y+(196609*2^p*s)*i < i+(144*3^m)*i at t
      omega
  · rintro ⟨yp,fee,hit,sl,bound⟩ i
    refine ⟨Nat.add_pos_left yp _,?_,?_⟩
    · obtain ⟨eq,cost,_,_⟩ := lines p m A y s i
      rw [cost,eq]
      exact Nat.add_lt_add_of_lt_of_le fee (Nat.mul_le_mul_right i bound)
    · obtain ⟨_,_,out,face⟩ := lines p m A y s i
      rw [out,face,hit,sl]

def Family (p m A : ℕ) : Prop :=
  ∀ N ≥ m, ∃ b : ℕ, ∀ j < 3^(N-m),
    let k := A+3^m*(b+width N*j)
    Fits N k ∧ S (buyer k) ∧ Short p k ∧ Mixed (buyer k) ∧ Paid (buyer k)

theorem family {p m A y s : ℕ} (sm : A<3^m) (cert : Cert p m A y s) :
    Family p m A := by
  intro N room
  obtain ⟨b,hb⟩ := impose sm room
  refine ⟨b,?_⟩
  intro j hj
  let k := A+3^m*(b+width N*j)
  have fit : Fits N k := hb j hj
  have mem : S (buyer k) :=
    (FitsCylinderSparse.oorWitness_S (FitsCylinderSparse.fits_oorWitness (N:=N) (k:=k) fit)).2
  have lift := (allLifts_iff p m A y s).mpr cert (b+width N*j)
  have short : Short p k := ⟨y+2^p*(s*(b+width N*j)),lift⟩
  have mix := SparseReverseClock.mix fit short
  exact ⟨fit,mem,short,mix,SparseReverseClock.mixed_paid mem mix⟩

theorem zero_address :
    ∃ A < 3^54, A % 3^11 = 0 ∧ Family 71 54 A := by
  have cert : Cert 71 54 28604859268664474710742619 18584108629826769780735 16 := by
    unfold Cert
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  exact ⟨28604859268664474710742619,by decide,by decide,family (by decide) cert⟩

theorem one_address :
    ∃ A < 3^56, A % 3^11 = 1 ∧ Family 74 56 A := by
  have cert : Cert 74 56 199122891074685502176073222 114992783527079428751359 16 := by
    unfold Cert
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  exact ⟨199122891074685502176073222,by decide,by decide,family (by decide) cert⟩

#print axioms allLifts_iff
#print axioms family
#print axioms zero_address
#print axioms one_address
end CollatzConjecture.SparseInverseProgression
