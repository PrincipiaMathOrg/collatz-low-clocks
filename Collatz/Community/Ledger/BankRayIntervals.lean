import Collatz.Community.Ledger.BankOriginalPurchases
import Collatz.Community.Ledger.FiveWalletArbitraryTCore

namespace CollatzConjecture.BankRayIntervals
open BankExitWords
set_option maxHeartbeats 16000000
set_option maxRecDepth 80000

def Accepted (n a : ℕ) := (n=15 ∧ a ∈ words15) ∨ (n=14 ∧ a ∈ words14)
def S (n a : ℕ) := 8*(2^23+a)+3^n*936511649
def A : ℕ := 540000000
def L : ℕ := 3^34
def ok (n a : ℕ) := decide (a ≤ A ∧ S n a % 3^13 ≠ 0)
theorem list15 : words15.all (ok 15) = true := by decide +kernel
theorem list14 : words14.all (ok 14) = true := by decide +kernel

theorem bounds {n a} (h : Accepted n a) : a ≤ A ∧ ¬ 3^13 ∣ S n a := by
  have E : ok n a = true := by
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact List.all_eq_true.mp list15 _ h
    · exact List.all_eq_true.mp list14 _ h
  have B : a ≤ A ∧ S n a % 3^13 ≠ 0 := of_decide_eq_true E
  exact ⟨B.1,FiveWalletArbitraryTCore.valuation_bound B.2⟩

def r (n m d : ℕ) := (2^d*S n 0 + L - (3^d*S m A)%L)%L
def Box (n m d : ℕ) : Prop :=
  0 < r n m d ∧ r n m d + 8*A*(2^d+3^d) < L ∧
  2^d*S n 0 ≡ 3^d*S m A + r n m d [MOD L]
instance (n m d) : Decidable (Box n m d) := by unfold Box; infer_instance

theorem boxes : ∀ i j : Fin 2, ∀ d : Fin 13,
    (14+i.val=14+j.val ∧ d.val=0) ∨ Box (14+i.val) (14+j.val) d.val := by
  decide +kernel

private theorem index {n a} (h : Accepted n a) : ∃ i : Fin 2, n=14+i.val := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩

private theorem reduce {c x y m : ℕ} (h : c+x ≡ c+y [MOD m]) : x ≡ y [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
  simpa only [Nat.cast_add,add_right_inj] using h

private theorem miss {n m d a b : ℕ} (box : Box n m d) (ha : a ≤ A) (hb : b ≤ A)
    (eq : 2^d*S n a ≡ 3^d*S m b [MOD L]) : False := by
  obtain ⟨pos,top,h⟩ := box
  let x := 2^d*8*a
  let y := 3^d*8*(A-b)
  have ex : 2^d*S n a = 2^d*S n 0 + x := by unfold x S; ring
  have ey : 3^d*S m b + y = 3^d*S m A := by
    unfold y S
    rw [show 8*(2^23+A)=8*(2^23+b)+8*(A-b) by omega]
    ring
  have E := eq.add_right y
  rw [ey,ex] at E
  have J := ((h.add_right x).add_right y).symm.trans E
  have Z : r n m d + (x+y) ≡ 0 [MOD L] := by
    apply reduce (c:=3^d*S m A)
    simpa only [add_zero,add_assoc] using J
  have small : r n m d + (x+y) < L := by
    have X : x ≤ 2^d*8*A := Nat.mul_le_mul_left _ ha
    have Y : y ≤ 3^d*8*A := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [show 8*A*(2^d+3^d)=2^d*8*A+3^d*8*A by ring] at top
    omega
  unfold Nat.ModEq at Z
  rw [Nat.mod_eq_of_lt small,Nat.zero_mod] at Z
  omega

theorem separate {n m d a b : ℕ} (ha : Accepted n a) (hb : Accepted m b)
    (eq : 2^d*S n a ≡ 3^d*S m b [MOD L]) : n=m ∧ a=b ∧ d=0 := by
  obtain ⟨ba,na⟩ := bounds ha
  have bb := (bounds hb).1
  have lt : d < 13 := by
    by_contra! ge
    have E := eq.of_dvd (show 3^13 ∣ L from pow_dvd_pow 3 (by decide : 13 ≤ 34))
    have D : 3^13 ∣ 3^d*S m b := dvd_mul_of_dvd_left (pow_dvd_pow 3 ge) _
    have P : 3^13 ∣ 2^d*S n a := Nat.dvd_of_mod_eq_zero (Eq.trans E (Nat.mod_eq_zero_of_dvd D))
    have cop : Nat.Coprime (3^13) (2^d) := (show Nat.Coprime 3 2 by decide).pow _ _
    exact na (cop.dvd_of_dvd_mul_left P)
  obtain ⟨i,rfl⟩ := index ha
  obtain ⟨j,rfl⟩ := index hb
  rcases boxes i j ⟨d,lt⟩ with same | box
  · obtain ⟨e,ed⟩ := same
    change d=0 at ed
    subst d
    rw [e,pow_zero,pow_zero,one_mul,one_mul] at eq
    have shift (p c : ℕ) : S p c = S p 0 + 8*c := by unfold S; ring
    rw [shift _ a,shift (14+j.val) b] at eq
    have E := reduce eq
    have top : 8*A < L := by decide +kernel
    unfold Nat.ModEq at E
    rw [Nat.mod_eq_of_lt ((Nat.mul_le_mul_left 8 ba).trans_lt top),
        Nat.mod_eq_of_lt ((Nat.mul_le_mul_left 8 bb).trans_lt top)] at E
    exact ⟨e,by omega,rfl⟩
  · exact False.elim (miss box ba bb eq)

#print axioms separate
end CollatzConjecture.BankRayIntervals
