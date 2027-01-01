import Collatz.Community.Ledger.BankShellAlgebra
import Collatz.Community.Ledger.BankShellScan

namespace CollatzConjecture.BankShellTest
open BankShellAlgebra BankShellScan BankRayDensity BankRayIntervals BankRayCoordinate
open BankOriginalPurchases
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def matchesCode (n a x : ℕ) := x ≡ BankShellScan.code n a [MOD 3^e n a]
def active (i : Fin 5) (r n a : ℕ) := j n a+(15-n)*(families i).gap ≤ r
def normalized (i : Fin 5) (r u : ℕ) := 2^((families i).base+r)*u
def valid (x : ℕ) := ∃ n a, Accepted n a ∧ matchesCode n a x

theorem deep {i : Fin 5} {r n a : ℕ} (hr : 13 ≤ r) (ha : Accepted n a) : active i r n a := by
  have gap : ∀ i : Fin 5, (families i).gap ≤ 3 := by decide +kernel
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left (15-n) (gap i)) _).trans
    ((cert ha).2.2.1.trans hr)

theorem isUnit {n a x : ℕ} (ha : Accepted n a) (h : matchesCode n a x) : ¬ 3 ∣ x := by
  have E := cert ha
  have dv : 3 ∣ 3^e n a := dvd_pow_self 3 E.2.2.2.1.ne'
  intro d
  unfold matchesCode at h
  exact unit_mul E.2.1 (j n a+1)
    (Nat.dvd_of_mod_eq_zero (Eq.trans (h.symm.of_dvd dv) (Nat.mod_eq_zero_of_dvd d)))

theorem factored {i : Fin 5} {n a z k : ℕ} (ha : Accepted n a) :
    let f := families i
    let q := f.w-f.v+k+j n a
    CRT f k n a z ↔ 2^k*Y f z ≡ 3^q*(2*unitPart n a) [MOD 3^(q+e n a)] := by
  let f := families i
  have E := cert ha
  have le : j n a ≤ n+20 := by have := E.2.2.1; omega
  have right : g f k*(2*value n a) = 3^(f.w-f.v+k+j n a)*(2*unitPart n a) := by
    change g f k*(2*S n a) = _
    rw [E.1,pow_add 3 (f.w-f.v+k)]
    unfold g
    ring
  have md : period f k n = 3^(f.w-f.v+k+j n a+e n a) := by
    unfold period e
    congr 1
    omega
  refine (coordinate i k n a z).trans ?_
  rw [right,md]

theorem test {i : Fin 5} {r u n a z t : ℕ} (ha : Accepted n a)
    (hu : ¬ 3 ∣ u) (hy : Y (families i) z = 3^depth i r*u) :
    hit i t n a z ↔ j n a+(15-n)*(families i).gap+t=r ∧
      matchesCode n a (normalized i r u) := by
  let f := families i
  let k := phase f n t
  have H := normalize (p:=depth i r) (q:=f.w-f.v+k+j n a) (k:=k) (j:=j n a)
    hu (cert ha).2.1 (cert ha).2.2.2.1
  refine (factored (i:=i) (k:=k) (z:=z) ha).trans ?_
  rw [hy,show 2^k*(3^depth i r*u)=3^depth i r*(2^k*u) by ring,H]
  unfold matchesCode normalized BankShellScan.code
  have h : depth i r = f.w-f.v+k+j n a ↔ j n a+(15-n)*(families i).gap+t=r := by
    unfold depth k phase f
    omega
  rw [h]
  apply and_congr_right
  intro eq
  rw [show k+j n a=(families i).base+r by unfold k phase f; omega]

theorem membership {i : Fin 5} {r u z : ℕ}
    (hu : ¬ 3 ∣ u) (hy : Y (families i) z = 3^depth i r*u) :
    U i z ↔ ∃ n a, Accepted n a ∧ active i r n a ∧ matchesCode n a (normalized i r u) := by
  constructor
  · rintro ⟨t,n,a,ha,x⟩
    obtain ⟨eq,h⟩ := (test ha hu hy).mp x
    exact ⟨n,a,ha,by unfold active; omega,h⟩
  · rintro ⟨n,a,ha,l,h⟩
    obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le l
    exact ⟨t,n,a,ha,(test ha hu hy).mpr ⟨eq.symm,h⟩⟩

theorem criterion {i : Fin 5} {r u z : ℕ} (hr : 13 ≤ r)
    (hu : ¬ 3 ∣ u) (hy : Y (families i) z = 3^depth i r*u) :
    U i z ↔ valid (normalized i r u) := by
  rw [membership hu hy]
  constructor
  · rintro ⟨n,a,h,_,v⟩
    exact ⟨n,a,h,v⟩
  · rintro ⟨n,a,h,v⟩
    exact ⟨n,a,h,deep hr h,v⟩

theorem paid {i : Fin 5} {r u z l : ℕ} (hr : 13 ≤ r)
    (hu : ¬ 3 ∣ u) (hy : Y (families i) z = 3^depth i r*u)
    (h : valid (normalized i r u)) (loc : Row314CommonRank.parent l = buyer (families i) z) :
    Row314CommonRank.Paid Row314PrepaidFrontier.old l :=
  BankRayDensity.purchase ((criterion hr hu hy).mpr h) loc

#print axioms membership
#print axioms paid
end CollatzConjecture.BankShellTest

namespace CollatzConjecture.BankShellLift
open BankShellAlgebra BankShellScan BankShellTest BankRayDensity BankRayIntervals BankRayCoordinate
open BankOriginalPurchases
set_option maxHeartbeats 4000000

theorem realize (i : Fin 5) (r x : ℕ) (hx : ¬ 3 ∣ x) :
    ∃ z u : ℕ, ¬ 3 ∣ u ∧ Y (families i) z = 3^depth i r*u ∧
      normalized i r u ≡ x [MOD 3^35] := by
  let k := (families i).base+r
  have co : Nat.Coprime (2^k) (3^35) := (show Nat.Coprime 2 3 by decide).pow _ _
  obtain ⟨v,lt,H⟩ := BankLinearCRT.linear (by positivity : 0 < 3^35) co 0 x
  have hv := (H v).mpr (Nat.mod_eq_of_lt lt)
  rw [zero_add] at hv
  obtain ⟨z,hz⟩ := BankShellAlgebra.lift i (depth i r) v
  have dv : 3^depth i r ∣ Y (families i) z := by
    have D := hz.of_dvd (pow_dvd_pow 3 (show depth i r ≤ depth i r+35 by omega))
    exact Nat.dvd_of_mod_eq_zero (Eq.trans D (Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)))
  obtain ⟨u,eu⟩ := dv
  rw [eu] at hz
  have E := (((cancel3 _ _ _ _).mp hz).mul_left (2^k)).trans hv
  refine ⟨z,u,?_,eu,E⟩
  intro d
  have D := E.symm.of_dvd (show 3 ∣ 3^35 by decide)
  exact hx (Nat.dvd_of_mod_eq_zero (Eq.trans D (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right d _))))

theorem recover {i : Fin 5} {r z u x n a : ℕ} (hr : 13 ≤ r)
    (hu : ¬ 3 ∣ u) (hy : Y (families i) z = 3^depth i r*u)
    (h : normalized i r u ≡ x [MOD 3^35]) (ha : Accepted n a) (hitx : matchesCode n a x) :
    ∃ t, hit i t n a z := by
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (deep (i:=i) hr ha)
  have E := h.of_dvd (pow_dvd_pow 3 (cert ha).2.2.2.2)
  exact ⟨t,(test ha hu hy).mpr ⟨eq.symm,E.trans hitx⟩⟩

theorem unique {n m a b x : ℕ} (ha : Accepted n a) (hb : Accepted m b)
    (v : matchesCode n a x) (w : matchesCode m b x) : n=m ∧ a=b := by
  obtain ⟨z,u,hu,hy,h⟩ := realize 0 13 x (isUnit ha v)
  obtain ⟨t,p⟩ := recover (le_refl 13) hu hy h ha v
  obtain ⟨s,q⟩ := recover (le_refl 13) hu hy h hb w
  have H := BankRayUnique.unique (i:=0) (t:=t) (u:=s) (z:=z) ha hb p q
  exact ⟨H.1,H.2.1⟩

#print axioms unique
end CollatzConjecture.BankShellLift
