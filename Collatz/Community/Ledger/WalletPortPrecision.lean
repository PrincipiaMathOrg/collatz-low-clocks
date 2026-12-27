import Collatz.Community.Ledger.WalletNestedAtlasCore
namespace CollatzConjecture.WalletPortPrecision
open WalletCriticalSampleCheck (Row S)

def fee : ℕ := 61917364224
/-- Exact slope equality at the lower physical port, on one complete parameter class. -/
def Match (z:Row) (L p d m j e n:ℕ) : Prop :=
    0 < n ∧ 3^(19+e+m)*n = 2^(d+m+j)*3^(L+p) ∧ fee*n ≤ 2^30*S z*3^L

theorem split {z L p d m j e n} (ok:Match z L p d m j e n) :
    19+e+m ≤ L+p ∧ 2^(d+m+j) ∣ n ∧ fee * 2^(d+m+j) ≤ 2^30*S z*3^L := by
  obtain ⟨pos,eq,pr⟩:=ok
  let a:=19+e+m
  let b:=L+p
  let k:=d+m+j
  change 3^a*n=2^k*3^b at eq
  have div : 3^a ∣ 3^b := by
    have c:(3^a).Coprime (2^k):=((by decide:Nat.Coprime 3 2).pow_left _).pow_right _
    exact c.dvd_of_dvd_mul_left ⟨n,eq.symm⟩
  have le:a≤b:=(Nat.pow_dvd_pow_iff_le_right (by decide:1<3)).mp div
  have dvd:2^k∣n :=by
    have c:(2^k).Coprime (3^a):=((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
    apply c.dvd_of_dvd_mul_left
    exact ⟨3^b,eq⟩
  exact ⟨le,dvd,(Nat.mul_le_mul_left _ (Nat.le_of_dvd pos dvd)).trans pr⟩

theorem budget {z L p d m j e n} (ok:Match z L p d m j e n) :
    d+m+j ≤ (2^30*S z*3^L/fee).log2 := by
  obtain ⟨_,_,cap⟩:=split ok
  have q : 2^(d+m+j) ≤ 2^30*S z*3^L/fee :=
    (Nat.le_div_iff_mul_le (by decide:0<fee)).2 ((Nat.mul_comm _ _).le.trans cap)
  exact (Nat.le_log2 (by have:=Nat.two_pow_pos (d+m+j);omega)).2 q

theorem limits :
    ((2^30*S .r29*3^22/fee).log2,(2^30*S .r40*3^23/fee).log2,(2^30*S .k24*3^21/fee).log2)
      =(70,74,86) := by decide +kernel

open WalletTernaryPorts (Cell)
open WalletNestedAtlasCore (check)
set_option maxRecDepth 40000
def witness0 : Cell := ⟨3579604066,94143178827,44889609852236421741,1180591620717411303424,90,true⟩
theorem check0 : check .r29 witness0=true := by decide +kernel
def witness1 : Cell := ⟨56054210824,282429536481,937255110507227778093,4722366482869645213696,92,true⟩
theorem check1 : check .r40 witness1=true := by decide +kernel
def witness2 : Cell := ⟨78171034757,282429536481,326764933187651314285,1180591620717411303424,90,true⟩
theorem check2 : check .r40 witness2=true := by decide +kernel
def witness3 : Cell := ⟨245729788949,282429536481,2054363955059448021613,2361183241434822606848,91,true⟩
theorem check3 : check .r40 witness3=true := by decide +kernel
def witness4 : Cell := ⟨257569709132,282429536481,1076674359708218696301,1180591620717411303424,90,true⟩
theorem check4 : check .r40 witness4=true := by decide +kernel
def witness5 : Cell := ⟨266489420241,282429536481,1113959894095709479533,1180591620717411303424,90,true⟩
theorem check5 : check .r40 witness5=true := by decide +kernel
def witness6 : Cell := ⟨271681927253,282429536481,18170643810879819598189,18889465931478580854784,94,true⟩
theorem check6 : check .r40 witness6=true := by decide +kernel
def witness7 : Cell := ⟨25664525670,31381059609,965529027183954975341,1180591620717411303424,90,true⟩
theorem check7 : check .k24 witness7=true := by decide +kernel
#print axioms check7
#print axioms split
#print axioms budget
#print axioms limits
end CollatzConjecture.WalletPortPrecision
