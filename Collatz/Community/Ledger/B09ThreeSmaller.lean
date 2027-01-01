import Collatz.Community.Ledger.B09RunRank

namespace CollatzConjecture.B09ThreeSmaller
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000


variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)
private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

def a (j : ℕ) := 14323+17496*j
def b (j : ℕ) := 20119+24576*j
def c (j : ℕ) := 2122+2592*j
def U (j : ℕ) := 16114+19683*j
def X (j : ℕ) := 199+243*j

theorem one (j : ℕ) : Q P (a j) ↔ (P (U j) ↔ P (48340+59049*j)) := by
  unfold a U Q
  rw [show 9*(14323+17496*j)-1=128906+2^3*19683*j by omega]
  exact iff_congr (nf inv 3 14323 2187 16114 19683 j (by decide +kernel))
    (nf inv 3 128906 19683 48340 59049 j (by decide +kernel))

theorem two (j : ℕ) : Q P (b j) ↔ (P (X j) ↔ P (48341+59049*j)) := by
  unfold b X Q
  rw [show 9*(20119+24576*j)-1=181070+2^13*27*j by omega]
  exact iff_congr (nf inv 13 20119 3 199 243 j (by decide +kernel))
    (nf inv 13 181070 27 48341 59049 j (by decide +kernel))

theorem three (j : ℕ) : Q P (c j) ↔ (P (X j) ↔ P (U j)) := by
  unfold c X U Q
  rw [show 9*(2122+2592*j)-1=19097+2^5*729*j by omega]
  exact iff_congr (nf inv 5 2122 81 199 243 j (by decide +kernel))
    (nf inv 5 19097 729 16114 19683 j (by decide +kernel))

theorem split (j : ℕ) :
    Q P (b9 j) ↔ (Q P (b j) ↔ (Q P (a j) ↔ Q P (c j))) := by
  rw [nine inv,one inv,two inv,three inv]
  unfold Near
  rw [show 1+(48339+59049*j)=48340+59049*j by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega]
  tauto

omit inv in
theorem bounds (j : ℕ) :
    0<c j ∧ c j<a j ∧ a j<b j ∧ 12*b j=b9 j+2 ∧ 6*(a j+b j+c j)<b9 j ∧
    ¬Bottom (a j) ∧ ¬Bottom (b j) ∧ ¬Bottom (c j) := by
  unfold a b c b9 Bottom;omega

theorem failure {j : ℕ} (bad : ¬Q P (b9 j)) :
    ∃ n, (n=a j ∨ n=b j ∨ n=c j) ∧ 0<n ∧ 12*n≤b9 j+2 ∧ ¬Q P n := by
  obtain ⟨l,p,q,h,_⟩ := bounds j
  by_cases hb : Q P (b j)
  · by_cases ha : Q P (a j)
    · exact ⟨c j,by simp,by omega,by omega,
        fun hc => bad ((split inv j).mpr (iff_of_true hb (iff_of_true ha hc)))⟩
    exact ⟨a j,by simp,by omega,by omega,ha⟩
  exact ⟨b j,by simp,by omega,by omega,hb⟩

theorem short {j : ℕ} (paid : Paid P (b9 j)) (trit : j%9=0) :
    Q P (b9 j) ↔ Q P (b j) := by
  have h := paid (53650+65536*j) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(53650+65536*j)-1=482849+2^16*9*j by omega,
      show 65536=2^16*1 by decide,
      nf inv 16 53650 1 199 243 j (by decide +kernel),
      nf inv 16 482849 9 48340 59049 j (by decide +kernel)] at h
  rw [nine inv,two inv]
  unfold Near X
  rw [show 1+(48339+59049*j)=48340+59049*j by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega, h]

theorem single (j : ℕ) : Q P (b9 j) ↔ Q P (42969+52488*j) := by
  rw [nine inv]
  unfold Near Q
  rw [show 9*(42969+52488*j)-1=386720+2^3*59049*j by omega,
     show 52488=2^3*6561 by decide,
     nf inv 3 42969 6561 48341 59049 j (by decide +kernel),
     nf inv 3 386720 59049 48340 59049 j (by decide +kernel),
     show 1+(48339+59049*j)=48340+59049*j by omega,
     show 2+(48339+59049*j)=48341+59049*j by omega]
  exact iff_comm
end CollatzConjecture.B09ThreeSmaller
