import Collatz.Community.Ledger.B09RunRank

namespace CollatzConjecture.B09CenterBridge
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

def left (j : ℕ) := 53650+65536*j
def right (t : ℕ) := 14923+18432*t
def center (j : ℕ) := 199+243*j

omit inv in
theorem price (j : ℕ) : 9*left j + 2 = 2*b9 j ∧ 243*center j=48341+59049*j+16 := by
  unfold center left b9;omega

omit inv in
theorem eligible (j : ℕ) : Bottom (left j) ↔ j%9=0 := by
  unfold Bottom left;omega

omit inv in
theorem second (t : ℕ) : Bottom (right t) ∧ 1024*right t < b9 (51+64*t) := by
  unfold right Bottom b9;omega

theorem one (j : ℕ) : Q P (left j) ↔ (P (center j) ↔ P (48340+59049*j)) := by
  unfold Q left center
  rw [show 9*(53650+65536*j)-1=482849+2^16*9*j by omega]
  exact iff_congr (nf inv 16 53650 1 199 243 j (by decide +kernel))
    (nf inv 16 482849 9 48340 59049 j (by decide +kernel))


def W (j : ℕ) := 48341+59049*j

theorem lower {j : ℕ} (h : P (center j) ↔ P (W j)) : Q P (b9 j) ↔ Q P (left j) := by
  rw [nine inv,one inv,h]
  unfold Near W
  rw [show 48340+59049*j=1+(48339+59049*j) by omega,
      show 48341+59049*j=2+(48339+59049*j) by omega]
  exact iff_comm

theorem finish {j : ℕ} (paid : Paid P (b9 j)) (tri : j%9=0)
    (h : P (center j) ↔ P (W j)) : Q P (b9 j) := by
  rw [lower inv h]
  have := (price j).1
  exact paid (left j) (by unfold left;omega) ((eligible j).mpr tri) (by omega)

theorem at3 (t : ℕ) (paid : Paid P (b9 (3+9*t))) :
    Q P (b9 (3+9*t)) ↔ Q P (left (3+9*t)) := by
  apply lower inv
  have h := paid (1001035+2359296*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(1001035+2359296*t)-1=9009314+2^18*81*t by omega,show 2359296=2^18*9 by decide,
    nf inv 18 1001035 9 928 2187 t (by decide +kernel),
    nf inv 18 9009314 81 225488 531441 t (by decide +kernel)] at h
  have r := h
  unfold center W
  convert r using 2 <;> omega

theorem at8 (t : ℕ) (paid : Paid P (b9 (8+27*t))) :
    Q P (b9 (8+27*t)) ↔ Q P (left (8+27*t)) := by
  apply lower inv
  have h := paid (1541170+4718592*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(1541170+4718592*t)-1=13870529+2^19*81*t by omega,show 4718592=2^19*9 by decide,
    nf inv 19 1541170 9 2143 6561 t (by decide +kernel),
    nf inv 19 13870529 81 520733 1594323 t (by decide +kernel)] at h
  have r := h
  unfold center W
  convert r using 2 <;> omega

theorem at38 (t : ℕ) (paid : Paid P (b9 (38+81*t))) :
    Q P (b9 (38+81*t)) ↔ Q P (left (38+81*t)) := by
  apply lower inv
  have h := paid (4522699+9437184*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(4522699+9437184*t)-1=40704290+2^20*81*t by omega,show 9437184=2^20*9 by decide,
    nf inv 20 4522699 9 9433 19683 t (by decide +kernel),
    nf inv 20 40704290 81 2292203 4782969 t (by decide +kernel)] at h
  have r := h
  unfold center W
  convert r using 2 <;> omega

theorem at80 (t : ℕ) (paid : Paid P (b9 (80+81*t))) :
    Q P (b9 (80+81*t)) ↔ Q P (left (80+81*t)) := by
  apply lower inv
  have h := paid (4708027+4718592*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(4708027+4718592*t)-1=42372242+2^19*81*t by omega,show 4718592=2^19*9 by decide,
    nf inv 19 4708027 9 19639 19683 t (by decide +kernel),
    nf inv 19 42372242 81 4772261 4782969 t (by decide +kernel)] at h
  have r := h
  unfold center W
  convert r using 2 <;> omega

theorem at72 (t : ℕ) (paid : Paid P (b9 (72+729*t))) :
    Q P (b9 (72+729*t)) := by
  apply finish inv paid (by omega)
  have h := paid (15082642+150994944*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(15082642+150994944*t)-1=135743777+2^24*81*t by omega,show 150994944=2^24*9 by decide,
    nf inv 24 15082642 9 17695 177147 t (by decide +kernel),
    nf inv 24 135743777 81 4299869 43046721 t (by decide +kernel)] at h
  have r := h
  unfold center W
  convert r using 2 <;> omega

theorem at144 (t : ℕ) (paid : Paid P (b9 (144+729*t))) :
    Q P (b9 (144+729*t)) := by
  apply finish inv paid (by omega)
  have h := paid (29995723+150994944*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(29995723+150994944*t)-1=269961506+2^24*81*t by omega,show 150994944=2^24*9 by decide,
    nf inv 24 29995723 9 35191 177147 t (by decide +kernel),
    nf inv 24 269961506 81 8551397 43046721 t (by decide +kernel)] at h
  have r := h
  unfold center W
  convert r using 2 <;> omega

theorem at441 (t : ℕ) (paid : Paid P (b9 (441+729*t))) :
    Q P (b9 (441+729*t)) := by
  apply finish inv paid (by omega)
  have h := paid (45756091+75497472*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(45756091+75497472*t)-1=411804818+2^23*81*t by omega,show 75497472=2^23*9 by decide,
    nf inv 23 45756091 9 107362 177147 t (by decide +kernel),
    nf inv 23 411804818 81 26088950 43046721 t (by decide +kernel)] at h
  have r := h
  unfold center W
  convert r using 2 <;> omega

theorem at585 (t : ℕ) (paid : Paid P (b9 (585+729*t))) :
    Q P (b9 (585+729*t)) := by
  apply finish inv paid (by omega)
  have h := paid (60669172+75497472*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(60669172+75497472*t)-1=546022547+2^23*81*t by omega,show 75497472=2^23*9 by decide,
    nf inv 23 60669172 9 1281187 1594323 t (by decide +kernel),
    nf inv 23 546022547 81 34592006 43046721 t (by decide +kernel)] at h
  have g := paid (91003762+113246208*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(91003762+113246208*t)-1=819033857+2^22*243*t by omega,show 113246208=2^22*27 by decide,
    nf inv 22 91003762 27 1281187 1594323 t (by decide +kernel),
    nf inv 22 819033857 243 142354 177147 t (by decide +kernel)] at g
  have r := g.symm.trans h
  unfold center W
  convert r using 2 <;> omega

end CollatzConjecture.B09CenterBridge
