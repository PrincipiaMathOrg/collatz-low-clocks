import Collatz.Community.Ledger.B09ShiftCenter
import Collatz.Community.Ledger.TriplingClockTwoNine

/-! Direct comparison identities on the two shifts. The plus proof uses exactly
two Bottom indices and one 46 mod 144. The minus proof needs just one 568 mod 576.
The rank and Below are definitionally the B09M9 definitions of C9. -/
namespace CollatzConjecture.B09ShiftRank
open B09ShiftCenter B09BottomDescent B09NestedFork AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 1800000

def rank (x : ℕ) := if (∀ c ∈ TriplingClockTwoNine.marks, x % c.1 ≠ c.2) then x else 152*x
def Below (P : ℕ → Prop) (H : ℕ) := ∀ x, 0<x → x%9=1 → rank x < rank H → Q P x
def a (i : ℕ) := 37513078219+293534171136*i
def b (i : ℕ) := 23738744818+185752092672*i
def c (i : ℕ) := 7129664830+55788550416*i
def d (i : ℕ) := 588169755640+626913312768*i

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
private theorem markList : TriplingClockTwoNine.marks =
    [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280)] := rfl

private theorem useRank {x H : ℕ} (ih : Below P H) (pos : 0<x) (lt : x<H)
    (r : x%144=91 ∨ x%288=82 ∨ x%144=46 ∨ x%576=568) : Q P x := by
  have e : ∀ t ∈ TriplingClockTwoNine.marks, x % t.1 ≠ t.2 := by
    simp only [markList,List.mem_cons,List.not_mem_nil,or_false]
    intro t h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  apply ih x pos (by omega)
  unfold rank
  rw [ite_eq_left e]
  split <;> omega

include inv
private theorem row (k z p i : ℕ) {s x y : ℕ}
    (e : s=z+2^k*p*i) (hz : 0<z)
    (f : value (nf k z p) i=x) (g : value (nf k (9*z-1) (9*p)) i=y) :
    Q P s ↔ (P x ↔ P y) := by
  change (P s ↔ P (9*s-1)) ↔ _
  rw [e,show 9*(z+2^k*p*i)-1=9*z-1+2^k*(9*p)*i by
    rw [Nat.mul_add, show 9*(2^k*p*i)=2^k*(9*p)*i by ring];omega,
    scale inv k,scale inv k,f,g]

theorem plusExact (i : ℕ) (qa : Q P (a i)) (qb : Q P (b i)) :
    Plus P i ↔ Q P (c i) := by
  have l : P (12031309403+94143178827*i) ↔ P (4010436468+3^22*i+1) :=
    (row inv 27 37513078219 (3^7) i (s:=a i) (by unfold a;omega) (by decide)
      (by rw [show nf 27 37513078219 (3^7)=(12031309403,94143178827) by decide +kernel];rfl)
      (by rw [show nf 27 (9*37513078219-1) (9*3^7)=(4010436469,31381059609) by decide +kernel]
          unfold value;dsimp;omega)).mp qa
  have r : P (9*(4010436468+3^22*i)-1) ↔ P (36093928202+282429536481*i) :=
    (row inv 20 23738744818 (3^11) i (s:=b i) (by unfold b;omega) (by decide)
      (by rw [show nf 20 23738744818 (3^11)=(36093928211,282429536481) by decide +kernel]
          unfold value;dsimp;omega)
      (by rw [show nf 20 (9*23738744818-1) (9*3^11)=(36093928202,282429536481) by decide +kernel];rfl)).mp qb
  have m : Q P (c i) ↔ (P (12031309403+94143178827*i) ↔ P (36093928202+282429536481*i)) :=
    row inv 4 7129664830 (3^20) i (by unfold c;omega) (by decide)
      (by rw [show nf 4 7129664830 (3^20)=(12031309403,94143178827) by decide +kernel];rfl)
      (by rw [show nf 4 (9*7129664830-1) (9*3^20)=(36093928202,282429536481) by decide +kernel];rfl)
  unfold Plus
  dsimp only
  rw [m,l,r]

theorem minusExact (i : ℕ) : Minus P i ↔ Q P (d i) := by
  have m : Q P (d i) ↔ (P (9*(88325083164+3^23*i)-1) ↔ P (88325083164+3^23*i-1)) :=
    row inv 17 588169755640 (3^14) i (by unfold d;omega) (by decide)
      (by rw [show nf 17 588169755640 (3^14)=(794925748475,847288609443) by decide +kernel]
          unfold value;dsimp;omega)
      (by rw [show nf 17 (9*588169755640-1) (9*3^14)=(88325083163,94143178827) by decide +kernel]
          unfold value;dsimp;omega)
  rw [m]
  exact iff_comm

theorem plusOriginal (i : ℕ) (ih : Below P (h (4+32*i))) : Plus P i := by
  apply (plusExact inv i (useRank ih (by unfold a;omega) (by unfold a h b9 j;omega)
    (by unfold a;omega)) (useRank ih (by unfold b;omega) (by unfold b h b9 j;omega)
    (by unfold b;omega))).mpr
  exact useRank ih (by unfold c;omega) (by unfold c h b9 j;omega) (by unfold c;omega)

theorem minusOriginal (i : ℕ) (ih : Below P (h (120+128*i))) : Minus P i :=
  (minusExact inv i).mpr (useRank ih (by unfold d;omega) (by unfold d h b9 j;omega)
    (by unfold d;omega))

def wa (i : ℕ) := 66332107+2^27*3^2*i
def wc (i : ℕ) := 12606958+2^4*3^15*i
def wb (i : ℕ) := 41975794+2^20*3^6*i
def wd (i : ℕ) := 801784+2^17*3^2*i

theorem widePlus (i : ℕ) (qa : Q P (wa i)) (qb : Q P (wb i)) :
    (P (7091415+3^17*i+1) ↔ P (9*(7091415+3^17*i)-1)) ↔ Q P (wc i) := by
  have l : P (21274244+387420489*i) ↔ P (7091415+3^17*i+1) :=
    (row inv 27 66332107 (3^2) i (s:=wa i) (by unfold wa;omega) (by decide)
      (by rw [show nf 27 66332107 (3^2)=(21274244,387420489) by decide +kernel];rfl)
      (by rw [show nf 27 (9*66332107-1) (9*3^2)=(7091416,129140163) by decide +kernel]
          unfold value;dsimp;omega)).mp qa
  have r : P (9*(7091415+3^17*i)-1) ↔ P (63822725+1162261467*i) :=
    (row inv 20 41975794 (3^6) i (s:=wb i) (by unfold wb;omega) (by decide)
      (by rw [show nf 20 41975794 (3^6)=(63822734,1162261467) by decide +kernel]
          unfold value;dsimp;omega)
      (by rw [show nf 20 (9*41975794-1) (9*3^6)=(63822725,1162261467) by decide +kernel];rfl)).mp qb
  have m : Q P (wc i) ↔ (P (21274244+387420489*i) ↔ P (63822725+1162261467*i)) :=
    row inv 4 12606958 (3^15) i (by unfold wc;omega) (by decide)
      (by rw [show nf 4 12606958 (3^15)=(21274244,387420489) by decide +kernel];rfl)
      (by rw [show nf 4 (9*12606958-1) (9*3^15)=(63822725,1162261467) by decide +kernel];rfl)
  rw [m,l,r]

theorem wideMinus (i : ℕ) : (P (120405+3^11*i-1) ↔ P (9*(120405+3^11*i)-1)) ↔ Q P (wd i) := by
  have m : Q P (wd i) ↔ (P (9*(120405+3^11*i)-1) ↔ P (120405+3^11*i-1)) :=
    row inv 17 801784 (3^2) i (by unfold wd;omega) (by decide)
      (by rw [show nf 17 801784 (3^2)=(1083644,1594323) by decide +kernel]
          unfold value;dsimp;omega)
      (by rw [show nf 17 (9*801784-1) (9*3^2)=(120404,177147) by decide +kernel]
          unfold value;dsimp;omega)
  rw [m]
  exact iff_comm


theorem widePlusOriginal {H : ℕ} (i : ℕ) (ih : Below P H)
    (lt : 10*(7091415+3^17*i) ≤ H) :
    P (7091415+3^17*i+1) ↔ P (9*(7091415+3^17*i)-1) := by
  apply (widePlus inv i (useRank ih (by unfold wa;omega) (by unfold wa;omega)
    (by unfold wa;omega)) (useRank ih (by unfold wb;omega) (by unfold wb;omega)
    (by unfold wb;omega))).mpr
  exact useRank ih (by unfold wc;omega) (by unfold wc;omega) (by unfold wc;omega)

theorem wideMinusOriginal {H : ℕ} (i : ℕ) (ih : Below P H)
    (lt : 7*(120405+3^11*i) ≤ H) :
    P (120405+3^11*i-1) ↔ P (9*(120405+3^11*i)-1) :=
  (wideMinus inv i).mpr (useRank ih (by unfold wd;omega) (by unfold wd;omega)
    (by unfold wd;omega))


end CollatzConjecture.B09ShiftRank
