import Collatz.Community.Ledger.B09TwoReturns
import Collatz.Community.Ledger.B09DescentClock

/-! A mixed chain may terminate through a smaller earlier address,
even when the final pair is not known to merge directly. -/
namespace CollatzConjecture.B09ReturnBudget
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

def Pair (P : ℕ → Prop) (g : ℕ) := (P g ↔ P (9*g-1))

/-- The third argument records a guaranteed factor of decrease. -/
inductive Path : ℕ → ℕ → ℕ → Prop
  | nil (g : ℕ) : Path g g 1
  | three (t : ℕ) : Path (1575+2048*t) (187+243*t) 8
  | four (t : ℕ) : Path (98+128*t) (7+9*t) 14
  | five (t : ℕ) : Path (196+256*t) (7+9*t) 28
  | append {g u w k l : ℕ} : Path g u k → Path u w l → Path g w (k*l)

theorem shrink {g w k : ℕ} (h : Path g w k) : k*w ≤ g ∧ (0<g → 0<w) := by
  induction h with
  | nil => simp
  | three | four | five => constructor <;> omega
  | @append g u w k l _ _ a d =>
    rw [Nat.mul_assoc]
    exact ⟨(Nat.mul_le_mul_left k d.1).trans a.1,fun pos => d.2 (a.2 pos)⟩

theorem last {g w k : ℕ} (h : Path g w k) (ne : 1<k) : w%9=7 := by
  induction h with
  | nil => omega
  | three | four | five => omega
  | @append g u w k l p q a d =>
    by_cases el : 1<l
    · exact d el
    have unit : ∀ {x y f : ℕ}, Path x y f → 0<f ∧ (f≤1 → x=y) := by
      intro x y f z
      induction z with
      | nil | three | four | five => constructor <;> omega
      | @append x y z f h _ _ m n =>
        refine ⟨Nat.mul_pos m.1 n.1,fun hl => ?_⟩
        exact (m.2 ((Nat.le_mul_of_pos_right f n.1).trans hl)).trans
          (n.2 ((Nat.le_mul_of_pos_left h m.1).trans hl))
    have el' : l=1 := by have := (unit q).1; omega
    rw [← (unit q).2 el'.le]
    apply a
    simpa [el'] using ne

theorem tail55 {u t s : ℕ} (hu : u%9=7)
    (a : u=196+256*t) (d : 7+9*t=196+256*s) : (7+9*s)%729=493 := by
  have h : (7+9*s)%729=493 ↔ s%81=54 := by omega
  rw [h]
  omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

theorem transport {g w k : ℕ} (path : Path g w k) : Pair P g ↔ Pair P w := by
  unfold Pair
  induction path with
  | nil => rfl
  | three t =>
    rw [show 9*(1575+2048*t)-1=14174+2^11*9*t by omega,
      nf inv 11 14174 9 1682 2187 t (by decide +kernel),
      show 9*(187+243*t)-1=1682+2187*t by omega]
    exact iff_congr (nf inv 11 1575 1 187 243 t (by decide +kernel)) Iff.rfl
  | four t =>
    rw [show 9*(98+128*t)-1=881+2^7*9*t by omega,
      nf inv 7 881 9 62 81 t (by decide +kernel),
      show 9*(7+9*t)-1=62+81*t by omega]
    exact iff_congr (nf inv 7 98 1 7 9 t (by decide +kernel)) Iff.rfl
  | five t =>
    rw [show 9*(196+256*t)-1=1763+2^8*9*t by omega,
      nf inv 8 1763 9 62 81 t (by decide +kernel),
      show 9*(7+9*t)-1=62+81*t by omega]
    exact iff_congr (nf inv 8 196 1 7 9 t (by decide +kernel)) Iff.rfl
  | append _ _ a d => exact a.trans d

theorem cheap {B w : ℕ} (paid : Paid P B) (res : w%729=493) (fee : 7*w<B) :
    Pair P w := by
  obtain ⟨t,ht⟩ : ∃ t, w=493+729*t := ⟨w/729,by omega⟩
  subst w
  have h := paid (3115+4608*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(3115+4608*t)-1=28034+2^9*81*t by omega,
      show 3115+4608*t=3115+2^9*9*t by omega,
      nf inv 9 3115 9 493 729 t (by decide +kernel),
      nf inv 9 28034 81 4436 6561 t (by decide +kernel)] at h
  unfold Pair
  rwa [show 9*(493+729*t)-1=4436+6561*t by omega]

omit inv in
private theorem size {j b q k w g a : ℕ} (scale : 48341+59049*j=2^b*q)
    (run : 3^(b+1)*q+1=8*g) (path : Path g w k) (fee : a*3^b ≤ k*2^b) :
    2*a*w ≤ 48341+59049*j := by
  have h := (shrink path).1
  rw [pow_succ,show 3^b*3*q=3*(3^b*q) by ring] at run
  have gp : 2*g ≤ 3^b*q := by omega
  have pp : ∀ {x y f : ℕ}, Path x y f → 0<f := by
    intro x y f z
    induction z with
    | nil | three | four | five => decide
    | append _ _ m n => exact Nat.mul_pos m n
  apply Nat.le_of_mul_le_mul_left _ (pp path)
  calc
    _ = a*(2*(k*w)) := by ring
    _ ≤ a*(2*g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ ≤ a*(3^b*q) := Nat.mul_le_mul_left _ gp
    _ = a*3^b*q := by ring
    _ ≤ k*2^b*q := Nat.mul_le_mul_right q fee
    _ = _ := by rw [scale]; ring

theorem close {j b q g w k : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (path : Path g w k)
    (test : (w%729=493 ∧ 3^b ≤ k*2^b) ∨ 2048*3^b ≤ k*2^b) : Q P (b9 j) := by
  have good : Pair P w := by
    rcases test with h|h
    · have z := size (a:=1) scale run path (by simpa using h.2)
      exact cheap inv paid h.1 (by unfold b9;omega)
    · have z := size scale run path h
      have wp := (shrink path).2 (by omega)
      unfold Pair
      exact (interval inv paid wp (by unfold b9;omega)).trans
        (interval inv paid (by omega) (by unfold b9;omega)).symm
  have pair := (transport inv path).mpr good
  rw [pow_succ,show 3^b*3*q=3*(3^b*q) by ring] at run
  obtain ⟨v,eq,odd⟩ : ∃ v, 3^b*q=4*v+1 ∧ v%2=1 := by
    refine ⟨3^b*q/4, ?_, ?_⟩ <;> omega
  apply (two inv paid scale eq).mpr
  unfold N
  rw [odd_label inv (x:=v) (y:=g) odd (by omega),
      odd_label inv (x:=9*v+2) (y:=9*g-1) (by omega) (by omega)]
  exact pair

#print axioms close
end CollatzConjecture.B09ReturnBudget
