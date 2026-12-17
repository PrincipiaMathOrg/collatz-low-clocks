import Collatz.Community.Ledger.MixedLateCrossing
namespace CollatzConjecture.PureExitWord
open Function

structure Word where
  len : ℕ
  slope : ℕ
  offset : ℕ
  deriving DecidableEq

def Good (w : Word) := Nat.Coprime 2 w.slope ∧ ∀ x y : ℕ,
  w.slope*x+w.offset=2^w.len*y → shortcutStep^[w.len] x=y

def bit (odd : Bool) : Word := if odd then ⟨1,3,1⟩ else ⟨1,1,0⟩
theorem good_bit (odd : Bool) : Good (bit odd) := by
  cases odd <;> constructor
  · decide
  · intro x y h;change 1*x+0=2*y at h;change shortcutStep x=y
    simp only [shortcutStep,Nat.even_iff];split <;> omega
  · decide
  · intro x y h;change 3*x+1=2*y at h;change shortcutStep x=y
    simp only [shortcutStep,Nat.even_iff];split <;> omega

def join (l r : Word) : Word :=
  ⟨l.len+r.len,r.slope*l.slope,r.slope*l.offset+2^l.len*r.offset⟩

theorem good_join {l r : Word} (L : Good l) (R : Good r) : Good (join l r) := by
  constructor
  · exact R.1.mul_right L.1
  intro x y eq
  change r.slope*l.slope*x+(r.slope*l.offset+2^l.len*r.offset)=2^(l.len+r.len)*y at eq
  let n:=l.slope*x+l.offset
  have align : r.slope*n+2^l.len*r.offset=2^l.len*(2^r.len*y) := by
    unfold n;rw [←Nat.mul_assoc,←pow_add];convert eq using 1 <;> ring
  have div : 2^l.len ∣ r.slope*n := (Nat.dvd_add_iff_left (dvd_mul_right ..)).mpr (align ▸ dvd_mul_right ..)
  have ln:=((R.1.pow_left l.len).dvd_of_dvd_mul_left div)
  obtain ⟨z,ez⟩:=ln
  have e1 : shortcutStep^[l.len] x=z := L.2 x z ez
  have e2 : r.slope*z+r.offset=2^r.len*y := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos l.len)
    rw [Nat.mul_add,←mul_assoc, Nat.mul_comm (2^l.len) r.slope,mul_assoc,←ez];exact align
  change shortcutStep^[l.len+r.len] x=y
  rw [Nat.add_comm,iterate_add_apply,e1];exact R.2 z y e2

def word8 (code : ℕ) : Word :=
  let b (i : ℕ) := bit (code.testBit i)
  join (join (join (b 0) (b 1)) (join (b 2) (b 3)))
    (join (join (b 4) (b 5)) (join (b 6) (b 7)))
theorem good8 (c : ℕ) : Good (word8 c) := by
  dsimp only [word8];repeat' first | apply good_join | apply good_bit
#print axioms good_join
end CollatzConjecture.PureExitWord
