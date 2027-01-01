import Collatz.Community.Ledger.WeightedCentreCommonUnitPrefixNow

namespace CollatzConjecture.WeightedCentrePhysicalUnitDigitNow
open Function TriplingNineStackedThree
open WeightedCentreCommonUnitPrefixNow
set_option maxHeartbeats 5000000

def oddBase (ix x : ℕ) : ℕ := (2^ix*x-1)/3

def outSix (ix x : ℕ) : ℕ := 2^(6-ix)*oddBase ix x

/-- Six abstract unit residues per arm and three requested digits.
This is not a grade or trajectory search. -/
private theorem unit_digit_table :
    ∀ rx ry : Fin 9, rx.val%3≠0 → ry.val%3≠0 → ∀ d : Fin 3,
      ∃ ix iy : Fin 7,
        0 < ix.val ∧ 0 < iy.val ∧
        0 < oddBase ix.val rx.val ∧ 0 < oddBase iy.val ry.val ∧
        oddBase ix.val rx.val%3≠0 ∧ oddBase iy.val ry.val%3≠0 ∧
        3*oddBase ix.val rx.val+1=2^ix.val*rx.val ∧
        3*oddBase iy.val ry.val+1=2^iy.val*ry.val ∧
        outSix ix.val rx.val %3=(outSix iy.val ry.val+d.val)%3 := by
  decide +kernel

/-- Extend a selected one-odd word over the whole unit mod-nine
input phase. Explicitly retain the output phase as well as the
forward iterate and the cleared affine identity. -/
theorem lift_six (ix x r : ℕ) (hx : x%9=r) (hi : 0 < ix) (hi6 : ix≤6)
    (hr : 0 < oddBase ix r) (hu : oddBase ix r%3≠0)
    (hb : 3*oddBase ix r+1=2^ix*r) :
    ∃ X : ℕ, 0<X ∧ X%3≠0 ∧ shortcutStep^[6] X=x ∧
      3*X+2^(6-ix)=2^6*x ∧ X%3=outSix ix r%3 := by
  let u := oddBase ix r+3*(2^ix*(x/9))
  have hdec : x=r+9*(x/9) := by omega
  have hbal : 3*u+1=2^ix*x := by
    dsimp [u]
    calc
      _=(3*oddBase ix r+1)+9*(2^ix*(x/9)) := by ring
      _=2^ix*(r+9*(x/9)) := by rw [hb];ring
      _=_ := by rw [← hdec]
  have hp : 0<u := by dsimp [u]; omega
  have hunit : u%3≠0 := by dsimp [u]; omega
  obtain ⟨hX,hXu,hT,hB⟩ := pad_block ix 6 x u hi hi6 hp hunit hbal
  refine ⟨2^(6-ix)*u,hX,hXu,hT,hB,?_⟩
  have e : 2^(6-ix)*u=outSix ix r+3*(2^(6-ix)*(2^ix*(x/9))) := by
    unfold outSix u
    ring
  rw [e]
  omega

/-- Every next signed ternary digit is achievable at common clock six
on both physical arms, maintaining the actual positive unit outputs.
Choices are constant over entire input mod-nine cylinders. -/
theorem unit_digit (r s : Fin 9) (hr : r.val%3≠0) (hs : s.val%3≠0)
    (d : Fin 3) :
    ∃ ix iy : ℕ, 0 < ix ∧ ix≤6 ∧ 0 < iy ∧ iy≤6 ∧
      ∀ x y : ℕ, x%9=r.val → y%9=s.val →
        ∃ X Y : ℕ, 0<X ∧ 0<Y ∧ X%3≠0 ∧ Y%3≠0 ∧
          shortcutStep^[6] X=x ∧ shortcutStep^[6] Y=y ∧
          3*X+2^(6-ix)=2^6*x ∧ 3*Y+2^(6-iy)=2^6*y ∧
          X%3=(Y+d.val)%3 ∧ (x≠y → X≠Y) := by
  obtain ⟨ix,iy,hi,hj,hpx,hpy,hux,huy,hbx,hby,hd⟩ :=
    unit_digit_table r s hr hs d
  have hi6 : ix.val≤6 := by have := ix.isLt;omega
  have hj6 : iy.val≤6 := by have := iy.isLt;omega
  refine ⟨ix.val,iy.val,hi,hi6,hj,hj6,?_⟩
  intro x y hx hy
  obtain ⟨X,hXp,hXu,hTx,hBX,hXr⟩ := lift_six ix.val x r.val hx hi hi6 hpx hux hbx
  obtain ⟨Y,hYp,hYu,hTy,hBY,hYr⟩ := lift_six iy.val y s.val hy hj hj6 hpy huy hby
  refine ⟨X,Y,hXp,hYp,hXu,hYu,hTx,hTy,hBX,hBY,?_,?_⟩
  · rw [hXr]
    calc
      _=(outSix iy.val s.val+d.val)%3 := hd
      _=((outSix iy.val s.val)%3+d.val)%3 := by omega
      _=(Y+d.val)%3 := by rw [← hYr];omega
  · intro h he
    apply h
    rw [← hTx,he,hTy]

/-- General cleared difference compiler: once the common-word
power congruence holds, all h requested residual digits follow.
The modular choice of exponents is a separate finite arithmetic
lemma; this theorem does not assume it. -/
theorem cleared_digit (h K X Y x y ix iy : ℕ) (R : ℤ)
    (hx : 3*X+2^(K-ix)=2^K*x)
    (hy : 3*Y+2^(K-iy)=2^K*y)
    (hc : (2:ℤ)^K*((x:ℤ)-y)-(2:ℤ)^(K-ix)+(2:ℤ)^(K-iy)
      ≡ 3*R [ZMOD (3:ℤ)^(h+1)]) :
    (X:ℤ)-Y ≡ R [ZMOD (3:ℤ)^h] := by
  have bx : 3*(X:ℤ)+(2:ℤ)^(K-ix)=(2:ℤ)^K*x := by exact_mod_cast hx
  have by' : 3*(Y:ℤ)+(2:ℤ)^(K-iy)=(2:ℤ)^K*y := by exact_mod_cast hy
  have eq : (2:ℤ)^K*((x:ℤ)-y)-(2:ℤ)^(K-ix)+(2:ℤ)^(K-iy)=3*((X:ℤ)-Y) := by
    linear_combination -bx+by'
  rw [eq,pow_succ] at hc
  rw [Int.modEq_iff_dvd] at hc ⊢
  obtain ⟨z,hz⟩ := hc
  exact ⟨z,by nlinarith⟩

#print axioms unit_digit
#print axioms cleared_digit
end CollatzConjecture.WeightedCentrePhysicalUnitDigitNow
