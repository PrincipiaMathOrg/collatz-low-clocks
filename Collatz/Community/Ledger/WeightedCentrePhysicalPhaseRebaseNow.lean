import Collatz.Community.Ledger.WeightedCentreWholePhaseUnitDigitNow
import Collatz.Community.Ledger.WeightedCentreUnitPhaseBlockNow

namespace CollatzConjecture.WeightedCentrePhysicalPhaseRebaseNow
open Function TriplingNineStackedThree
open WeightedCentreGradeDigitLiftNow WeightedCentreWholePhaseUnitDigitNow
open WeightedCentreUnitPhaseBlockNow
set_option maxHeartbeats 5000000

/-- A balanced actual inverse suffix on an entire physical phase.
The targets can be B and 9B-1 or any fixed actual target functions.
The two coefficients agree, so their signed residual is constant.
The phase q has denominator 3^(q+2); a live child is separate data. -/
structure Phase (q J : ℕ) (f g : ℕ → ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  w : ℕ
  c : ℕ
  d : ℕ
  wunit : w%3≠0
  affineX : ∀ v, 3^(q+2)*x v+c=w*(2:ℕ)^(66*3^q*v)
  affineY : ∀ v, 3^(q+2)*y v+d=w*(2:ℕ)^(66*3^q*v)
  positiveX : ∀ v, 0<x v
  positiveY : ∀ v, 0<y v
  contactX : ∀ v, shortcutStep^[J] (x v)=f v
  contactY : ∀ v, shortcutStep^[J] (y v)=g v
  countX : ∀ v, shortcutOddCount J (x v)=q+2
  countY : ∀ v, shortcutOddCount J (y v)=q+4

def Live {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g) (r : ℕ) : Prop :=
  P.x r%3≠0 ∧ P.y r%3≠0

theorem residual_constant {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (u v : ℕ) : (P.x u:ℤ)-P.y u=(P.x v:ℤ)-P.y v := by
  have h1 : (3:ℤ)^(q+2)*P.x u+P.c=(P.w:ℤ)*(2:ℤ)^(66*3^q*u) := by exact_mod_cast P.affineX u
  have h2 : (3:ℤ)^(q+2)*P.y u+P.d=(P.w:ℤ)*(2:ℤ)^(66*3^q*u) := by exact_mod_cast P.affineY u
  have h3 : (3:ℤ)^(q+2)*P.x v+P.c=(P.w:ℤ)*(2:ℤ)^(66*3^q*v) := by exact_mod_cast P.affineX v
  have h4 : (3:ℤ)^(q+2)*P.y v+P.d=(P.w:ℤ)*(2:ℤ)^(66*3^q*v) := by exact_mod_cast P.affineY v
  have hP : (3:ℤ)^(q+2)≠0 := by positivity
  apply mul_left_cancel₀ hP
  linear_combination h1-h2-h3+h4

theorem rebase_affine (q K w c x X ix r u : ℕ)
    (hx : 3^(q+2)*x+c=w*(2:ℕ)^(66*3^q*(r+3*u)))
    (hb : 3*X+2^(K-ix)=2^K*x) :
    3^((q+1)+2)*X+(3^(q+2)*2^(K-ix)+2^K*c)=
      (2^K*w*(2:ℕ)^(66*3^q*r))*(2:ℕ)^(66*3^(q+1)*u) := by
  have h := affine_update q K w c x X ix ((2:ℕ)^(66*3^q*(r+3*u))) hx hb
  rw [show q+1+2=q+3 by omega]
  rw [h,pow_succ (3:ℕ) q]
  rw [show 66*3^q*(r+3*u)=66*3^q*r+66*(3^q*3)*u by ring,pow_add]
  ring

/-- True rebase of one selected lookahead block, at any common clock.
The selected indices are legal on the whole old live child, while
the unit-output and digit data come from the selected next child.
Exact chosen output functions and distinctness are retained. -/
theorem extend_with {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (r l K ix iy : ℕ) (hr : Live P r) (dgt : Fin 3)
    (hi : 0 < ix) (hiK : ix ≤ K) (hj : 0 < iy) (hjK : iy ≤ K)
    (hw : ∀ v : ℕ, ∃ X Y : ℕ,
        0 < X ∧ 0 < Y ∧ X%3≠0 ∧ Y%3≠0 ∧
        shortcutStep^[K] X=P.x (r+3*l+9*v) ∧ shortcutStep^[K] Y=P.y (r+3*l+9*v) ∧
        3*X+2^(K-ix)=2^K*P.x (r+3*l+9*v) ∧
        3*Y+2^(K-iy)=2^K*P.y (r+3*l+9*v) ∧
        X%3=(Y+dgt.val)%3 ∧
        (P.x (r+3*l+9*v)≠P.y (r+3*l+9*v) → X≠Y)) :
    ∃ Q : Phase (q+1) (J+K) (fun u=>f (r+3*u)) (fun u=>g (r+3*u)),
      Live Q l ∧ (∀ v, Q.x (l+3*v)%3=(Q.y (l+3*v)+dgt.val)%3) ∧
      Q.x=(fun u=>out K ix (P.x (r+3*u))) ∧
      Q.y=(fun u=>out K iy (P.y (r+3*u))) ∧
      (∀ u, P.x (r+3*u)≠P.y (r+3*u) → Q.x u≠Q.y u) := by
  let j := r+3*l
  have periodX (u : ℕ) : P.x (r+3*u)%3=P.x r%3 := by
    simpa only [Nat.ModEq, pow_one] using quotient_period q 1 P.w P.c P.x P.affineX r u
  have periodY (u : ℕ) : P.y (r+3*u)%3=P.y r%3 := by
    simpa only [Nat.ModEq, pow_one] using quotient_period q 1 P.w P.d P.y P.affineY r u
  obtain ⟨X0,Y0,_,_,_,_,_,_,hbX,hbY,_,_⟩ := hw 0
  have hBX0 : (2^ix*P.x j)%3=1 := by
    apply index_residue K ix _ X0 hiK
    simpa only [mul_zero,add_zero] using hbX
  have hBY0 : (2^iy*P.y j)%3=1 := by
    apply index_residue K iy _ Y0 hjK
    simpa only [mul_zero,add_zero] using hbY
  let X := fun u => out K ix (P.x (r+3*u))
  let Y := fun u => out K iy (P.y (r+3*u))
  have hx (u : ℕ) : 0<X u ∧ shortcutStep^[K] (X u)=P.x (r+3*u) ∧
      3*X u+2^(K-ix)=2^K*P.x (r+3*u) :=
    whole_mod_three K ix _ _ hi hiK (P.positiveX _) ((periodX u).trans (periodX l).symm) hBX0
  have hy (u : ℕ) : 0<Y u ∧ shortcutStep^[K] (Y u)=P.y (r+3*u) ∧
      3*Y u+2^(K-iy)=2^K*P.y (r+3*u) :=
    whole_mod_three K iy _ _ hj hjK (P.positiveY _) ((periodY u).trans (periodY l).symm) hBY0
  let W := 2^K*P.w*(2:ℕ)^(66*3^q*r)
  have hW : W%3≠0 := by
    dsimp [W]
    rw [show 2^K*P.w*(2:ℕ)^(66*3^q*r)=2^(K+66*3^q*r)*P.w by rw [pow_add];ring]
    exact WeightedCentreCommonUnitPrefixNow.even_pad_unit _ _ P.wunit
  let Q : Phase (q+1) (J+K) (fun u=>f (r+3*u)) (fun u=>g (r+3*u)) :=
    { x:=X, y:=Y, w:=W,
      c:=3^(q+2)*2^(K-ix)+2^K*P.c,
      d:=3^(q+2)*2^(K-iy)+2^K*P.d,
      wunit:=hW,
      affineX:=fun u=>rebase_affine q K P.w P.c _ _ ix r u (P.affineX _) (hx u).2.2,
      affineY:=fun u=>rebase_affine q K P.w P.d _ _ iy r u (P.affineY _) (hy u).2.2,
      positiveX:=fun u=>(hx u).1,
      positiveY:=fun u=>(hy u).1,
      contactX:=by
        intro u
        rw [iterate_add_apply,(hx u).2.1,P.contactX],
      contactY:=by
        intro u
        rw [iterate_add_apply,(hy u).2.1,P.contactY],
      countX:=by
        intro u
        rw [Nat.add_comm J K,shortcutOddCount_iterate_add,(hx u).2.1,P.countX]
        have hh := whole_mod_three_count K ix (P.x (r+3*u)) (P.x j)
          hi hiK (P.positiveX _) ((periodX u).trans (periodX l).symm) hBX0
        change shortcutOddCount K (X u)=1 at hh
        omega,
      countY:=by
        intro u
        rw [Nat.add_comm J K,shortcutOddCount_iterate_add,(hy u).2.1,P.countY]
        have hh := whole_mod_three_count K iy (P.y (r+3*u)) (P.y j)
          hj hjK (P.positiveY _) ((periodY u).trans (periodY l).symm) hBY0
        change shortcutOddCount K (Y u)=1 at hh
        omega }
  have look (v : ℕ) : X (l+3*v)%3≠0 ∧ Y (l+3*v)%3≠0 ∧
      X (l+3*v)%3=(Y (l+3*v)+dgt.val)%3 := by
    obtain ⟨A,B,_,_,hAu,hBu,_,_,hAb,hBb,hDigit,_⟩ := hw v
    have ex : r+3*(l+3*v)=j+9*v := by dsimp [j];ring
    have hEqX := (hx (l+3*v)).2.2
    have hEqY := (hy (l+3*v)).2.2
    rw [ex] at hEqX hEqY
    dsimp only [j] at hEqX hEqY
    have eX : X (l+3*v)=A := by omega
    have eY : Y (l+3*v)=B := by omega
    rw [eX,eY]
    exact ⟨hAu,hBu,hDigit⟩
  refine ⟨Q,?_,fun v=>(look v).2.2,rfl,rfl,?_⟩
  · change X l%3≠0 ∧ Y l%3≠0
    simpa only [mul_zero,add_zero] using And.intro (look 0).1 (look 0).2.1
  · intro u hn eq
    apply hn
    have ex : X u=Y u := eq
    rw [←(hx u).2.1,ex,(hy u).2.1]


/-- At common clock six all requested ternary residual digits are
available on every chosen lookahead child. -/
theorem extend {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (r l : ℕ) (hr : Live P r) (dgt : Fin 3) :
    ∃ Q : Phase (q+1) (J+6) (fun u=>f (r+3*u)) (fun u=>g (r+3*u)),
      Live Q l ∧ ∀ v, Q.x (l+3*v)%3=(Q.y (l+3*v)+dgt.val)%3 := by
  let j := r+3*l
  have periodX : P.x j%3=P.x r%3 := by
    simpa only [Nat.ModEq, j,pow_one] using quotient_period q 1 P.w P.c P.x P.affineX r l
  have periodY : P.y j%3=P.y r%3 := by
    simpa only [Nat.ModEq, j,pow_one] using quotient_period q 1 P.w P.d P.y P.affineY r l
  have hxu : P.x j%3≠0 := by rw [periodX];exact hr.1
  have hyu : P.y j%3≠0 := by rw [periodY];exact hr.2
  obtain ⟨ix,iy,hi,hi6,hj,hj6,hw⟩ :=
    whole_digit q P.w P.w P.c P.d j P.x P.y P.affineX P.affineY hxu hyu dgt
  obtain ⟨Q,hQ,hd,_,_,_⟩ := extend_with P r l 6 ix iy hr dgt hi hi6 hj hj6 hw
  exact ⟨Q,hQ,hd⟩

#print axioms residual_constant
#print axioms rebase_affine
#print axioms extend_with
#print axioms extend
end CollatzConjecture.WeightedCentrePhysicalPhaseRebaseNow
