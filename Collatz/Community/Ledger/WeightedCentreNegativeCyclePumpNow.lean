import Collatz.Community.Ledger.WeightedCentreCompatibleSeedPhaseNow

namespace CollatzConjecture.WeightedCentreNegativeCyclePumpNow
open Function
open WeightedCentrePhysicalPhaseRebaseNow WeightedCentreGradeDigitLiftNow
open WeightedCentreCompatibleSeedPhaseNow
open PreparedDebtConstructiveNow (S)
set_option maxHeartbeats 6000000

/-- The negative cycle -10,-5,-7 is used as two affine templates,
not as a natural orbit. Both positive inputs follow literal three-tick
words with two odd ticks. -/
theorem lap (z : ℕ) :
    shortcutStep^[3] (8*z+6)=9*z+8 ∧
    shortcutOddCount 3 (8*z+6)=2 ∧
    shortcutStep^[3] (8*z+9)=9*z+11 ∧
    shortcutOddCount 3 (8*z+9)=2 := by
  let l : List Bool := [false,true,true]
  let u : List Bool := [true,false,true]
  have hl : 3^l.count true*(8*z+6)+S l=2^l.length*(9*z+8) := by
    change 9*(8*z+6)+10=8*(9*z+8)
    omega
  have hu : 3^u.count true*(8*z+9)+S u=2^u.length*(9*z+11) := by
    change 9*(8*z+9)+7=8*(9*z+11)
    omega
  exact ⟨shortcutIterate_of_prescribedWord hl,prescribed_count hl,
    shortcutIterate_of_prescribedWord hu,prescribed_count hu⟩

/-- A true two-digit physical rebase for the cycle pump. -/
theorem lap_affine (q w c x X b r v : ℕ)
    (hx : 3^(q+2)*x+c=w*(2:ℕ)^(66*3^q*(r+9*v)))
    (hb : 9*X+b=8*x) :
    3^((q+2)+2)*X+(8*c+3^(q+2)*b)=
      (8*w*(2:ℕ)^(66*3^q*r))*(2:ℕ)^(66*3^(q+2)*v) := by
  calc
    _ = 8*(3^(q+2)*x+c) := by
      rw [pow_add (3:ℕ) (q+2) 2]
      norm_num
      calc
        _ = 3^(q+2)*(9*X+b)+8*c := by ring
        _ = _ := by rw [hb];ring
    _ = _ := by
      rw [hx,show 66*3^q*(r+9*v)=66*3^q*r+66*3^(q+2)*v by
        rw [pow_add (3:ℕ) q 2];norm_num;ring,pow_add]
      ring

/-- Each lap retains the exact signed residual -3 and reduces the
leading physical cash slope by 8/9. The entire new phase, not only
one sample, has the two positive literal contacts and odd counts. -/
theorem pump {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hD : ∀ v, P.y v=P.x v+3) :
    ∃ r : ℕ, r<9 ∧
      (∀ v, P.x (r+9*v)%3=2 ∧ P.y (r+9*v)%3=2) ∧
      ∃ Q : Phase (q+2) (J+3) (fun v=>f (r+9*v)) (fun v=>g (r+9*v)),
      (∀ v, Q.y v=Q.x v+3) ∧
      (∀ v, 9*(Q.x v+10)=8*(P.x (r+9*v)+10)) := by
  obtain ⟨r,hr,hres⟩ := quotient_lift q 2 P.w P.c P.x P.wunit P.affineX 8
  have hm (v : ℕ) : P.x (r+9*v)%9=8 := by
    have h:=hres v
    change P.x (r+9*v)%9=8 at h
    exact h
  let z := fun v=>P.x (r+9*v)/9
  have hz (v : ℕ) : P.x (r+9*v)=9*z v+8 := by
    have h:=Nat.mod_add_div (P.x (r+9*v)) 9
    rw [hm] at h
    dsimp only [z]
    omega
  have hy (v : ℕ) : P.y (r+9*v)=9*z v+11 := by
    rw [hD,hz]
  let X := fun v=>8*z v+6
  let Y := fun v=>8*z v+9
  have bx (v : ℕ) : 9*X v+10=8*P.x (r+9*v) := by rw [hz];dsimp [X];omega
  have byy (v : ℕ) : 9*Y v+7=8*P.y (r+9*v) := by rw [hy];dsimp [Y];omega
  have hitX (v : ℕ) : shortcutStep^[3] (X v)=P.x (r+9*v) := by
    rw [hz];exact (lap (z v)).1
  have hitY (v : ℕ) : shortcutStep^[3] (Y v)=P.y (r+9*v) := by
    rw [hy];exact (lap (z v)).2.2.1
  let W := 8*P.w*(2:ℕ)^(66*3^q*r)
  have hW : W%3≠0 := by
    dsimp [W]
    rw [show 8*P.w*(2:ℕ)^(66*3^q*r)=2^(3+66*3^q*r)*P.w by
      rw [pow_add];norm_num;ring]
    exact WeightedCentreCommonUnitPrefixNow.even_pad_unit _ _ P.wunit
  let Q : Phase (q+2) (J+3) (fun v=>f (r+9*v)) (fun v=>g (r+9*v)) :=
    { x:=X,y:=Y,w:=W,c:=8*P.c+3^(q+2)*10,d:=8*P.d+3^(q+2)*7,
      wunit:=hW,
      affineX:=fun v=>lap_affine q P.w P.c _ _ 10 r v (P.affineX _) (bx v),
      affineY:=fun v=>lap_affine q P.w P.d _ _ 7 r v (P.affineY _) (byy v),
      positiveX:=by intro v;dsimp [X];omega,
      positiveY:=by intro v;dsimp [Y];omega,
      contactX:=by intro v;rw [iterate_add_apply,hitX,P.contactX],
      contactY:=by intro v;rw [iterate_add_apply,hitY,P.contactY],
      countX:=by
        intro v
        rw [Nat.add_comm J 3,shortcutOddCount_iterate_add,hitX,P.countX]
        have hc : shortcutOddCount 3 (X v)=2 := (lap (z v)).2.1
        omega,
      countY:=by
        intro v
        rw [Nat.add_comm J 3,shortcutOddCount_iterate_add,hitY,P.countY]
        have hc : shortcutOddCount 3 (Y v)=2 := (lap (z v)).2.2.2
        omega }
  refine ⟨r,by simpa only [show (3:ℕ)^2=9 by decide] using hr,?_,Q,?_,?_⟩
  · intro v
    rw [hz,hy]
    omega
  · intro v
    change Y v=X v+3
    dsimp [X,Y]
  · intro v
    change 9*(X v+10)=8*(P.x (r+9*v)+10)
    have h:=bx v
    omega

#print axioms lap
#print axioms pump
end CollatzConjecture.WeightedCentreNegativeCyclePumpNow
