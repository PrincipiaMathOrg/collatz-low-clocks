import Collatz.Community.Ledger.WeightedCentreNegativeCyclePumpNow

namespace CollatzConjecture.WeightedCentreNegativeCycleElevenNow
open Function
open WeightedCentrePhysicalPhaseRebaseNow WeightedCentreGradeDigitLiftNow
open WeightedCentreCompatibleSeedPhaseNow
open PreparedDebtConstructiveNow (S)
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

/-- Two positions -37 and -34 on the signed eleven-cycle give
literal positive eleven-tick words, each with seven odd inputs. -/
theorem lap (z : ℕ) :
    shortcutStep^[11] (2048*z+2011)=2187*z+2150 ∧
    shortcutOddCount 11 (2048*z+2011)=7 ∧
    shortcutStep^[11] (2048*z+2014)=2187*z+2153 ∧
    shortcutOddCount 11 (2048*z+2014)=7 := by
  let l : List Bool := [true,true,false,true,true,true,false,false,false,true,true]
  let u : List Bool := [false,true,true,true,true,false,true,true,true,false,false]
  have hl : 3^l.count true*(2048*z+2011)+S l=2^l.length*(2187*z+2150) := by
    change 2187*(2048*z+2011)+5143=2048*(2187*z+2150)
    omega
  have hu : 3^u.count true*(2048*z+2014)+S u=2^u.length*(2187*z+2153) := by
    change 2187*(2048*z+2014)+4726=2048*(2187*z+2153)
    omega
  exact ⟨shortcutIterate_of_prescribedWord hl,prescribed_count hl,
    shortcutIterate_of_prescribedWord hu,prescribed_count hu⟩

theorem lap_affine (q w c x X b r v : ℕ)
    (hx : 3^(q+2)*x+c=w*(2:ℕ)^(66*3^q*(r+2187*v)))
    (hb : 2187*X+b=2048*x) :
    3^((q+7)+2)*X+(2048*c+3^(q+2)*b)=
      (2048*w*(2:ℕ)^(66*3^q*r))*(2:ℕ)^(66*3^(q+7)*v) := by
  calc
    _ = 2048*(3^(q+2)*x+c) := by
      rw [show (q+7)+2=(q+2)+7 by omega,pow_add (3:ℕ) (q+2) 7]
      norm_num
      calc
        _ = 3^(q+2)*(2187*X+b)+2048*c := by ring
        _ = _ := by rw [hb];ring
    _ = _ := by
      rw [hx,show 66*3^q*(r+2187*v)=66*3^q*r+66*3^(q+7)*v by
        rw [pow_add (3:ℕ) q 7];norm_num;ring,pow_add]
      ring

/-- A second physical residual-preserving pump, on a whole
seven-digit refinement. Exact contact, count and rebase data. -/
theorem pump {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hD : ∀ v, P.y v=P.x v+3) :
    ∃ r : ℕ, r<2187 ∧
      (∀ v, (P.x (r+2187*v)+37)%2187=0) ∧
      ∃ Q : Phase (q+7) (J+11) (fun v=>f (r+2187*v)) (fun v=>g (r+2187*v)),
      (∀ v, Q.y v=Q.x v+3) ∧
      (∀ v, 2187*(Q.x v+37)=2048*(P.x (r+2187*v)+37)) := by
  obtain ⟨r,hr,hres⟩ := quotient_lift q 7 P.w P.c P.x P.wunit P.affineX 2150
  have hm (v : ℕ) : P.x (r+2187*v)%2187=2150 := by
    have h:=hres v
    change P.x (r+2187*v)%2187=2150 at h
    exact h
  let z := fun v=>P.x (r+2187*v)/2187
  have hz (v : ℕ) : P.x (r+2187*v)=2187*z v+2150 := by
    have h:=Nat.mod_add_div (P.x (r+2187*v)) 2187
    rw [hm] at h
    dsimp only [z]
    omega
  have hy (v : ℕ) : P.y (r+2187*v)=2187*z v+2153 := by rw [hD,hz]
  let X := fun v=>2048*z v+2011
  let Y := fun v=>2048*z v+2014
  have bx (v : ℕ) : 2187*X v+5143=2048*P.x (r+2187*v) := by rw [hz];dsimp [X];omega
  have byy (v : ℕ) : 2187*Y v+4726=2048*P.y (r+2187*v) := by rw [hy];dsimp [Y];omega
  have hitX (v : ℕ) : shortcutStep^[11] (X v)=P.x (r+2187*v) := by
    rw [hz];exact (lap (z v)).1
  have hitY (v : ℕ) : shortcutStep^[11] (Y v)=P.y (r+2187*v) := by
    rw [hy];exact (lap (z v)).2.2.1
  let W := 2048*P.w*(2:ℕ)^(66*3^q*r)
  have hW : W%3≠0 := by
    dsimp [W]
    rw [show 2048*P.w*(2:ℕ)^(66*3^q*r)=2^(11+66*3^q*r)*P.w by
      rw [pow_add];norm_num;ring]
    exact WeightedCentreCommonUnitPrefixNow.even_pad_unit _ _ P.wunit
  let Q : Phase (q+7) (J+11) (fun v=>f (r+2187*v)) (fun v=>g (r+2187*v)) :=
    { x:=X,y:=Y,w:=W,c:=2048*P.c+3^(q+2)*5143,d:=2048*P.d+3^(q+2)*4726,
      wunit:=hW,
      affineX:=fun v=>lap_affine q P.w P.c _ _ 5143 r v (P.affineX _) (bx v),
      affineY:=fun v=>lap_affine q P.w P.d _ _ 4726 r v (P.affineY _) (byy v),
      positiveX:=by intro v;dsimp [X];omega,
      positiveY:=by intro v;dsimp [Y];omega,
      contactX:=by intro v;rw [iterate_add_apply,hitX,P.contactX],
      contactY:=by intro v;rw [iterate_add_apply,hitY,P.contactY],
      countX:=by
        intro v
        rw [Nat.add_comm J 11,shortcutOddCount_iterate_add,hitX,P.countX]
        have hc : shortcutOddCount 11 (X v)=7 := (lap (z v)).2.1
        omega,
      countY:=by
        intro v
        rw [Nat.add_comm J 11,shortcutOddCount_iterate_add,hitY,P.countY]
        have hc : shortcutOddCount 11 (Y v)=7 := (lap (z v)).2.2.2
        omega }
  refine ⟨r,by simpa only [show (3:ℕ)^7=2187 by decide] using hr,?_,Q,?_,?_⟩
  · intro v
    rw [hz]
    omega
  · intro v
    change Y v=X v+3
    dsimp [X,Y]
  · intro v
    change 2187*(X v+37)=2048*(P.x (r+2187*v)+37)
    calc
      _ = (2187*X v+5143)+75776 := by ring
      _ = 2048*P.x (r+2187*v)+75776 := by rw [bx v]
      _ = _ := by ring

/-- The long-cycle child is disjoint from two consecutive
short-cycle laps, already on the old phase quotient. -/
theorem disjoint (x : ℕ) (h : (x+37)%2187=0) : (x+10)%81=54 := by
  omega

#print axioms lap
#print axioms lap_affine
#print axioms pump
#print axioms disjoint
end CollatzConjecture.WeightedCentreNegativeCycleElevenNow
