import Collatz.Community.Ledger.WeightedCentreNegativeCyclePumpNow

namespace CollatzConjecture.WeightedCentreNegativeCycleIterNow
open WeightedCentrePhysicalPhaseRebaseNow WeightedCentreNegativeCyclePumpNow
set_option maxHeartbeats 6000000

/-- Iteration of the actual negative-cycle template. The retained
difference is -3, not a formal equality of the two centres.
Each lap consumes two ternary digits and three literal clock ticks. -/
theorem pump_iter {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hD : ∀ v, P.y v=P.x v+3) (n : ℕ) :
    ∃ r : ℕ, r<9^n ∧
      ∃ Q : Phase (q+2*n) (J+3*n) (fun v=>f (r+9^n*v)) (fun v=>g (r+9^n*v)),
      (∀ v, Q.y v=Q.x v+3) ∧
      (∀ v, 9^n*(Q.x v+10)=8^n*(P.x (r+9^n*v)+10)) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,?_⟩
    let R : Phase (q+2*0) (J+3*0) (fun v=>f (0+9^0*v)) (fun v=>g (0+9^0*v)) :=
      { x:=P.x,y:=P.y,w:=P.w,c:=P.c,d:=P.d,wunit:=P.wunit,
        affineX:=P.affineX,affineY:=P.affineY,
        positiveX:=P.positiveX,positiveY:=P.positiveY,
        contactX:=fun v=>by simpa only [pow_zero,one_mul,zero_add,Nat.mul_zero,Nat.add_zero] using P.contactX v,
        contactY:=fun v=>by simpa only [pow_zero,one_mul,zero_add,Nat.mul_zero,Nat.add_zero] using P.contactY v,
        countX:=P.countX,countY:=P.countY }
    refine ⟨R,hD,?_⟩
    intro v
    change 9^0*(P.x v+10)=8^0*(P.x (0+9^0*v)+10)
    simp only [pow_zero,one_mul,zero_add]
  | succ n ih =>
    obtain ⟨r,hr,Q,hQ,hx⟩:=ih
    obtain ⟨s,hs,_,R,hR,hstep⟩:=pump Q hQ
    refine ⟨r+9^n*s, ?_, ?_⟩
    · have hp : 0<9^n := by positivity
      calc
        r+9^n*s < 9^n+9^n*s := Nat.add_lt_add_right hr _
        _ = 9^n*(s+1) := by ring
        _ ≤ 9^n*9 := Nat.mul_le_mul_left _ (by omega)
        _ = 9^(n+1) := (pow_succ (9:ℕ) n).symm
    · have e (v : ℕ) : r+9^n*(s+9*v)=r+9^n*s+9^(n+1)*v := by rw [pow_succ];ring
      let U : Phase (q+2*(n+1)) (J+3*(n+1))
          (fun v=>f (r+9^n*s+9^(n+1)*v)) (fun v=>g (r+9^n*s+9^(n+1)*v)) :=
        { x:=R.x,y:=R.y,w:=R.w,c:=R.c,d:=R.d,wunit:=R.wunit,
          affineX:=R.affineX,affineY:=R.affineY,
          positiveX:=R.positiveX,positiveY:=R.positiveY,
          contactX:=fun v=>by rw [←e];exact R.contactX v,
          contactY:=fun v=>by rw [←e];exact R.contactY v,
          countX:=R.countX,countY:=R.countY }
      refine ⟨U,hR,?_⟩
      intro v
      change 9^(n+1)*(R.x v+10)=8^(n+1)*(P.x (r+9^n*s+9^(n+1)*v)+10)
      rw [←e,pow_succ (9:ℕ) n,pow_succ (8:ℕ) n]
      calc
        (9^n*9)*(R.x v+10) = 9^n*(9*(R.x v+10)) := by ring
        _ = 9^n*(8*(Q.x (s+9*v)+10)) := by rw [hstep]
        _ = 8*(9^n*(Q.x (s+9*v)+10)) := by ring
        _ = 8*(8^n*(P.x (r+9^n*(s+9*v))+10)) := by rw [hx]
        _ = _ := by ring

/-- Elementary unbounded cash gain, avoiding any assumption about
an actual orbit other than the proved paired template. -/
private theorem gain (n : ℕ) : (n+8)*8^n ≤ 8*9^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ (8:ℕ),pow_succ (9:ℕ)]
    calc
      (n+1+8)*(8^n*8) ≤ 9*((n+8)*8^n) := by
        have h : (n+1+8)*8 ≤ 9*(n+8) := by omega
        calc
          _ = ((n+1+8)*8)*8^n := by ring
          _ ≤ (9*(n+8))*8^n := Nat.mul_le_mul_right _ h
          _ = _ := by ring
      _ ≤ 9*(8*9^n) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- Arbitrarily many bits of strict leading cash headroom on a whole
actual refinement, with the residual still exactly -3. This is not
yet a row attachment or a pointwise claim. -/
theorem pump_cash {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hD : ∀ v, P.y v=P.x v+3) (d : ℕ) :
    ∃ n r : ℕ, r<9^n ∧
      ∃ Q : Phase (q+2*n) (J+3*n) (fun v=>f (r+9^n*v)) (fun v=>g (r+9^n*v)),
      (∀ v, Q.y v=Q.x v+3) ∧
      2^(d+(J+3*n)) < 3^(q+2*n+2) := by
  let A : ℕ := 2^(d+J)
  let n := 8*A
  obtain ⟨r,hr,Q,hq,_⟩:=pump_iter P hD n
  refine ⟨n,r,hr,Q,hq,?_⟩
  have h1 : (8*A)*8^n < (n+8)*8^n :=
    Nat.mul_lt_mul_of_pos_right (by dsimp only [n];omega) (by positivity)
  have h2 : 8*(A*8^n) < 8*9^n := by
    rw [← Nat.mul_assoc]
    exact h1.trans_le (gain n)
  have h3 : A*8^n < 9^n := by omega
  have hp0 : 0<(3:ℕ)^(q+2) := by positivity
  have hp : 1≤(3:ℕ)^(q+2) := by omega
  calc
    2^(d+(J+3*n)) = A*8^n := by
      rw [show d+(J+3*n)=d+J+3*n by omega,pow_add,pow_mul] <;> rfl
    _ < 9^n := h3
    _ ≤ 3^(q+2)*9^n := by
      simpa only [one_mul] using Nat.mul_le_mul_right (9^n) hp
    _ = 3^(q+2)*3^(2*n) := by
      have hh : (3:ℕ)^(2*n) = 9^n := by
        simpa only [show (3:ℕ)^2=9 by decide] using (pow_mul (3:ℕ) 2 n)
      rw [hh]
    _ = 3^(q+2*n+2) := by rw [←pow_add];congr 1 <;> omega

#print axioms pump_iter
#print axioms pump_cash
end CollatzConjecture.WeightedCentreNegativeCycleIterNow
