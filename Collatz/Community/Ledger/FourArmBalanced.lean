import Collatz.Community.Ledger.OriginalGate54Balanced
namespace CollatzConjecture.FourArmBalanced
open MixedParityEnergy Function
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

/-- One arm with even-checkpoint allowance four (OriginalGate54Balanced.Good has allowance two). -/
def Good4 (h x : ℕ) : Prop := (∀ k≤h, |score k x|≤5) ∧ |score h x|≤4

/-- All four scores within four, and at most one of them outside [-2,2]. -/
def Inv (a b c d : ℤ) : Prop :=
  (-4≤a∧a≤4)∧(-4≤b∧b≤4)∧(-4≤c∧c≤4)∧(-4≤d∧d≤4)∧
  ((-2≤a∧a≤2)∨(-2≤b∧b≤2))∧((-2≤a∧a≤2)∨(-2≤c∧c≤2))∧((-2≤a∧a≤2)∨(-2≤d∧d≤2))∧
  ((-2≤b∧b≤2)∨(-2≤c∧c≤2))∧((-2≤b∧b≤2)∨(-2≤d∧d≤2))∧((-2≤c∧c≤2)∨(-2≤d∧d≤2))

private theorem modfour (x : ℕ) : score 2 (x%4)=score 2 x := by
  unfold score
  rw [show 4=(2:ℕ)^2 by decide,shortcutOddCount_mod_pow]

private theorem arm_fin : ∀ s : Fin 9, ∀ x : Fin 4, ∀ a : Fin 2, ∃ β G : Fin 4, ∀ j : Fin 4,
    ((-2≤(s.val:ℤ)-4∧(s.val:ℤ)-4≤2) →
      (-4≤((s.val:ℤ)-4)+score 2 ((x.val+(2*a.val+1)*j.val)%4)∧
        ((s.val:ℤ)-4)+score 2 ((x.val+(2*a.val+1)*j.val)%4)≤4)∧
      (j.val≠β.val → (-2≤((s.val:ℤ)-4)+score 2 ((x.val+(2*a.val+1)*j.val)%4)∧
        ((s.val:ℤ)-4)+score 2 ((x.val+(2*a.val+1)*j.val)%4)≤2)))∧
    (j.val=G.val → (-2≤((s.val:ℤ)-4)+score 2 ((x.val+(2*a.val+1)*j.val)%4)∧
        ((s.val:ℤ)-4)+score 2 ((x.val+(2*a.val+1)*j.val)%4)≤2))∧
    (j.val≠β.val → (-4≤((s.val:ℤ)-4)+score 2 ((x.val+(2*a.val+1)*j.val)%4)∧
        ((s.val:ℤ)-4)+score 2 ((x.val+(2*a.val+1)*j.val)%4)≤4)) := by decide +kernel

private theorem arm {s : ℤ} (hs : -4 ≤ s ∧ s ≤ 4) (x a : ℕ) (oa : Odd a) :
    ∃ β G : Fin 4, ∀ j : Fin 4,
    ((-2 ≤ s ∧ s ≤ 2) →
      (-4 ≤ s+score 2 (x+a*j.val)∧s+score 2 (x+a*j.val)≤4)∧
      (j.val≠β.val → (-2 ≤ s+score 2 (x+a*j.val)∧s+score 2 (x+a*j.val)≤2)))∧
    (j.val=G.val → (-2 ≤ s+score 2 (x+a*j.val)∧s+score 2 (x+a*j.val)≤2))∧
    (j.val≠β.val → (-4 ≤ s+score 2 (x+a*j.val)∧s+score 2 (x+a*j.val)≤4)) := by
  have key : ∀ (i : Fin 9) (xx : Fin 4) (u : Fin 2), ((i.val:ℤ)-4=s) → xx.val=x%4 →
      2*u.val+1=a%4 →
      ∃ β G : Fin 4, ∀ j : Fin 4,
      ((-2 ≤ s ∧ s ≤ 2) →
        (-4 ≤ s+score 2 (x+a*j.val)∧s+score 2 (x+a*j.val)≤4)∧
        (j.val≠β.val → (-2 ≤ s+score 2 (x+a*j.val)∧s+score 2 (x+a*j.val)≤2)))∧
      (j.val=G.val → (-2 ≤ s+score 2 (x+a*j.val)∧s+score 2 (x+a*j.val)≤2))∧
      (j.val≠β.val → (-4 ≤ s+score 2 (x+a*j.val)∧s+score 2 (x+a*j.val)≤4)) := by
    intro i xx u e1 e2 e3
    obtain ⟨β,G,h⟩:=arm_fin i xx u
    refine ⟨β,G,fun j=>?_⟩
    have hj:=h j
    have eqrem : (x%4+(a%4)*j.val)%4=(x+a*j.val)%4 :=
      Nat.ModEq.add (Nat.mod_modEq x 4) ((Nat.mod_modEq a 4).mul_right j.val)
    rw [e1,e2,e3,eqrem,modfour] at hj
    exact hj
  rcases oa with ⟨z,rfl⟩
  exact key ⟨(s+4).toNat,by omega⟩ ⟨x%4,by omega⟩ ⟨(2*z+1)%4/2,by omega⟩
    (by show (((s+4).toNat:ℕ):ℤ)-4=s; omega) rfl
    (by show 2*((2*z+1)%4/2)+1=(2*z+1)%4; omega)

private theorem free3 (a b c : Fin 4) :
    ∃ j : Fin 4, j.val≠a.val∧j.val≠b.val∧j.val≠c.val := by
  have h : (0≠a.val∧0≠b.val∧0≠c.val)∨(1≠a.val∧1≠b.val∧1≠c.val)∨
      (2≠a.val∧2≠b.val∧2≠c.val)∨(3≠a.val∧3≠b.val∧3≠c.val) := by omega
  rcases h with h|h|h|h
  · exact ⟨⟨0,by omega⟩,h⟩
  · exact ⟨⟨1,by omega⟩,h⟩
  · exact ⟨⟨2,by omega⟩,h⟩
  · exact ⟨⟨3,by omega⟩,h⟩

private theorem sel (b1 g1 b2 b3 b4 : Fin 4) : ∃ j : Fin 4,
    (j.val=g1.val∧(j.val≠b2.val∨j.val≠b3.val)∧(j.val≠b2.val∨j.val≠b4.val)∧
      (j.val≠b3.val∨j.val≠b4.val))∨
    (j.val≠b1.val∧j.val≠b2.val∧j.val≠b3.val∧j.val≠b4.val) := by
  by_cases c : ((g1.val≠b2.val∨g1.val≠b3.val)∧(g1.val≠b2.val∨g1.val≠b4.val)∧
      (g1.val≠b3.val∨g1.val≠b4.val))
  · exact ⟨g1,Or.inl ⟨rfl,c⟩⟩
  · have t : (g1.val=b2.val∧g1.val=b3.val)∨(g1.val=b2.val∧g1.val=b4.val)∨
        (g1.val=b3.val∧g1.val=b4.val) := by omega
    rcases t with ⟨e1,e2⟩|⟨e1,e2⟩|⟨e1,e2⟩
    · obtain ⟨j,n1,n2,n3⟩:=free3 b1 g1 b4
      exact ⟨j,Or.inr ⟨n1,by omega,by omega,n3⟩⟩
    · obtain ⟨j,n1,n2,n3⟩:=free3 b1 g1 b3
      exact ⟨j,Or.inr ⟨n1,by omega,n3,by omega⟩⟩
    · obtain ⟨j,n1,n2,n3⟩:=free3 b1 g1 b2
      exact ⟨j,Or.inr ⟨n1,n3,by omega,by omega⟩⟩

/-- First arm anywhere within four, the other three within two. -/
private theorem core {s1 s2 s3 s4 : ℤ} (h1 : -4≤ s1 ∧ s1≤4) (h2 : -2≤ s2 ∧ s2≤2)
    (h3 : -2≤ s3 ∧ s3≤2) (h4 : -2≤ s4 ∧ s4≤2) (x1 x2 x3 x4 a1 a2 a3 a4 : ℕ)
    (o1 : Odd a1) (o2 : Odd a2) (o3 : Odd a3) (o4 : Odd a4) :
    ∃ j<4, Inv (s1+score 2 (x1+a1*j)) (s2+score 2 (x2+a2*j))
      (s3+score 2 (x3+a3*j)) (s4+score 2 (x4+a4*j)) := by
  obtain ⟨b1,g1,A1⟩:=arm h1 x1 a1 o1
  obtain ⟨b2,g2,A2⟩:=arm (s:=s2) (by omega) x2 a2 o2
  obtain ⟨b3,g3,A3⟩:=arm (s:=s3) (by omega) x3 a3 o3
  obtain ⟨b4,g4,A4⟩:=arm (s:=s4) (by omega) x4 a4 o4
  obtain ⟨j,hj⟩:=sel b1 g1 b2 b3 b4
  have B1:=A1 j
  have B2:=(A2 j).1 h2
  have B3:=(A3 j).1 h3
  have B4:=(A4 j).1 h4
  refine ⟨j.val,j.isLt,?_⟩
  rcases hj with ⟨e,p23,p24,p34⟩|⟨n1,n2,n3,n4⟩
  · have S1:=B1.2.1 e
    exact ⟨by omega,B2.1,B3.1,B4.1,Or.inl S1,Or.inl S1,Or.inl S1,
      p23.imp B2.2 B3.2,p24.imp B2.2 B4.2,p34.imp B3.2 B4.2⟩
  · have S2:=B2.2 n2
    have S3:=B3.2 n3
    have S4:=B4.2 n4
    exact ⟨B1.2.2 n1,B2.1,B3.1,B4.1,Or.inr S2,Or.inr S3,Or.inr S4,
      Or.inl S2,Or.inl S2,Or.inl S3⟩

/-- The finite step: against any four residues and odd multipliers some digit keeps `Inv`. -/
theorem step {s1 s2 s3 s4 : ℤ} (inv : Inv s1 s2 s3 s4) (x1 x2 x3 x4 a1 a2 a3 a4 : ℕ)
    (o1 : Odd a1) (o2 : Odd a2) (o3 : Odd a3) (o4 : Odd a4) :
    ∃ j<4, Inv (s1+score 2 (x1+a1*j)) (s2+score 2 (x2+a2*j))
      (s3+score 2 (x3+a3*j)) (s4+score 2 (x4+a4*j)) := by
  obtain ⟨m1,m2,m3,m4,q12,q13,q14,q23,q24,q34⟩:=inv
  by_cases c2 : (-2≤ s2 ∧ s2≤2)
  · by_cases c3 : (-2≤ s3 ∧ s3≤2)
    · by_cases c4 : (-2≤ s4 ∧ s4≤2)
      · exact core m1 c2 c3 c4 x1 x2 x3 x4 a1 a2 a3 a4 o1 o2 o3 o4
      · obtain ⟨j,hj,M4,M1,M2,M3,P41,P42,P43,P12,P13,P23⟩:=
          core m4 (q14.resolve_right c4) c2 c3 x4 x1 x2 x3 a4 a1 a2 a3 o4 o1 o2 o3
        exact ⟨j,hj,M1,M2,M3,M4,P12,P13,P41.symm,P23,P42.symm,P43.symm⟩
    · obtain ⟨j,hj,M3,M1,M2,M4,P31,P32,P34,P12,P14,P24⟩:=
        core m3 (q13.resolve_right c3) c2 (q34.resolve_left c3)
          x3 x1 x2 x4 a3 a1 a2 a4 o3 o1 o2 o4
      exact ⟨j,hj,M1,M2,M3,M4,P12,P31.symm,P14,P32.symm,P24,P34⟩
  · obtain ⟨j,hj,M2,M1,M3,M4,P21,P23,P24,P13,P14,P34⟩:=
      core m2 (q12.resolve_right c2) (q23.resolve_left c2) (q24.resolve_left c2)
        x2 x1 x3 x4 a2 a1 a3 a4 o2 o1 o3 o4
    exact ⟨j,hj,M1,M2,M3,M4,P21.symm,P13,P14,P23,P24,P34⟩

private theorem next_score (h x a j : ℕ) :
    score (h+2) (x+2^h*(a*j))=
    score h x+score 2 (shortcutStep^[h] x+(shortcutSlope h x*a)*j) := by
  unfold score
  rw [shortcutOddCount_add,shortcutOddCount_add_pow,shortcutIterate_add_pow,Nat.mul_assoc]
  push_cast
  ring

private theorem keep {h x a j : ℕ} (good : Good4 h x)
    (endpt : |score (h+2) (x+2^h*(a*j))|≤4) : Good4 (h+2) (x+2^h*(a*j)) := by
  refine ⟨?_,endpt⟩
  intro k hk
  by_cases before : k≤h
  · rw [OriginalGate54Balanced.periodic _ _ _ _ before]
    exact good.1 _ before
  rcases (show k=h+1 ∨ k=h+2 by omega) with rfl|rfl
  · rw [drift,OriginalGate54Balanced.periodic _ _ _ _ (by omega)]
    have b:=abs_le.mp good.2
    rw [abs_le]
    split <;> omega
  · omega

/-- Joint state of four arms at an even clock. -/
def Joint (h x1 x2 x3 x4 : ℕ) : Prop :=
  Good4 h x1∧Good4 h x2∧Good4 h x3∧Good4 h x4∧
  Inv (score h x1) (score h x2) (score h x3) (score h x4)

theorem extend {h x1 x2 x3 x4 a1 a2 a3 a4 : ℕ} (g : Joint h x1 x2 x3 x4)
    (o1 : Odd a1) (o2 : Odd a2) (o3 : Odd a3) (o4 : Odd a4) :
    ∃ j<4, Joint (h+2) (x1+2^h*(a1*j)) (x2+2^h*(a2*j)) (x3+2^h*(a3*j)) (x4+2^h*(a4*j)) := by
  obtain ⟨g1,g2,g3,g4,inv⟩:=g
  have oddsl (q : ℕ) : Odd (shortcutSlope h q) := by
    rw [shortcutSlope_eq_three_pow];exact Odd.pow (by decide : Odd (3:ℕ))
  obtain ⟨j,hj,r⟩:=step inv (shortcutStep^[h] x1) (shortcutStep^[h] x2)
    (shortcutStep^[h] x3) (shortcutStep^[h] x4) _ _ _ _
    ((oddsl x1).mul o1) ((oddsl x2).mul o2) ((oddsl x3).mul o3) ((oddsl x4).mul o4)
  have e1:=next_score h x1 a1 j
  have e2:=next_score h x2 a2 j
  have e3:=next_score h x3 a3 j
  have e4:=next_score h x4 a4 j
  have r' : Inv (score (h+2) (x1+2^h*(a1*j))) (score (h+2) (x2+2^h*(a2*j)))
      (score (h+2) (x3+2^h*(a3*j))) (score (h+2) (x4+2^h*(a4*j))) := by
    rw [e1,e2,e3,e4];exact r
  obtain ⟨M1,M2,M3,M4,_⟩:=id r'
  exact ⟨j,hj,keep g1 (abs_le.mpr M1),keep g2 (abs_le.mpr M2),keep g3 (abs_le.mpr M3),
    keep g4 (abs_le.mpr M4),r'⟩

/-- Four odd affine arms always have a common prefix with every even-checkpoint score
within four and every score within five; at most one endpoint score is outside [-2,2]. -/
theorem balanced_prefix4 (k x1 x2 x3 x4 a1 a2 a3 a4 : ℕ)
    (o1 : Odd a1) (o2 : Odd a2) (o3 : Odd a3) (o4 : Odd a4) :
    ∃ t<2^(2*k), Joint (2*k) (x1+a1*t) (x2+a2*t) (x3+a3*t) (x4+a4*t) := by
  induction k with
  | zero =>
    have z (x : ℕ) : Good4 0 x := by simp [Good4,score,shortcutOddCount]
    have s0 (x : ℕ) : score 0 x=0 := by simp [score,shortcutOddCount]
    refine ⟨0,by decide,?_⟩
    simp only [Nat.mul_zero,Nat.add_zero]
    refine ⟨z x1,z x2,z x3,z x4,?_⟩
    rw [s0,s0,s0,s0]
    unfold Inv
    omega
  | succ k ih =>
    obtain ⟨t,ht,g⟩:=ih
    obtain ⟨j,hj,r⟩:=extend g o1 o2 o3 o4
    refine ⟨t+2^(2*k)*j,?_,?_⟩
    · rw [show 2*(k+1)=2*k+2 by omega,pow_add]
      have cap:=Nat.mul_le_mul_left (2^(2*k)) (show j≤3 by omega)
      omega
    · convert r using 1 <;> ring

#print axioms balanced_prefix4
end CollatzConjecture.FourArmBalanced
