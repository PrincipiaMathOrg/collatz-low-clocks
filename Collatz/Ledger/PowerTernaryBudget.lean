import Collatz.Ledger.PowerTernaryContacts

/-!
# A uniform discount from the common ternary factor

Any affordable cofactor alignment can be transferred to a smaller
budget by stripping groups of fourteen trits from both endpoints.
At most twenty-two extra bits are charged for each group.
-/
namespace CollatzConjecture.PowerTernaryBudget
open PowerCofactorJoins (A B C)
open PowerCofactorPaths (Fits Door)
open PowerCofactorRank (X Y line)
open PowerClockBudget (cap Reach Join)
open PowerDoorOrder (rank)
open PowerTernaryContacts (Pair)
open Row314CriticalTransfer (Active Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxRecDepth 65000
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 8192

variable {v f u j k m p q a x d t : ℕ} {P : ℕ → Prop}

private theorem reprice (fp : 0 < f) (good : f*2^(22*q) ≤ 3^(14*q))
    (h : 2^a*(2^j*(3^(14*q)*u)) ≤ v) (l : k≤j+22*q) :
    2^a*(2^k*u) ≤ v/f := by
  apply (Nat.le_div_iff_mul_le fp).mpr
  calc
    _ ≤ 2^a*(2^(j+22*q)*u)*f := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)))
    _ = 2^a*(2^j*((f*2^(22*q))*u)) := by rw [pow_add]; ring
    _ ≤ 2^a*(2^j*(3^(14*q)*u)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ good))
    _ ≤ v := h

theorem discount (fp : 0 < f) (good : f*2^(22*q) ≤ 3^(14*q))
    (h : Fits v (3^(14*q)*u) x) : Fits (v/f) u x := by
  obtain ⟨k,m,z⟩:=h
  refine ⟨k,m+14*q,?_⟩
  rw [pow_add,Nat.mul_assoc (3^m)]
  rcases z with ⟨g,r⟩|⟨g,r⟩|⟨g,r⟩
  · exact .inl ⟨g,reprice fp good r (by omega)⟩
  · exact .inr (.inl ⟨g,reprice fp good r (by omega)⟩)
  exact .inr (.inr ⟨g,reprice fp good r (by omega)⟩)

theorem reach (fp : 0 < f) (good : f*2^(22*q) ≤ 3^(14*q))
    (h : Reach v (3^(14*q)*u) x) : Reach (v/f) u x := by
  obtain ⟨w,j,k⟩:=h
  exact ⟨w,j,discount fp good k⟩

theorem enough : (2:ℕ)^46*2^(22*253) ≤ 3^(14*253) := by
  have a : (2:ℕ)^122 ≤ 3^77 := by decide +kernel
  have b:=Nat.pow_le_pow_left a 46
  rw [←pow_mul,←pow_mul] at b
  rw [←pow_add]
  exact b

theorem uniform (up : 0<u)
    (a : Reach (line t) (3^(14*253)*u) (X t))
    (b : Reach (line t) (3^(14*253)*u) (Y t)) :
    Join t := by
  by_cases o : Door (line t)
  · unfold Join
    rw [PowerClockBudget.on_door o]
    exact ⟨u,up,reach (by decide) enough a,reach (by decide) enough b⟩
  unfold Join
  rw [PowerClockBudget.off o]
  exact ⟨_,by positivity,a,b⟩

theorem basic (p : Pair t u) (b : 2^74*u ≤ v) :
    Reach v u (X t) ∧ Reach v u (Y t) := by
  obtain ⟨e,r⟩:=p
  constructor
  · rcases e with c|c
    · refine ⟨_,c,3,1,.inr (.inr ⟨⟨0,0,?_⟩,?_⟩)⟩
      · change C (24*u)=C (2^3*(3^1*u))
        rw [←Nat.mul_assoc]
        rfl
      omega
    refine ⟨_,c,1,1,.inr (.inl ⟨⟨0,0,?_⟩,?_⟩)⟩
    · change B (6*u)=B (2^1*(3^1*u))
      rw [←Nat.mul_assoc]
      rfl
    omega
  refine ⟨_,r,7,0,.inr (.inr ⟨⟨0,0,?_⟩,?_⟩)⟩
  · change C (128*u)=C (2^7*(3^0*u))
    rw [←Nat.mul_assoc]
    rfl
  omega

def Hit (n t : ℕ) := 3^n ∣ 2^23*t+215725 ∨ 3^n ∣ 2^23*t+215717

theorem off (h : Hit 50 t) (o : ¬Door (line t)) (i : Inv P)
    (l : Below rank P (line t)) : Q P (line t) := by
  obtain ⟨u,e⟩ : ∃ u, 2^23*t+215725=3^50*u ∨ 2^23*t+215717=3^50*u := by
    rcases h with ⟨u,e⟩|⟨u,e⟩
    · exact ⟨_,.inl e⟩
    exact ⟨_,.inr e⟩
  obtain ⟨p,q,b⟩:=PowerTernaryContacts.pair e
  refine PowerClockBudget.pay (by omega) ?_ i l
  unfold Join
  rw [PowerClockBudget.off o]
  exact ⟨u,q,basic p b⟩

theorem all (h : Hit 3592 t) (i : Inv P) (l : Below rank P (line t)) :
    Q P (line t) := by
  obtain ⟨u,e⟩ : ∃ u, 2^23*t+215725=3^50*(3^(14*253)*u) ∨
      2^23*t+215717=3^50*(3^(14*253)*u) := by
    rw [show (3592:ℕ)=50+14*253 by decide] at h
    unfold Hit at h
    rw [pow_add] at h
    rcases h with ⟨u,e⟩|⟨u,e⟩
    · exact ⟨u,.inl (e.trans (Nat.mul_assoc _ _ _))⟩
    exact ⟨u,.inr (e.trans (Nat.mul_assoc _ _ _))⟩
  obtain ⟨p,q,b⟩:=PowerTernaryContacts.pair e
  have pos : 0<u := Nat.pos_of_mul_pos_left q
  have big : 2^43 ≤ line t :=
    (by decide : (2:ℕ)^43 ≤ 2^74).trans ((Nat.le_mul_of_pos_right _ q).trans b)
  obtain ⟨a,c⟩:=basic p b
  exact PowerClockBudget.pay big (uniform pos a c) i l

theorem avoid (a : Active rank (line t)) : ¬Hit 3592 t ∧ (Hit 50 t → Door (line t)) := by
  obtain ⟨_,_,i,l,bad⟩:=a
  exact ⟨fun h => bad (all h i l),fun h => Classical.byContradiction fun o => bad (off h o i l)⟩

#print axioms discount
#print axioms enough
#print axioms uniform
#print axioms basic
#print axioms off
#print axioms all
#print axioms avoid
end CollatzConjecture.PowerTernaryBudget
