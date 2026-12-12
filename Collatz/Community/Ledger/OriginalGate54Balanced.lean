import Collatz.Community.Ledger.MixedParityEnergy
namespace CollatzConjecture.OriginalGate54Balanced
open MixedParityEnergy Function
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

def Good (h x : ℕ) : Prop := (∀ k≤h, |score k x|≤3) ∧ |score h x|≤2

theorem periodic (h k x u : ℕ) (le : k≤h) :
    score k (x+2^h*u)=score k x := by
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le le
  unfold score
  rw [pow_add,Nat.mul_assoc,shortcutOddCount_add_pow]

private theorem modfour (x : ℕ) : score 2 (x%4)=score 2 x := by
  unfold score
  rw [show 4=(2:ℕ)^2 by decide,shortcutOddCount_mod_pow]

private theorem finite_choice : ∀ s t : Fin 5, ∀ x y : Fin 4, ∀ a b : Fin 2,
    ∃ j : Fin 4, |((s.val:ℤ)-2)+score 2 ((x.val+(2*a.val+1)*j.val)%4)|≤2 ∧
      |((t.val:ℤ)-2)+score 2 ((y.val+(2*b.val+1)*j.val)%4)|≤2 := by decide +kernel

private theorem choose {s t : ℤ} (hs : |s|≤2) (ht : |t|≤2)
    (x y a b : ℕ) (oa : Odd a) (ob : Odd b) :
    ∃ j<4, |s+score 2 (x+a*j)|≤2 ∧ |t+score 2 (y+b*j)|≤2 := by
  rw [abs_le] at hs ht
  let i : Fin 5 := ⟨(s+2).toNat,by omega⟩
  let l : Fin 5 := ⟨(t+2).toNat,by omega⟩
  let u : Fin 2 := ⟨a%4/2,by omega⟩
  let v : Fin 2 := ⟨b%4/2,by omega⟩
  obtain ⟨j,hj,hk⟩:=finite_choice i l ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ u v
  have oddrem {a : ℕ} (o : Odd a) : 2*(a%4/2)+1=a%4 := by rcases o with ⟨z,rfl⟩;omega
  have eqrem (x a j : ℕ) : (x%4+(a%4)*j)%4=(x+a*j)%4 := by simp [Nat.add_mod,Nat.mul_mod]
  dsimp [i,l,u,v] at hj hk
  rw [oddrem oa,eqrem,modfour] at hj
  rw [oddrem ob,eqrem,modfour] at hk
  exact ⟨j.val,j.isLt,by simpa only [show (((s+2).toNat:ℤ)-2)=s by omega] using hj,
    by simpa only [show (((t+2).toNat:ℤ)-2)=t by omega] using hk⟩

private theorem next_score (h x a j : ℕ) :
    score (h+2) (x+2^h*(a*j))=
    score h x+score 2 (shortcutStep^[h] x+(shortcutSlope h x*a)*j) := by
  unfold score
  rw [shortcutOddCount_add,shortcutOddCount_add_pow,shortcutIterate_add_pow,Nat.mul_assoc]
  push_cast
  ring

private theorem keep {h x a j : ℕ} (good : Good h x)
    (endpt : |score (h+2) (x+2^h*(a*j))|≤2) : Good (h+2) (x+2^h*(a*j)) := by
  refine ⟨?_,endpt⟩
  intro k hk
  by_cases before : k≤h
  · rw [periodic _ _ _ _ before]
    exact good.1 _ before
  rcases (show k=h+1 ∨ k=h+2 by omega) with rfl|rfl
  · rw [drift,periodic _ _ _ _ (by omega)]
    have b:=abs_le.mp good.2
    rw [abs_le]
    split <;> omega
  · omega

theorem extend {h x y a b : ℕ} (gx : Good h x) (gy : Good h y) (oa : Odd a) (ob : Odd b) :
    ∃ j<4, Good (h+2) (x+2^h*(a*j)) ∧ Good (h+2) (y+2^h*(b*j)) := by
  have oddsl (q : ℕ) : Odd (shortcutSlope h q) := by
    rw [shortcutSlope_eq_three_pow];exact Odd.pow (by decide : Odd (3:ℕ))
  obtain ⟨j,hj,l,r⟩:=choose gx.2 gy.2 (shortcutStep^[h] x) (shortcutStep^[h] y)
    _ _ ((oddsl x).mul oa) ((oddsl y).mul ob)
  exact ⟨j,hj,keep gx (by rwa [next_score]),keep gy (by rwa [next_score])⟩

theorem balanced_prefix (k x y a b : ℕ) (oa : Odd a) (ob : Odd b) :
    ∃ t<2^(2*k), Good (2*k) (x+a*t) ∧ Good (2*k) (y+b*t) := by
  induction k with
  | zero =>
    have z (x : ℕ) : Good 0 x := by simp [Good,score,shortcutOddCount]
    exact ⟨0,by decide,by simpa using z x,by simpa using z y⟩
  | succ k ih =>
    obtain ⟨t,ht,gx,gy⟩:=ih
    obtain ⟨j,hj,l,r⟩:=extend gx gy oa ob
    refine ⟨t+2^(2*k)*j,?_,?_,?_⟩
    · rw [show 2*(k+1)=2*k+2 by omega,pow_add]
      have cap:=Nat.mul_le_mul_left (2^(2*k)) (show j≤3 by omega)
      omega
    · convert l using 1 <;> ring
    · convert r using 1 <;> ring

#print axioms balanced_prefix
end CollatzConjecture.OriginalGate54Balanced
