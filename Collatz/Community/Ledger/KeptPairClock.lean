import Collatz.Community.Ledger.KeptPairLanguage

namespace CollatzConjecture.KeptPairClock
open Function KeptPairTile KeptPairLanguage
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def Hit (n k : ℕ) (ts : List Tile) := ∃ m, 0 < m ∧ n+1=2^k*m ∧ Fits ts (3^k*m-1)

theorem realize (a s k : ℕ) (hs : Odd s) {e w f} (h : Word e w f) :
    ∃ r, r < 2^(k+bits (e::(w++[f]))) ∧ ∀ i : ℕ,
      Hit (a+s*(r+2^(k+bits (e::(w++[f])))*i)) k (e::(w++[f])) := by
  let ts:=e::(w++[f])
  have pk:=Nat.two_pow_pos k
  obtain ⟨p,hp,u,eq⟩:=digit a s k (2^k-1) hs (by omega)
  have pos : 0<3^k*(u+1) := by positivity
  obtain ⟨q,hq,hits⟩:=KeptPairLanguage.lift ts (regular h) (3^k*(u+1)-1) (3^k*s)
    (((by decide : Odd (3:ℕ)).pow).mul hs)
  refine ⟨p+2^k*q,?_,?_⟩
  · rw [pow_add]
    calc
      _ < 2^k*(q+1) := by rw [mul_add,mul_one];omega
      _ ≤ _ := Nat.mul_le_mul_left _ hq
  intro i
  let j:=q+2^bits ts*i
  refine ⟨u+1+s*j,by omega,?_,?_⟩
  · have e' : a+s*p+1=2^k*(u+1) := by rw [mul_add,mul_one];omega
    rw [pow_add]
    unfold j ts
    linear_combination e'
  have form : 3^k*(u+1+s*j)-1=3^k*(u+1)-1+3^k*s*j := by
    rw [mul_add,←Nat.mul_assoc];omega
  rw [form];exact hits i

theorem initial (k n m : ℕ) (pos : 0 < m) (eq : n+1=2^k*m) :
    Path n (3*n+2) k (3^k*m-1) (3*(3^k*m-1)+2) := by
  induction k generalizing n m with
  | zero =>
    simp only [pow_zero,one_mul] at eq ⊢
    subst m
    simp [KeptPairTile.Path,KeptPairTile.Clear]
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc] at eq
    have a : shortcutStep n+1=2^k*(3*m) := by
      have no : ¬Even n := by rw [Nat.even_iff];omega
      rw [shortcutStep,ite_eq_right no,show 2^k*(3*m)=3*(2^k*m) by ring];omega
    have b : shortcutStep (3*n+2)=3*shortcutStep n+2 := by
      have no : ¬Even n := by rw [Nat.even_iff];omega
      have no' : ¬Even (3*n+2) := by rw [Nat.even_iff];omega
      rw [shortcutStep,ite_eq_right no',shortcutStep,ite_eq_right no];omega
    have step : Path n (3*n+2) 1 (shortcutStep n) (3*shortcutStep n+2) := by
      refine ⟨?_,rfl,b⟩
      intro i hi
      rw [show i=0 by omega,iterate_zero_apply,iterate_zero_apply]
      omega
    rw [pow_succ,Nat.mul_assoc,Nat.add_comm k 1]
    exact step.join (ih _ _ (by omega) a)

theorem outside {n k e w f} (h : Word e w f) (hit : Hit n k (e::(w++[f]))) :
    ∃ v y, v%4=0 ∧ shortcutStep^[k] n=v ∧ shortcutStep^[k] (3*n+2)=3*v+2 ∧
      (∀ i, i≤15 → shortcutStep^[i] v ≠ shortcutStep^[i] (3*v+2)) ∧
      Path n (3*n+2) (k+bits (e::(w++[f]))) y y := by
  obtain ⟨m,pos,eq,fit⟩:=hit
  have a:=initial k n m pos eq
  obtain ⟨md,sz,y,b⟩:=terminal h fit
  exact ⟨_,y,md,a.2.1,a.2.2,fun i hi => (b.1 i (by omega)).1,a.join b⟩

theorem no_second {n k e w f} (h : Word e w f) (hit : Hit n k (e::(w++[f]))) (i : ℕ) :
    9*shortcutStep^[i] n ≠ shortcutStep^[i] (3*n+2)+1 := by
  obtain ⟨_,_,_,_,_,_,a⟩:=outside h hit
  let d:=k+bits (e::(w++[f]))
  by_cases lt : i<d
  · exact (a.1 i lt).2
  rw [show i=i-d+d by omega,iterate_add_apply,iterate_add_apply shortcutStep (i-d) d (3*n+2)]
  unfold d
  rw [a.2.1,a.2.2];omega

#print axioms initial
#print axioms realize
#print axioms outside
#print axioms no_second
end CollatzConjecture.KeptPairClock
