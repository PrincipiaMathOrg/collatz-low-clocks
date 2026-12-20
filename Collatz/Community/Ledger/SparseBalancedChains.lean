import Collatz.Community.Ledger.SparseBalancedPurchase
namespace CollatzConjecture.SparseBalancedChains
open Function SparseBalancedGate SparseBalancedPurchase SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open SparseReversePaid (Paid)
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000

theorem lift {k p q w v} (h : Link k p q w v) (i : ℕ) :
    Link (k+3^(q+3)*i) p q (w+2^(p+4)*243*i) (v+2^(p+4+q)*i) := by
  refine ⟨h.high,h.cash,?_,?_⟩
  · have e : X (k+3^(q+3)*i)=X k+1296*(3^(q+3)*i) := by unfold X buyer;omega
    rw [mul_add,h.tern,e,pow_add (3:ℕ) q,pow_add (3:ℕ) q,pow_add (2:ℕ) p];ring
  rw [mul_add,h.bin,pow_add (2:ℕ) (p+4)]
  unfold tower;ring

def Chain : List (ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | (a,e)::rest, k => k%3^e=a ∧ ∃ p q w v, Link k p q w v ∧ Chain rest v

def Active : List (ℕ × ℕ) → ℕ → Prop
  | [], k => oorWitness (buyer k)
  | (a,e)::rest, k => k%3^e=a ∧ S (buyer k) ∧ Paid (buyer k) ∧
      ∃ v, S (buyer v) ∧ V (buyer k)<3*V (buyer v) ∧ 5*V (buyer v)<3*V (buyer k) ∧
        (∃ g, shortcutStep^[g] (9*buyer v-1)=9*buyer k-1) ∧ Active rest v

private theorem shift {s a e : ℕ} (sm : a<3^e)
    (cop : Nat.Coprime s 3) (b : ℕ) :
    ∃ t<3^e, ∃ y, b+s*t=a+3^e*y := by
  by_cases z : e=0
  · subst e
    exact ⟨0,by decide,b,by simp only [pow_zero] at sm ⊢;omega⟩
  let m:=3^e
  have g : 1 < m := Nat.one_lt_pow z (by decide)
  obtain ⟨c,_,hc⟩:=Nat.exists_mul_mod_eq_one_of_coprime (cop.pow_right e) g
  let x:=m-b%m+a
  let r:=c*x%m
  have f : s*c ≡ 1 [MOD m] := by unfold Nat.ModEq; rw [hc,Nat.mod_eq_of_lt g]
  have v : r ≡ c*x [MOD m] := Nat.mod_modEq ..
  have eq:=v.mul_left s
  rw [←mul_assoc] at eq
  have h:=(eq.trans (f.mul_right x)).add_left b
  have e' : b+x=m*(b/m+1)+a := by
    have :=Nat.mod_add_div b m
    have :=Nat.mod_lt b (by omega : 0 < m)
    unfold x;rw [mul_add,mul_one];omega
  rw [one_mul,e'] at h
  have r' : (b+s*r)%m=a := Eq.trans h (by rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt sm])
  have div:=Nat.mod_add_div (b+s*r) m
  rw [r'] at div
  exact ⟨r,Nat.mod_lt _ (by omega : 0 < m),(b+s*r)/m,div.symm⟩

theorem realize (xs : List (ℕ × ℕ)) (ok : ∀ t∈xs,t.1<3^t.2) :
    ∃ m a, a<3^m ∧ ∀ i, Chain xs (a+3^m*i) := by
  induction xs with
  | nil => exact ⟨0,0,by decide,fun _ => trivial⟩
  | cons t xs ih =>
    obtain ⟨a,e⟩:=t
    obtain ⟨m,d,sm,tail⟩:=ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    have ae : a<3^e := ok (a,e) List.mem_cons_self
    obtain ⟨p,q,r,_,_,_,_,sr,all⟩:=SparseBalancedAddress.refine_address ae
    obtain ⟨_,w,v,h⟩:=all 0
    simp only [mul_zero,add_zero] at h
    let s:=2^(p+4+q)
    obtain ⟨t,lt,y,eq⟩:=shift (s:=s) sm
      ((by decide : Nat.Coprime 2 3).pow_left _) v
    refine ⟨q+3+m,r+3^(q+3)*t,?_,?_⟩
    · calc
        _ < 3^(q+3)*(t+1) := by rw [mul_add,mul_one];omega
        _ ≤ 3^(q+3)*3^m := Nat.mul_le_mul_left _ lt
        _ = _ := (pow_add ..).symm
    intro i
    rw [show r+3^(q+3)*t+3^(q+3+m)*i=r+3^(q+3)*(t+3^m*i) by rw [pow_add (3:ℕ) (q+3)];ring]
    refine ⟨(all _).1,p,q,_,_,lift h _,?_⟩
    change Chain xs (v+s*(t+3^m*i))
    rw [show v+s*(t+3^m*i)=d+3^m*(y+s*i) by linear_combination eq]
    exact tail _

theorem pay_chain {xs k} (h : Chain xs k) (m : oorWitness (buyer k)) (ph : 2^77∣tower k) :
    Active xs k := by
  induction xs generalizing k with
  | nil => exact m
  | cons t xs ih =>
    obtain ⟨a,e⟩:=t
    obtain ⟨tag,p,q,w,v,link,tail⟩:=h
    obtain ⟨l,r,_⟩:=SparseBalancedPurchase.guard link m
    have vk : V (buyer k)=buyer k := TriplingOneFamilySparseRequests.rank_at_sparse
      (fuel:=Nat.size) (rays:=TriplingMersenneSupport.paperRequests) l
    have vv : V (buyer v)=buyer v := TriplingOneFamilySparseRequests.rank_at_sparse
      (fuel:=Nat.size) (rays:=TriplingMersenneSupport.paperRequests) r
    refine ⟨tag,l,paid link m ph,v,r,by rw [vv,vk];exact link.ratio.1,
      by rw [vv,vk];exact link.ratio.2,⟨_,link.bridge⟩,ih tail (link.preserve m) ?_⟩
    rw [←link.bin]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ link.high) _

theorem blocks (xs : List (ℕ × ℕ)) (ok : ∀ t∈xs,t.1<3^t.2) :
    ∃ m a, ∀ N≥m, ∃ r, ∀ i<3^(N-m), let k:=a+3^m*(r+width N*i)
      Fits N k ∧ Active xs k := by
  obtain ⟨m,a,small,all⟩:=realize xs ok
  refine ⟨m,a,?_⟩
  intro N big
  obtain ⟨r,test⟩:=impose small big
  refine ⟨r,?_⟩
  intro i lt
  have fit:=test i lt
  refine ⟨fit,pay_chain (all _) ?_ ?_⟩
  · exact (SparseReverseObstruction.blocked (Nat.zero_le N)
      (by rw [pow_zero];exact one_dvd _) fit).1
  exact dvd_trans (show 2^77∣width N from pow_dvd_pow 2 (by omega)) fit.1

#print axioms lift
#print axioms realize
#print axioms pay_chain
#print axioms blocks
end CollatzConjecture.SparseBalancedChains
