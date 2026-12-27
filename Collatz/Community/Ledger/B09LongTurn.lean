import Collatz.Community.Ledger.B09Grammar

/-! A four-address identity on the entire 227 mod 2187 progression
with eleven low bits fixed. The identities here hold for the full
affine families and use no upper bound on the run length or caller. -/
namespace CollatzConjecture.B09LongTurn
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem first (t : ℕ) :
    P (1736705+4478976*t) ↔ P (9*(686107+1769472*t)-1) := by
  have a := shortcutLabel_add_mul_of_eq (k:=11) (c:=6) (u:=2187)
    (r:=1736705) (β:=4478976) (y:=618194) (γ:=1594323)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have b := shortcutLabel_add_mul_of_eq (k:=16) (c:=8) (u:=243)
    (r:=6174962) (β:=15925248) (y:=618194) (γ:=1594323)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [show 9*(686107+1769472*t)-1=6174962+15925248*t by omega]
  exact a.trans b.symm

theorem second (t : ℕ) :
    P (686107+1769472*t) ↔ P (9*(1829620+4718592*t)-1) := by
  have a := shortcutLabel_add_mul_of_eq (k:=15) (c:=9) (u:=54)
    (r:=686107) (β:=1769472) (y:=412130) (γ:=1062882)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have b := shortcutLabel_add_mul_of_eq (k:=18) (c:=8) (u:=162)
    (r:=16466579) (β:=42467328) (y:=412130) (γ:=1062882)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [show 9*(1829620+4718592*t)-1=16466579+42467328*t by omega]
  exact a.trans b.symm

theorem third (t : ℕ) :
    P (1829620+4718592*t) ↔ P (9*(18091+46656*t)-1) := by
  rw [show 9*(18091+46656*t)-1=162818+419904*t by omega]
  exact shortcutLabel_add_mul_of_eq (k:=13) (c:=6) (u:=576)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t

theorem fourth (t : ℕ) :
    P (18091+46656*t) ↔ P (9*(7147+18432*t)-1) := by
  rw [show 9*(7147+18432*t)-1=64322+165888*t by omega]
  symm
  exact shortcutLabel_add_mul_of_eq (k:=5) (c:=2) (u:=5184)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t

theorem last (t : ℕ) :
    P (7147+18432*t) ↔ P (3015+7776*t) := by
  have a := shortcutLabel_add_mul_of_eq (k:=11) (c:=7) (u:=9)
    (r:=7147) (β:=18432) (y:=7634) (γ:=19683)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have b := shortcutLabel_add_mul_of_eq (k:=5) (c:=4) (u:=243)
    (r:=3015) (β:=7776) (y:=7634) (γ:=19683)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  exact a.trans b.symm

/-- The transfer uses four earlier comparisons, with the second
the largest. The final interval comparison has a separate budget. -/
theorem transfer {H q : ℕ} (paid : Paid P H) (tr : q%2187=848)
    (fee : 524288*q+1436<243*H) :
    P (2048*q+1) ↔ P ((32*q-1)/9) := by
  obtain ⟨t,rfl⟩ : ∃ t, q=848+2187*t := ⟨q/2187,by omega⟩
  have a := paid (686107+1769472*t) (by omega) (Or.inl (by omega)) (by omega)
  have b := paid (1829620+4718592*t) (by omega) (Or.inr (Or.inl (by omega))) (by omega)
  have c := paid (18091+46656*t) (by omega) (Or.inl (by omega)) (by omega)
  have d := paid (7147+18432*t) (by omega) (Or.inl (by omega)) (by omega)
  rw [show 2048*(848+2187*t)+1=1736705+4478976*t by omega,
    show (32*(848+2187*t)-1)/9=3015+7776*t by omega,
    first inv t,←a,second inv t,←b,third inv t,←c,fourth inv t,←d,last inv t]

theorem close {H W : ℕ} (paid : Paid P H) (tr : W%2187=227)
    (run : W%2048=1) (fee : 32*W≤9*H) : P (W-1) ↔ P W := by
  obtain ⟨q,e⟩ : ∃ q, W=2048*q+1 := ⟨W/2048,by omega⟩
  have t : q%2187=848 := by
    have h : 2048*q ≡ 2048*848 [MOD 2187] := by
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      unfold Nat.ModEq
      rw [←e,tr]
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 2187 2048) h
  rw [e,transfer inv paid t (by omega),Nat.add_sub_cancel,show 2048*q=2^11*q by rfl,
      shortcutLabel_two_pow_mul inv]
  exact (interval inv paid (by omega) (by omega)).trans
    (interval inv paid (by omega) (by omega)).symm

theorem b09 {j : ℕ} (paid : Paid P (b9 j)) (low : j%2048=332) : Q P (b9 j) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=48341+59049*j-1 by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega]
  exact close inv paid (by omega) (by omega) (by unfold b9;omega)

#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms last
#print axioms transfer
#print axioms close
#print axioms b09
end CollatzConjecture.B09LongTurn
