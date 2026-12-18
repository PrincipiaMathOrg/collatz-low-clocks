import Collatz.Community.Ledger.OriginalSharpTowerExitFork

/-! # Removing the long part of a neighbouring odd run

A paid visit by a prescribed time at its crest is equivalent to a paid
visit at a fixed height. The comparison also covers a starting point
that already falls inside the wallet.
-/
namespace CollatzConjecture.OriginalPostCrestWalletRollback

open Function
open OriginalSharpTowerExitFork (Reach rollback)
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 180000

theorem wallet {X cash h c d N : ℕ} (pos : 0<X) (align : 2^h∣X+1) (room : c≤h)
    (threshold : 2*d≤c+5) (time : N≤c+d) (budget : cash<X ∨ c≤N) :
    Reach cash ((h-c)+N) (T^[h] X) ↔ Reach cash N (T^[c] X) := by
  constructor
  · rintro ⟨y,yp,j,clock,paid,hit⟩
    by_cases small : y<X
    · obtain ⟨i,_,e,meet⟩:=rollback small threshold h room align (by omega) hit
      exact ⟨y,yp,i,by omega,paid,meet⟩
    · exact ⟨X,pos,c,budget.resolve_left (by omega),by omega,rfl⟩
  · rintro ⟨y,yp,i,clock,paid,hit⟩
    refine ⟨y,yp,(h-c)+i,Nat.add_le_add_left clock _,paid,?_⟩
    rw [iterate_add_apply,hit,←iterate_add_apply,Nat.sub_add_cancel room]

/-- All the variable exponents here come from the same original height h.
The result has a time bound at most c+d+r, independent of h. -/
theorem neighbour {cash h r d c p q w : ℕ} (wp : 0<w) (cheap : cash+1≤2^h*w)
    (jp : p≤r) (jq : q≤r) (cpos : 0<c) (large : c+r≤h) (width : 2*(d+r)≤c)
    (padding : r≤c) :
    let e:=h+p-q
    let N:=c+d+q-p
    Reach cash (h+d) (3^e*w-1) ↔ Reach cash N (3^c*((2^h*w)/2^(c+q-p))-1) := by
  let e:=h+p-q
  let N:=c+d+q-p
  let X:=2^e*w-1
  have wide : c≤e := by dsimp only [e];omega
  have ep : 0<e := cpos.trans_le wide
  have two : 1<2^e := one_lt_pow₀ (by decide : 1<(2:ℕ)) ep.ne'
  have power : 1<2^e*w := two.trans_le (Nat.le_mul_of_pos_right _ wp)
  have pos : 0<X := by dsimp only [X];omega
  have form : X+1=2^e*w := Nat.sub_add_cancel power.le
  have normalized : 2^h*w=2^(c+q-p)*(2^(e-c)*w) := by
    rw [←Nat.mul_assoc,←pow_add,show c+q-p+(e-c)=h by dsimp only [e];omega]
  have divide : (2^h*w)/2^(c+q-p)=2^(e-c)*w := by
    rw [normalized,Nat.mul_div_cancel_left _ (by positivity : 0<2^(c+q-p))]
  have id : 2^e*w=2^c*(2^(e-c)*w) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le wide]
  have early : T^[c] X=3^c*((2^h*w)/2^(c+q-p))-1 := by
    dsimp only [X];rw [id,divide,signedFive_adaptive_odd_run _ _ (Nat.mul_pos (by positivity) wp)]
  have top : T^[e] X=3^e*w-1 := signedFive_adaptive_odd_run e w wp
  have compare : cash<X ∨ c≤N := by
    by_cases fit : c≤N
    · exact .inr fit
    · have above : h<e := by dsimp only [e,N] at fit ⊢;omega
      have mul:=Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) above) wp
      exact .inl (by omega)
  have offset : (e-c)+N=h+d := by dsimp only [e,N];omega
  have result:=wallet (d:=d+r) pos (show 2^e∣X+1 from ⟨w,form⟩) wide
    (by omega) (show N≤c+(d+r) by dsimp only [N];omega) compare
  rw [offset,top,early] at result
  exact result

#print axioms wallet
#print axioms neighbour
end CollatzConjecture.OriginalPostCrestWalletRollback
