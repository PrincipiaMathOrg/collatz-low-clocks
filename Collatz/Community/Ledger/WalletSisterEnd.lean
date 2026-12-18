import Collatz.Community.Ledger.WalletSisterLock
namespace CollatzConjecture.WalletSisterEnd
open WalletWholeCalledExit (Y O)
open WalletCalledSisterCore (L M Z D)
open Row314CommonRank (parent Paid)
local notation "T" =>shortcutStep
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
def table : List (ℕ×ℕ) := [(15,4742), (18,151662), (16,29142), (13,4478), (15,13222), (20,577934), (17,3446), (16,23838), (12,1222), (18,33582), (21,1595798), (15,14526), (16,42726), (17,14114), (15,20534), (17,17630), (15,4742), (18,151662), (16,29142), (13,4478), (15,13222), (20,577934), (17,3446), (16,23838), (12,1222), (18,33582), (21,1595798), (15,14526), (16,42726), (17,14114), (15,20534), (17,17630)]
def E (t : ℕ) :=table[t%32]!
def d (t : ℕ) :=(E t).1
def a (t : ℕ) :=(E t).2
private def test (t : ℕ) : Bool :=
  decide (7≤d t ∧ d t≤21 ∧ a t<2^(d t) ∧
    ((3^(9+t))*(a t)%128=30 ∨ ((3^(9+t))*(a t)%128=82)) ∧
    T^[d t] (1+a t)=T^[d t] (1+27*a t) ∧
    shortcutSlope (d t) (1+a t)=27*shortcutSlope (d t) (1+27*a t))
private theorem good (t : ℕ) : test (t%32)=true :=by
  have chk : (List.range 32).all test=true :=by decide +kernel
  exact List.all_eq_true.mp chk _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))

private theorem period (t : ℕ) : (3:ℕ)^(9+t)≡3^(9+t%32) [MOD 128] :=by
  have p : (3:ℕ)^32≡1 [MOD 128] :=by decide +kernel
  have y:=(p.pow (t/32)).mul_left (3^(9+t%32))
  rw [one_pow,Nat.mul_one,←pow_mul,←pow_add] at y
  have e:9+t%32+32*(t/32)=9+t :=by rw [Nat.add_assoc,Nat.mod_add_div]
  rwa [e] at y

theorem bounds (t : ℕ) : 7≤d t ∧ d t≤21 ∧ a t<2^(d t) :=by
  have h:=of_decide_eq_true (good t)
  simpa only [d,a,E,Nat.mod_mod] using And.intro h.1 (And.intro h.2.1 h.2.2.1)

theorem words (t X : ℕ) (cell : X%(2^(d t))=a t) :
    T^[d t] (1+X)=T^[d t] (1+27*X) ∧
    (3^(9+t)*X%128=30 ∨ 3^(9+t)*X%128=82) :=by
  have ok:=of_decide_eq_true (good t)
  simp only [d,a,E,Nat.mod_mod] at ok
  change 7≤d t ∧ d t≤21 ∧ a t<2^(d t) ∧
    ((3^(9+t%32))*(a t)%128=30 ∨ ((3^(9+t%32))*(a t)%128=82)) ∧
    T^[d t] (1+a t)=T^[d t] (1+27*a t) ∧
    shortcutSlope (d t) (1+a t)=27*shortcutSlope (d t) (1+27*a t) at ok
  obtain ⟨dl,_,_,tr,base,slope⟩:=ok
  let k:=X/2^(d t)
  have rep:X=a t+2^(d t)*k :=by dsimp [k];rw [←cell,Nat.mod_add_div]
  constructor
  · have l:1+X=(1+a t)+2^(d t)*k :=by omega
    have r:1+27*X=(1+27*a t)+2^(d t)*(27*k) :=by rw [rep];ring
    rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow,base,slope];ring
  · have e:128∣2^(d t) :=by exact pow_dvd_pow 2 dl
    have fl:Nat.ModEq (2^(d t)) X (a t) :=by
      change X%_=a t%_
      rw [cell,Nat.mod_eq_of_lt (bounds t).2.2]
    have mod:=((period t).mul (fl.of_dvd e))
    change (3^(9+t)*X)%128=(3^(9+t%32)*a t)%128 at mod
    rwa [mod]

open private short from Collatz.Community.Ledger.WalletSoleLockPurchases
private theorem terminal (c : ℕ) (hit : c%128=30 ∨ c%128=82) :
    T^[7] (3*c-5)=T^[7] (c-10) ∧ T^[6] (3*c-5)≠T^[6] (c-10) :=by
  let k:=c/128
  have eq:c=c%128+128*k :=by dsimp [k];rw [Nat.mod_add_div]
  rcases hit with h|h
  · rw [h] at eq
    have l:3*c-5=85+384*k :=by omega
    have r:c-10=20+128*k :=by omega
    rw [l,r]
    have l6:=short (a:=85) (s:=384) (j:=6) (b:=4) (z:=18) (by decide +kernel) k
    have r6:=short (a:=20) (s:=128) (j:=6) (b:=1) (z:=6) (by decide +kernel) k
    have l7:=short (a:=85) (s:=384) (j:=7) (b:=2) (z:=9) (by decide +kernel) k
    have r7:=short (a:=20) (s:=128) (j:=7) (b:=2) (z:=9) (by decide +kernel) k
    rw [l6,r6,l7,r7];omega
  · rw [h] at eq
    have l:3*c-5=241+384*k :=by omega
    have r:c-10=72+128*k :=by omega
    rw [l,r]
    have l6:=short (a:=241) (s:=384) (j:=6) (b:=34) (z:=54) (by decide +kernel) k
    have r6:=short (a:=72) (s:=128) (j:=6) (b:=11) (z:=18) (by decide +kernel) k
    have l7:=short (a:=241) (s:=384) (j:=7) (b:=17) (z:=27) (by decide +kernel) k
    have r7:=short (a:=72) (s:=128) (j:=7) (b:=17) (z:=27) (by decide +kernel) k
    rw [l6,r6,l7,r7];omega

theorem paired (t v u : ℕ) (lift : Y v+112=3*2^(18+6*t)*u)
    (cell : (27^t*u)%(2^(d t))=a t) :
    T^[d t+(18+6*t)] (L v)=T^[d t+(18+6*t)] (M v) ∧
    T^[7+(18+6*t)] (Y v)=T^[7+(18+6*t)] (Z v) ∧
    ∀ i≤6+(18+6*t),T^[i] (Y v)≠T^[i] (Z v) :=by
  have ⟨l,m,y,z⟩:=WalletSisterLock.positions t v u lift
  obtain ⟨lo,hit⟩:=words t (27^t*u) cell
  have c:3^(9+t)*(27^t*u)=19683*(81^t*u) :=by
    rw [pow_add,show (81:ℕ)=3*27 by decide,mul_pow];ring
  rw [c] at hit
  obtain ⟨hi,ne⟩:=terminal _ hit
  constructor
  · simpa only [Function.iterate_add_apply,l,m] using (show T^[d t] (T^[18+6*t] (L v))=T^[d t] (T^[18+6*t] (M v)) by rwa [l,m])
  constructor
  · rw [Function.iterate_add_apply T 7 (18+6*t) (Y v),Function.iterate_add_apply T 7 (18+6*t) (Z v),y,z];exact hi
  · intro i le e
    have prev: T^[6+(18+6*t)] (Y v)=T^[6+(18+6*t)] (Z v) :=by
      obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le le
      rw [eq,Nat.add_comm i k,Function.iterate_add_apply,Function.iterate_add_apply,e]
    apply ne
    rwa [Function.iterate_add_apply T 6 (18+6*t) (Y v),Function.iterate_add_apply T 6 (18+6*t) (Z v),y,z] at prev

#print axioms paired
end CollatzConjecture.WalletSisterEnd
