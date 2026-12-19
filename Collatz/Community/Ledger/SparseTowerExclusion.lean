import Collatz.Community.Ledger.SparseTowerLast
import Collatz.Community.Ledger.SparseFrontTower
namespace CollatzConjecture.SparseTowerExclusion
open SparseReverseBlocks SparseFrontTower Function
open TriplingSparseSignedPrefix
open TriplingSparseWitness (tower_prefix)
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

theorem cast_odds (g y : ℕ) : oddCount g y=shortcutOddCount g y := by
  induction g generalizing y with
  | zero => rfl
  | succ g ih =>
    rw [oddCount,shortcutOddCount,cast_step,ih]
    simp only [Nat.even_iff]
    split <;> split <;> omega

theorem along {k L j : ℕ} (l : j≤L) (div : 2^L∣tower k) :
    2^j*(Z k j+1)=6*tower k*3^j := by
  obtain ⟨u,eq⟩:=div
  have up : 0<u := by
    by_contra! bad
    rw [show u=0 by omega,mul_zero] at eq;unfold tower at eq;omega
  unfold Z
  rw [foot,eq,show 6*(2^L*u)=2^L*(6*u) by ring,tower_prefix j L _ l (by omega),
    Nat.sub_add_cancel (by have : 0<3^j*(2^(L-j)*(6*u)) := by positivity
                           omega)]
  calc
    _ = 6*(2^j*2^(L-j)*u)*3^j := by ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le l];ring

theorem exclude {H k L j m y : ℕ} (tern : 3^H∣k) (big : 10≤L)
    (div : 2^L∣tower k) (l : j≤L) (yp : 0<y)
    (allowed : y≤buyer k ∨ (y<9*buyer k-1 ∧ y%16=9))
    (hit : shortcutStep^[m] y=Z k j) :
    H+j+6 < shortcutOddCount m y := by
  by_contra! sm
  have topEq:=along l div
  rw [←hit] at topEq
  have a : (2:ℤ)^j*(step^[m] (y:ℤ)+1)=6*(tower k:ℤ)*3^j := by
    rw [cast_iter];exact_mod_cast topEq
  obtain ⟨r,hr⟩:=tern
  have ph : tower k=17+3^(H+5)*r := by unfold tower;rw [hr,pow_add];ring
  have t : 1024≤tower k := (show 2^10≤2^L from Nat.pow_le_pow_right (by decide) big).trans
    (Nat.le_of_dvd (by unfold tower;omega) div)
  have b : 27*buyer k+2=16*tower k := by unfold buyer tower;omega
  have cheap : (y:ℤ)≤buyer k ∨ ((y:ℤ)≤9*(buyer k:ℤ)-1 ∧ (y:ℤ)%16=9) := by omega
  have done:=SparseTowerLast.only_self (g:=m) (i:=j) (t:=(tower k : ℤ)) (B:=(buyer k : ℤ)) (H:=H) (r:=(r:ℤ)) (by omega)
    (by omega : 0<(y:ℤ)) (by exact_mod_cast ph) (by omega)
    (by rw [cast_odds];exact sm) cheap a
  unfold buyer at *;omega

def Entry (B y : ℕ) : Prop :=
  y=B ∨ ∃ c, 0<c ∧ (y=c ∨ y=9*c-1) ∧
    ((c%144=10 ∧ c<B) ∨ 9*196609*c<B)

theorem last {H k L j m y : ℕ} (tern : 3^H∣k) (big : 10≤L)
    (div : 2^L∣tower k) (l : j≤L) (buy : Entry (buyer k) y)
    (hit : shortcutStep^[m] y=Z k j) : H+j+6 < shortcutOddCount m y := by
  have bp : 0<buyer k := by unfold buyer;omega
  apply exclude tern big div l _ _ hit
  · rcases buy with e|⟨c,_,hc,_⟩ <;> omega
  rcases buy with e|⟨c,_,hc,fees⟩
  · exact .inl e.le
  rcases fees with ⟨a,b⟩|f
  · have ty : c%16=10 := by omega
    omega
  omega

#print axioms along
#print axioms exclude
#print axioms last
end CollatzConjecture.SparseTowerExclusion
