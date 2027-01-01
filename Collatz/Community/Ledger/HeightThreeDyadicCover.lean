import Collatz.Community.Ledger.PureExitSandwich
import Collatz.Community.Ledger.TowerParityPrefixCount
namespace CollatzConjecture.HeightThreeDyadicCover
open Function
set_option maxHeartbeats 1400000

def accepts (n j : ℕ) : Prop :=
  let r := j % 2^(100*n)
  2^(98*n) ≤ r ∧ shortcutOddCount (100*n) (35+81*r) ≤ 60*n ∧
    shortcutOddCount (100*n) (2780+6561*r) ≤ 60*n

instance (n j : ℕ) : Decidable (accepts n j) := by unfold accepts; infer_instance

theorem periodic (n j q : ℕ) : accepts n (j+2^(100*n)*q) ↔ accepts n j := by
  simp [accepts,Nat.add_mul_mod_self_left]

theorem arms (j : ℕ) :
    shortcutStep^[6] (244+576*j)=35+81*j ∧
    shortcutStep^[6] (9*(244+576*j)-1)=2780+6561*j := by
  constructor
  · rw [show 576*j=2^6*(9*j) by ring,shortcutIterate_add_pow,
      show shortcutStep^[6] 244=35 by decide,show shortcutSlope 6 244=9 by decide]
    ring
  · rw [show 9*(244+576*j)-1=2195+2^6*(81*j) by omega,shortcutIterate_add_pow,
      show shortcutStep^[6] 2195=2780 by decide,show shortcutSlope 6 2195=81 by decide]
    ring

private theorem count_eq (h x : ℕ) : PureExitOdds.odds h x=shortcutOddCount h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => simp only [PureExitOdds.odds,shortcutOddCount,ih,Nat.add_comm]

private theorem cash_factor (n : ℕ) (large : 256≤n) :
    2^500*16*2^(2*n)*3^(60*n)≤2^(100*n) := by
  have base:=Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)^4*3^60≤2^100) n
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at base
  have room : (2:ℕ)^500*16*2^(2*n) ≤ 2^(4*n) := by
    rw [show (16:ℕ)=2^4 by decide,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_right _ room).trans base

theorem endpoint (n x b : ℕ) (large : 256≤n) (floor : 2^(98*n)≤b)
    (start : x≤12*b) (count : shortcutOddCount (100*n) x≤60*n) :
    2^500*shortcutStep^[100*n] x<b := by
  let M := 2^(100*n)
  let q := x/M+1
  let A := 3^PureExitOdds.odds (100*n) x
  let E := 2^(2*n)
  have mp : 0<M := Nat.two_pow_pos _
  have ep : 0<E := Nat.two_pow_pos _
  have rem:=Nat.mod_add_div x M
  have small:=Nat.mod_lt x mp
  have qgt : x<M*q := by dsimp [q]; rw [Nat.mul_add,Nat.mul_one];omega
  have prod : M*q≤x+M := by dsimp [q];rw [Nat.mul_add,Nat.mul_one];omega
  have Me : M=E*2^(98*n) := by unfold M E;rw [←pow_add];congr 1;omega
  have mb : M≤E*b := Me.le.trans (Nat.mul_le_mul_left E floor)
  have size : M*q≤(16*E)*b := calc
    _ ≤ x+M := prod
    _ ≤ 12*b+E*b := Nat.add_le_add start mb
    _ = (12+E)*b := by ring
    _ ≤ _ := Nat.mul_le_mul_right b (by omega)
  have ap : A≤3^(60*n) := Nat.pow_le_pow_right (by decide) ((count_eq _ _).le.trans count)
  have price : 2^500*A*(16*E)≤M := calc
    _ = (2^500*16*E)*A := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ap
    _ ≤ _ := cash_factor n large
  have out:=PureExitSandwich.up (100*n) x q qgt
  have lim : M*(2^500*shortcutStep^[100*n] x)<M*b := calc
    _ < M*(2^500*(A*q)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left out (by positivity)) mp
    _ = (2^500*A)*(M*q) := by ring
    _ ≤ (2^500*A)*((16*E)*b) := Nat.mul_le_mul_left _ size
    _ = (2^500*A*(16*E))*b := by ring
    _ ≤ M*b := Nat.mul_le_mul_right b price
  exact Nat.lt_of_mul_lt_mul_left lim

private theorem remainder (h a d j : ℕ) :
    shortcutOddCount h (a+d*j)=shortcutOddCount h (a+d*(j%2^h)) := by
  rw [←shortcutOddCount_mod_pow h (a+d*j),←shortcutOddCount_mod_pow h (a+d*(j%2^h))]
  congr 1
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem prices {n j : ℕ} (large : 256≤n) (yes : accepts n j) :
    2^500*shortcutStep^[100*n] (35+81*j)<244+576*j ∧
    2^500*shortcutStep^[100*n] (2780+6561*j)<244+576*j := by
  obtain ⟨low,l,r⟩ := yes
  have floor : 2^(98*n)≤244+576*j := (low.trans (Nat.mod_le ..)).trans (by omega)
  exact ⟨endpoint n _ _ large floor (by omega) ((remainder _ _ _ _).le.trans l),
    endpoint n _ _ large floor (by omega) ((remainder _ _ _ _).le.trans r)⟩

#print axioms prices
end CollatzConjecture.HeightThreeDyadicCover
