import Collatz.Ledger.PowerMidpointMass
import Collatz.Community.Ledger.WalletThickOrbitBasins

/-!
# One binary cylinder gives a full centered window

Choose its center in the 2 mod 3 class. This both ensures that its
image is a ternary unit and gives the exact odd preimage needed for
eventual tripling.
-/
namespace CollatzConjecture.PowerWindowCenter
open PowerPairTransfer (Inv)
open WalletWholeWindow (T)
set_option maxHeartbeats 24000000
set_option maxRecDepth 45000

variable {P : ℕ → Prop} {m R : ℕ}

def Window (P : ℕ → Prop) (R n : ℕ) :=
  ∀ j, j ≤ n+R → n ≤ j+R → P j

theorem self (p : Window P R m) : P m := p _ (by omega) (by omega)

theorem next_value (h : 0 < R) (p : Window P R m) : P (m+1) :=
  p _ (by omega) (by omega)

theorem moved (inv : Inv P) (n d : ℕ) : P n ↔ P (T^[d] n) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inv _)

theorem lift (inv : Inv P) (n d : ℕ) : P (2^d*n) ↔ P n := by
  simpa only [WalletWholeWindow.halves] using moved inv (2^d*n) d

theorem center (inv : Inv P) (R : ℕ) :
    ∃ d t k A : ℕ, (¬3∣A) ∧ ∀ n,
      (P (2^d*n+(3*t+2)) ↔ P (3^k*n+A)) ∧
      (P (2^d*n+(3*t+2)) → Window P R (2^d*n+(3*t+2))) := by
  obtain ⟨d,s,_,_,win⟩:=WalletWholeWindow.extend (2*R+2) 0 0
  let t:=(s+R)/3
  let r:=3*t+2
  have lo : s+R ≤ r := by dsimp [t,r]; omega
  have hi : r ≤ s+R+2 := by dsimp [t,r]; omega
  have un : ¬3∣T^[d] r := by
    intro e
    have v:=(WalletWholeWindow.endpoint d r e).1
    unfold r at v
    omega
  refine ⟨d,t,shortcutOddCount d r,T^[d] r,un,?_⟩
  intro n
  have common (u : ℕ) (a : s+2^d*n ≤ u) (b : u ≤ s+2^d*n+(2*R+2)) :
      T^[d] u=T^[d] (s+2^d*n) := by
    obtain ⟨j,h⟩:=Nat.exists_eq_add_of_le a
    rw [h]
    exact win j (by omega) n
  change (P (2^d*n+r) ↔ P (3^shortcutOddCount d r*n+T^[d] r)) ∧
      (P (2^d*n+r) → Window P R (2^d*n+r))
  constructor
  · rw [Nat.add_comm (2^d*n),moved inv (r+2^d*n) d]
    unfold T
    rw [shortcutIterate_add_pow,shortcutSlope_eq_three_pow,Nat.add_comm (3^shortcutOddCount d r*n)]
  intro p j a b
  apply (moved inv j d).mpr
  rw [common j (by omega) (by omega),←common (2^d*n+r) (by omega) (by omega)]
  exact (moved inv _ d).mp p

theorem restore (k A b : ℕ) (h : ¬3 ∣ A) (w : ¬3 ∣ b) :
    ∃ e u, 3^k*u+A=2^e*b := by
  obtain ⟨e,lo,eq⟩:=WalletTernaryPower.scaled k A b A (.inr h) w
  have p : 0 < b := by omega
  have g : A ≤ 2^e*b := by
    have z : e < 2^e := Nat.lt_two_pow_self
    exact (lo.trans z.le).trans (Nat.le_mul_of_pos_right _ p)
  obtain ⟨u,v⟩:=(Nat.modEq_iff_dvd' g).mp eq.symm
  exact ⟨e,u,by omega⟩

#print axioms self
#print axioms next_value
#print axioms moved
#print axioms lift
#print axioms center
#print axioms restore
end CollatzConjecture.PowerWindowCenter
