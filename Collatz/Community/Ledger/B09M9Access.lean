import Collatz.Community.Ledger.B09M9Descent

/-! A backward comparison for arbitrary valuations and a way to use
an independent interval theorem on either or both B09 arms. -/
namespace CollatzConjecture.B09M9Access
open Function AdjacentSmoothTransport B09ShiftRank B09M9Descent
set_option autoImplicit false
set_option maxHeartbeats 1600000

def Interval (P : ℕ → Prop) (H : ℕ) :=
  ∀ q : ℕ, 0<q → 48*q<H → (P q ↔ P 1)

def Lift (H y q : ℕ) := ∃ k d : ℕ, 2^d*y+1=3^(k+2)*q ∧
    (2^k*q)%9=1 ∧ rank (2^k*q)<H

def Reaches (H z : ℕ) := ∃ y q u v : ℕ, shortcutStep^[u] z=shortcutStep^[v] y ∧
    0<q ∧ 48*q<H ∧ (y=q ∨ Lift H y q)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem transform {q y k d : ℕ} (eq : 2^d*y+1=3^(k+2)*q) :
    Q P (2^k*q) ↔ (P q ↔ P y) := by
  unfold Q
  have e : 9*(2^k*q)=2^k*(9*q) := by ring
  have t : 3^k*(9*q)=2^d*y+1 := by rw [eq,pow_add];ring
  rw [shortcutLabel_two_pow_mul inv,e,shortcutLabel_two_pow_mul_sub_one inv,t,
    Nat.add_sub_cancel,shortcutLabel_two_pow_mul inv]

theorem access {H z : ℕ} (below : Below P H) (interval : Interval P H)
    (ok : Reaches H z) : P z ↔ P 1 := by
  obtain ⟨y,q,u,v,e,p,l,g⟩ := ok
  have r := invariantLabel_iterate inv u z
  rw [e,←invariantLabel_iterate inv v y] at r
  refine r.trans (Iff.trans ?_ (interval q p l))
  rcases g with rfl|⟨k,d,t,m,c⟩
  · rfl
  have b : H ≤ rank H := by unfold rank;split <;> omega
  exact ((transform inv t).mp (below _ (by positivity) m (by omega))).symm

theorem strict {j : ℕ} (f : ¬Q P (b9 j)) (s : Below P (b9 j) → Interval P (b9 j))
    (l : Reaches (b9 j) (48340+59049*j)) (r : Reaches (b9 j) (48341+59049*j)) :
    Lower P j := by
  apply descent f
  intro b
  rw [nine inv]
  delta Near
  rw [show 1+(48339+59049*j)=48340+59049*j by omega,
    show 2+(48339+59049*j)=48341+59049*j by omega]
  exact (access inv b (s b) l).trans (access inv b (s b) r).symm

omit inv in
theorem easy {H y : ℕ} (r : y%486=199) (h : 48*(8*y+1)<27*H) : Reaches H y := by
  let q := 59+144*(y/486)
  refine ⟨y,q,0,0,rfl,by unfold q;omega,by unfold q;omega,.inr ⟨1,3,by unfold q;omega,
    by unfold q;omega,?_⟩⟩
  have g := B09M9Descent.low (x:=118) (y:=288) (y/486) (by decide)
  rw [show 118+288*(y/486)=2^1*q by unfold q;omega] at g
  rw [g]
  unfold q
  omega

end CollatzConjecture.B09M9Access
