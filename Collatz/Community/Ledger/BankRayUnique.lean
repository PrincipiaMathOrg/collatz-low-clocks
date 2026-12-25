import Collatz.Community.Ledger.BankRayCoordinate
import Collatz.Community.Ledger.BankRayIntervals

namespace CollatzConjecture.BankRayUnique
open BankOriginalPurchases BankRayCoordinate BankRayIntervals
set_option maxHeartbeats 3000000

private theorem simplify_scale {p x y m u : ℕ} (pos : 0 < p) (j : u*2 ≡ 1 [MOD m])
    (h : p*(2*x) ≡ p*(2*y) [MOD p*m]) : x ≡ y [MOD m] := by
  unfold Nat.ModEq at h
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h
  have E : 2*x ≡ 2*y [MOD m] := Nat.eq_of_mul_eq_mul_left pos h
  have H := E.mul_left u
  rw [← mul_assoc,← mul_assoc] at H
  simpa only [one_mul] using ((j.mul_right x).symm.trans H).trans (j.mul_right y)

private theorem half : 8338590849833285*2 ≡ 1 [MOD L] := by decide +kernel

theorem shrink {i : Fin 5} {k n a z : ℕ} (ha : Accepted n a)
    (x : CRT (families i) k n a z) :
    let f := families i
    2^k*Y f z ≡ g f k*(2*value n a) [MOD g f k*L] := by
  have hn : 14 ≤ n := by rcases ha with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  apply ((coordinate i k n a z).mp x).of_dvd
  rw [T]
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 (show 34 ≤ n+20 by omega))

theorem ordered {i : Fin 5} {k d n m a b z : ℕ} (ha : Accepted n a) (hb : Accepted m b)
    (x : CRT (families i) k n a z) (y : CRT (families i) (k+d) m b z) :
    n=m ∧ a=b ∧ d=0 := by
  let f := families i
  have E := (shrink ha x).mul_left (2^d)
  have F := shrink hb y
  have gg : g (families i) (k+d) = g (families i) k*3^d := by
    unfold g
    rw [← pow_add,add_assoc]
  dsimp only at F
  rw [gg,pow_add 2 k d,mul_comm (2^k),mul_assoc (2^d)] at F
  have dv : g f k*L ∣ g f k*3^d*L := by exact ⟨3^d,by ring⟩
  have H := E.symm.trans (F.of_dvd dv)
  have R : g f k*(2*(2^d*S n a)) ≡ g f k*(2*(3^d*S m b)) [MOD g f k*L] := by
    change 2^d*(g f k*(2*S n a)) ≡ g f k*3^d*(2*S m b) [MOD g f k*L] at H
    convert H using 1 <;> ring
  exact separate ha hb (simplify_scale (by unfold g; positivity) half R)

theorem same {i : Fin 5} {k j n m a b z : ℕ} (ha : Accepted n a) (hb : Accepted m b)
    (x : CRT (families i) k n a z) (y : CRT (families i) j m b z) :
    n=m ∧ a=b ∧ k=j := by
  rcases Nat.le_total k j with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨e,u,rfl⟩ := ordered ha hb x y
    exact ⟨e,u,rfl⟩
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨e,u,rfl⟩ := ordered hb ha y x
    exact ⟨e.symm,u.symm,rfl⟩

theorem unique {i : Fin 5} {t u n m a b z : ℕ} (ha : Accepted n a) (hb : Accepted m b)
    (x : CRT (families i) (phase (families i) n t) n a z)
    (y : CRT (families i) (phase (families i) m u) m b z) :
    n=m ∧ a=b ∧ t=u := by
  obtain ⟨rfl,e,h⟩ := same ha hb x y
  exact ⟨rfl,e,Nat.add_left_cancel h⟩

#print axioms unique
end CollatzConjecture.BankRayUnique
