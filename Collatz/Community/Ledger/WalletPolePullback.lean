import Mathlib
namespace CollatzConjecture.WalletPolePullback
theorem canonical (x s a m : ℕ) (cop : s.Coprime m) (am : a < m) :
    ∃ b, b < m ∧ ∀ t, ∃ v, x+s*(b+m*t)=a+m*v := by
  obtain ⟨c,hx,ha⟩:=Nat.chineseRemainder cop x a
  let C:=s*m*(x+1)+c
  have sp : 0<s ∨ m=1 := by
    by_cases hh : s=0
    · right;simpa [hh] using cop
    · left;omega
  rcases sp with sp|hm
  · have mp : 0 < m := by omega
    have high : x≤C := by
      have := Nat.le_mul_of_pos_left (x+1) (by positivity : 0<s*m)
      dsimp [C];omega
    have hc : C ≡ c [MOD s*m] := Nat.ModEq.modulus_mul_add
    have cx:=((hc.of_dvd (dvd_mul_right _ _)).trans hx)
    have ca:=((hc.of_dvd (dvd_mul_left _ _)).trans ha)
    obtain ⟨z,ez⟩:=(Nat.modEq_iff_exists_eq_add high).mp cx.symm
    rw [ez] at ca
    let b:=z%m
    have bb : b < m := Nat.mod_lt _ mp
    have zm : b ≡ z [MOD m] := Nat.mod_modEq _ _
    have bm : x+s*b ≡ a [MOD m] := ((zm.mul_left s).add_left x).trans ca
    have lt : a≤x+s*b := by
      change (x+s*b)%m=a%m at bm
      rw [Nat.mod_eq_of_lt am] at bm
      exact bm ▸ Nat.mod_le _ _
    obtain ⟨v,ev⟩:=(Nat.modEq_iff_exists_eq_add lt).mp bm.symm
    refine ⟨b,bb,?_⟩
    intro t
    refine ⟨v+s*t,?_⟩
    calc
      _ = x+s*b+m*(s*t) := by ring
      _ = _ := by rw [ev];ring
  · subst m
    have az : a=0 := by omega
    refine ⟨0,by decide,?_⟩
    intro t;exact ⟨x+s*t,by simp [az]⟩

theorem price {K D G X B : ℕ} (kp : 0<K) (_gp : 0<G) (sale : G*D<X)
    (budget : K*X≤G*B) : K*D<B := by
  apply Nat.lt_of_mul_lt_mul_left (a:=G)
  calc
    _ = K*(G*D) := by ring
    _ < K*X := Nat.mul_lt_mul_of_pos_left sale kp
    _ ≤ _ := budget
#print axioms canonical
#print axioms price
end CollatzConjecture.WalletPolePullback
