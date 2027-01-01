import Collatz.Community.Ledger.ShortcutBasics

/-! A finite multiplicative crossing with a uniform correction term.
The slope test works for each individual starting value. -/
namespace CollatzConjecture.B09M9Crossing
open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem correction (x B G n : ℕ)
    (early : ∀ i, i<n → G*2^i ≤ B*3^(shortcutOddCount i x)) :
    3*(G*2^n)*shortcutStep^[n] x ≤ 3^(shortcutOddCount n x)*(3*G*x+n*B) := by
  induction n with
  | zero => simp [shortcutOddCount]
  | succ n ih =>
    have h := ih (fun i hi => early i (by omega))
    have prev := early n (by omega)
    let y := shortcutStep^[n] x
    rw [iterate_succ_apply',shortcutOddCount_succ_last,pow_succ,pow_add]
    by_cases even : y%2=0
    · have st : 2*shortcutStep y=y := by rw [shortcutStep_of_mod_two_eq_zero even];omega
      change 3*(G*(2^n*2))*shortcutStep y ≤ 3^shortcutOddCount n x*3^(y%2)*_
      rw [even,pow_zero,mul_one,show 3*(G*(2^n*2))*shortcutStep y=3*(G*2^n)*(2*shortcutStep y) by ring,st]
      exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right B (Nat.le_succ n)) _))
    have odd : y%2=1 := by omega
    have st : 2*shortcutStep y=3*y+1 := by rw [shortcutStep_of_mod_two_eq_one odd];omega
    change 3*(G*(2^n*2))*shortcutStep y ≤ 3^shortcutOddCount n x*3^(y%2)*_
    rw [odd,pow_one,show 3*(G*(2^n*2))*shortcutStep y=3*(G*2^n)*(2*shortcutStep y) by ring,st]
    calc
      _ = 3*(3*(G*2^n)*y)+3*(G*2^n) := by ring
      _ ≤ 3*(3^shortcutOddCount n x*(3*G*x+n*B))+3*(B*3^shortcutOddCount n x) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ prev)
      _ = _ := by ring

theorem drop {x B G H F D : ℕ}
    (fee : F*(3*G*x+D*B) < 3*H*B)
    (cross : ∃ n, n≤D ∧ B*3^shortcutOddCount n x ≤ G*2^n) :
    ∃ n, n≤D ∧ F*(shortcutStep^[n] x)<H := by
  classical
  let n := Nat.find cross
  obtain ⟨hn,q⟩ := Nat.find_spec cross
  have early : ∀ i, i<n → G*2^i ≤ B*3^shortcutOddCount i x := by
    intro i u
    have w := Nat.find_min cross u
    have nd : n≤D := hn
    exact le_of_not_ge (fun g => w ⟨by omega,g⟩)
  have f := correction x B G n early
  refine ⟨n,hn,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=3*(B*3^shortcutOddCount n x))
  calc
    _ ≤ 3*(G*2^n)*(F*shortcutStep^[n] x) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 q)
    _ = F*(3*(G*2^n)*shortcutStep^[n] x) := by ring
    _ ≤ F*(3^shortcutOddCount n x*(3*G*x+n*B)) := Nat.mul_le_mul_left _ f
    _ = 3^shortcutOddCount n x*(F*(3*G*x+n*B)) := by ring
    _ ≤ 3^shortcutOddCount n x*(F*(3*G*x+D*B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right B hn) _))
    _ < 3^shortcutOddCount n x*(3*H*B) := Nat.mul_lt_mul_of_pos_left fee (by positivity)
    _ = _ := by ring

theorem label {P : ℕ → Prop} (inv : ∀ m, P m ↔ P (shortcutStep m))
    {x B G H F D : ℕ} (pos : 0<x) (nz : x%3≠0)
    (known : ∀ y, 0<y → y%3≠0 → F*y<H → (P y ↔ P 1))
    (fee : F*(3*G*x+D*B) < 3*H*B)
    (cross : ∃ n, n≤D ∧ B*3^shortcutOddCount n x ≤ G*2^n) :
    P x ↔ P 1 := by
  obtain ⟨n,_,cost⟩ := drop fee cross
  have ok (m : ℕ) : 0 < shortcutStep^[m] x ∧ (shortcutStep^[m] x)%3≠0 := by
    induction m with
    | zero => exact ⟨pos,nz⟩
    | succ m ih =>
      rw [iterate_succ_apply']
      exact ⟨shortcutStep_pos ih.1,shortcutStep_mod_three_ne_zero ih.2⟩
  exact (invariantLabel_iterate inv n x).trans (known _ (ok n).1 (ok n).2 cost)

end CollatzConjecture.B09M9Crossing
