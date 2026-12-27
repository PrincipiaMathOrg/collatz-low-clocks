import Mathlib.Tactic
namespace CollatzConjecture.WalletPositiveFareFloor
/-- A signed shifted shortcut path carrying clocks, ordinary odd count and endpoints. -/
inductive Path : ℕ → ℕ → ℤ → ℤ → Prop
  | nil (x:ℤ) : Path 0 0 x x
  | odd {j h x y z} : Path j h x y → 2*z=3*y → Path (j+1) (h+1) x z
  | even {j h x y z} : Path j h x y → 2*z=y+1 → Path (j+1) h x z
theorem nonpos {j h x y} (p:Path j h x y) (hx:x≤0):y≤0:=by
  induction p with
  | nil=>exact hx
  | odd p eq ih=>have:=ih;omega
  | even p eq ih=>have:=ih;omega
theorem numer {j h x y} (p:Path j h x y):(3:ℤ)^h*x≤2^j*y:=by
  induction p with
  | nil=>simp
  | @odd j h x y z p eq ih=>
    rw [pow_succ,pow_succ]
    have q:=mul_le_mul_of_nonneg_left ih (by decide:0≤(3:ℤ))
    linear_combination q-2^j*eq
  | @even j h x y z p eq ih=>
    rw [pow_succ]
    have pos:0≤(2:ℤ)^j:=by positivity
    linear_combination ih-2^j*eq+pos
theorem stock_floor {j h n y} (p:Path j h ((3199029554:ℤ)+3^19*n) y) (hy:0<y):
    (3:ℤ)^h*874506620≤2^j*y:=by
  have pos:0<(3199029554:ℤ)+3^19*n:=by
    by_contra! no
    exact (not_lt_of_ge (nonpos p no)) hy
  have lb:(874506620:ℤ)≤3199029554+3^19*n:=by omega
  exact (mul_le_mul_of_nonneg_left lb (by positivity)).trans (numer p)
theorem positive_period {j h x} (p:Path j h x x) (pos:0<x) (len:0<j):(3:ℤ)^h<2^j:=by
  have bound:=numer p
  have le:(3:ℤ)^h≤2^j:=by
    by_contra! no
    exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_right no pos)
  apply lt_of_le_of_ne le
  intro eq
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:j≠0)
  obtain ⟨v,hv⟩:=(show Odd ((3:ℤ)^h) from (by decide:Odd (3:ℤ)).pow)
  rw [pow_succ] at eq
  omega
#print axioms positive_period
#print axioms stock_floor
end CollatzConjecture.WalletPositiveFareFloor
