import Collatz.Community.Ledger.WalletNestedFiniteGap
namespace CollatzConjecture.WalletNestedOptimalDepth
open WalletNestedExactSlope (a b N E Realized W)
open WalletCriticalSampleCheck (Row axis)
open WalletNestedSeed (donor Ball suffix)
open WalletPumpedContacts (clock value)
local notation "T" => shortcutStep
def minimum : Row→ℕ | .r29=>54 | .r40=>33 | .k24=>28

theorem monotone {z g m d} (ok:N z g m≤E z m) (le:m≤d):N z g d≤E z d:=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le le
  have price:N z g (m+v)=N z g m*2^v:=by
    unfold N;rw [show g+(m+v)+a z=g+m+a z+v by omega,pow_add]
  have den:E z (m+v)=E z m*3^v:=by
    unfold E;rw [show m+v+b z=m+b z+v by omega,pow_add]
  rw [price,den];exact Nat.mul_le_mul ok (Nat.pow_le_pow_left (by decide) v)

theorem slope_zero (z:Row) (m:ℕ):N z 0 m≤E z m ↔ minimum z≤ m:=by
  have first:N z 0 (minimum z)≤E z (minimum z):=by cases z <;> decide +kernel
  have prev:E z (minimum z-1)<N z 0 (minimum z-1):=by cases z <;> decide +kernel
  refine ⟨fun ok=>?_,monotone first⟩
  by_contra! no
  exact prev.not_ge (monotone ok (by omega))

theorem zero {z m R t} (ball:Ball z m R) (hit:Realized z m R t):
    donor t<W*axis z R ↔ minimum z≤ m:=by
  by_cases enough:minimum z≤ m
  · have good:=WalletNestedExactSlope.pays (g:=0) hit ((slope_zero _ _).2 enough)
    exact ⟨fun _=>enough,fun _=>by simpa using good⟩
  · have cap:minimum z≤54:=by cases z <;> decide
    have small:=WalletNestedFiniteGap.finite (g:=0) (by omega:m<10^12) ball hit
    simpa only [pow_zero,one_mul,slope_zero] using small

theorem membership (z:Row) (R:ℕ):
    (∃ m t,Ball z m R ∧ Realized z m R t ∧ donor t<W*axis z R) ↔ Ball z (minimum z) R:=by
  constructor
  · rintro ⟨m,t,b,h,c⟩
    exact WalletNestedSeed.nested ((zero b h).mp c) b
  · intro b
    obtain ⟨t,h,_⟩:=WalletNestedSeed.chart z b
    exact ⟨_,t,b,h,(zero b h).mpr le_rfl⟩

theorem ticket_data {z R} (ball:Ball z (minimum z) R):∃t,
    donor t<W*axis z R ∧ ∀b,T^[169+minimum z+suffix z] (value b (donor t))=T^[clock z] (value b (axis z R)):=by
  obtain ⟨t,h,dyn⟩:=WalletNestedSeed.chart z ball
  exact ⟨t,(zero ball h).mpr le_rfl,dyn⟩

#print axioms zero
#print axioms membership
#print axioms ticket_data
end CollatzConjecture.WalletNestedOptimalDepth
