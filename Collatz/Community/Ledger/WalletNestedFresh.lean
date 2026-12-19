import Collatz.Community.Ledger.WalletNestedSeed
import Collatz.Community.Ledger.WalletPumpedFresh
namespace CollatzConjecture.WalletNestedFresh
open WalletPumpedFresh (row dyad Visible injective distinct binary)
open WalletCriticalSampleCheck (axis)
open WalletTernaryPorts (Cell)
open WalletNestedSeed (Ball target suffix w)
def addr (b:Bool):ℕ:=if b then 150 else 20
def base (b:Bool) (R:ℕ):ℕ:=(w (row b) true+1)+2^(suffix (row b))*R
def valid (b:Bool) (e:Cell):Bool:=decide (729 ∣ e.m ∧ e.r%729 ≠ addr b)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
theorem phase {b m R} (hit:Ball (row b) m R):R%729=addr b:=by
  have factor:target (row b) false R+1=27*base b R:=by
    cases b <;> simp [target,base,w,row,WalletNestedSeed.stride,
      WalletNestedSeed.gain,suffix] <;> ring
  have smallPower:3^9 ∣ target (row b) false R+1:=dvd_trans (Nat.pow_dvd_pow 3 (by omega:9≤89+m)) hit
  rw [factor] at smallPower
  have div:729∣base b R:=by
    obtain ⟨i,eq⟩:=smallPower
    exact ⟨i,by omega⟩
  have eq:base b (R%729)≡base b R [MOD 729]:=
    Nat.ModEq.add_left _ ((Nat.mod_modEq ..).mul_left _)
  change base b (R%729)%729=base b R%729 at eq
  have finite (i:Fin 729):base b i%729=0 → (i:ℕ)=addr b:=by
    revert i;cases b <;> decide +kernel
  exact finite ⟨R%729,Nat.mod_lt _ (by decide)⟩ (eq.trans (Nat.mod_eq_zero_of_dvd div))
theorem ternary_check (b:Bool):(WalletTernaryTables.book b).all (valid b)=true:=by cases b <;> decide +kernel
theorem omitted {b m R} (lo:Ball (row b) m R) (bi:R%256=0):¬Visible (axis (row b) R):=by
  rintro (⟨s,t,eq,e,mem,hit⟩|⟨t,eq⟩|⟨z,e,mem,u,eq⟩)
  · have tag:=distinct eq
    have same:b=s:=by cases b <;> cases s <;> first | rfl | contradiction
    subst s
    have sameR:=injective _ eq
    subst t
    obtain ⟨dv,ne⟩:=of_decide_eq_true (List.all_eq_true.mp (ternary_check b) e mem)
    apply ne
    rw [←hit,Nat.mod_mod_of_dvd _ dv,phase lo]
  · have same:=distinct eq
    cases b <;> contradiction
  · have same:=distinct eq
    subst z
    have mem':e∈dyad b:=by cases b <;> exact mem
    exact binary bi mem' u (injective _ eq)
#print axioms phase
#print axioms omitted
end CollatzConjecture.WalletNestedFresh
