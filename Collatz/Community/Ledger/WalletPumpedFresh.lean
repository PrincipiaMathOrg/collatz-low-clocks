import Collatz.Community.Ledger.WalletPumpedPhysical
import Collatz.Community.Ledger.WalletTernaryTables
import Collatz.Community.Ledger.WalletCriticalSampleRows
namespace CollatzConjecture.WalletPumpedFresh
open WalletCriticalSampleCheck (Row Sheet axis A S)
open WalletTernaryPorts (Cell)
def row (b:Bool):Row:=if b then .r40 else .r29
def modulus (b:Bool):ℕ:=if b then 81 else 243
def addr (b:Bool):ℕ:=if b then 65 else 133
def valid (b:Bool) (e:Cell):Bool:=decide (modulus b∣e.m ∧ e.r%modulus b≠addr b)
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem ternary_check (b:Bool):(WalletTernaryTables.book b).all (valid b)=true:=by cases b <;> decide +kernel
theorem ternary {b R} (hit:WalletPumpedPhysical.location (row b) R) {e:Cell} (mem:e∈WalletTernaryTables.book b): R%e.m≠e.r:=by
  have address:R%modulus b=addr b:=by cases b <;> exact hit
  obtain ⟨div,neq⟩:=of_decide_eq_true (List.all_eq_true.mp (ternary_check b) e mem)
  intro eq
  apply neq
  rw [←eq,Nat.mod_mod_of_dvd _ div,address]
def dyad (b:Bool):List Sheet:= if b then WalletCriticalSampleRows.r40 else WalletCriticalSampleRows.r29
def validDyad (e:Sheet):Bool:=decide (8≤e.d ∧ e.r%256≠0)
theorem dyad_check (b:Bool):(dyad b).all validDyad=true:=by cases b <;> decide +kernel
theorem binary {b R} (hit:R%256=0) {e:Sheet} (mem:e∈dyad b) (u:ℕ):R≠e.r+2^e.d*u:=by
  obtain ⟨width,neq⟩:=of_decide_eq_true (List.all_eq_true.mp (dyad_check b) e mem)
  have div:256∣2^e.d:=Nat.pow_dvd_pow 2 width
  obtain ⟨v,eq⟩:=div
  intro same;apply neq
  rwa [same,eq,Nat.mul_assoc,Nat.add_mul_mod_self_left] at hit
theorem distinct {z z':Row} {t u:ℕ} (same:axis z t=axis z' u):z=z':=by
  cases z <;> cases z' <;> first | rfl | (norm_num [axis,A,S] at same;omega)
theorem injective (z:Row):Function.Injective (axis z):=by
  intro x y same
  have pos:0<S z:=by cases z <;> decide
  exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel same)
def sheet : Row→List Sheet
  | .r29=>WalletCriticalSampleRows.r29
  | .r40=>WalletCriticalSampleRows.r40
  | .k24=>WalletCriticalSampleRows.k24
def Visible (x:ℕ):Prop:=(∃ b t,x=axis (row b) t ∧ ∃e∈WalletTernaryTables.book b,t%e.m=e.r) ∨
  (∃t,x=axis .k24 t) ∨ ∃z e,e∈sheet z ∧ ∃u,x=axis z (e.r+2^e.d*u)
theorem omitted {b R} (lo:WalletPumpedPhysical.location (row b) R) (bi:R%256=0):
    ¬Visible (axis (row b) R):=by
  rintro (⟨s,t,eq,e,mem,hit⟩|⟨t,eq⟩|⟨z,e,mem,u,eq⟩)
  · have tag:=distinct eq
    have same:b=s:=by cases b <;> cases s <;> first | rfl | contradiction
    subst s
    have sameR:=injective _ eq
    subst t;exact ternary lo mem hit
  · have same:=distinct eq
    cases b <;> contradiction
  · have same:=distinct eq
    subst z
    have mem':e∈dyad b:=by cases b <;> exact mem
    exact binary bi mem' u (injective _ eq)
#print axioms omitted
#print axioms ternary
#print axioms binary
#print axioms distinct
end CollatzConjecture.WalletPumpedFresh
