import Collatz.Community.Ledger.WalletPositiveFareFloor
import Collatz.Community.Ledger.WalletPumpedContacts
namespace CollatzConjecture.WalletChartNaturalPorts
open WalletPositiveFareFloor (Path nonpos)
open WalletCriticalSampleCheck (Row A S axis)
open WalletPumpedContacts (clock value)
local notation "T" => shortcutStep
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
def intercept : Row → Bool → ℕ
  | .r29,false=>1426592066453 | .r29,true=>1956916415
  | .r40,false=>40125677255 | .r40,true=>120377031761
  | .k24,false=>1271515240688 | .k24,true=>2780803831384565
def slope : Row → Bool → ℕ
  | .r29,false=>847288609443 | .r29,true=>1162261467
  | .r40,false=>31381059609 | .r40,true=>94143178827
  | .k24,false=>2541865828329 | .k24,true=>5559060566555523
def owner (z:Row) (b:Bool) (R:ℕ):ℕ:=intercept z b+slope z b*R
theorem owner_eq (z:Row) (b:Bool) (R:ℕ):T^[clock z] (value b (axis z R))=owner z b R:=by
  let o:=value b (A z)
  let s:ℕ:=(if b then 9 else 1)*S z
  have shape:value b (axis z R)=o+s*R:=by
    have pos:0<A z:=by cases z <;> decide
    cases b <;> simp [value,axis,o,s,WalletDifferentSeeds.up_add _ _ pos,Nat.mul_assoc]
  rw [shape];unfold owner
  have sd:2^(clock z)∣s:=by cases z <;> cases b <;> decide
  have eq:=shortcutIterate_add_pow (clock z) o (s/2^(clock z)*R)
  rw [←Nat.mul_assoc,Nat.mul_div_cancel' sd] at eq
  rw [eq,Nat.mul_left_comm,←Nat.mul_assoc]
  have base:T^[clock z] o=intercept z b:=by cases z <;> cases b <;> decide +kernel
  have inc:s/2^(clock z)*shortcutSlope (clock z) o=slope z b:=by cases z <;> cases b <;> decide +kernel
  rw [base,inc]
theorem forward {j h y} {a:ℕ} (p:Path j h ((a:ℤ)+1) y):y=(T^[j] a:ℕ)+1:=by
  generalize hx:(a:ℤ)+1=x at p
  induction p with
  | nil=>simp [←hx]
  | @odd j h x y z p eq ih=>
    have prev:=ih hx
    rw [Function.iterate_succ_apply']
    simp only [shortcutStep,Nat.even_iff];split <;> omega
  | @even j h x y z p eq ih=>
    have prev:=ih hx
    rw [Function.iterate_succ_apply']
    simp only [shortcutStep,Nat.even_iff];split <;> omega
def neg (b:Bool):ℕ:=3199029553-3^19*(if b then 2 else 1)
def Safe (x:ℕ):Prop:=x≤2300000000 ∧ x≠1956916415
instance (x):Decidable (Safe x):=inferInstanceAs (Decidable (_ ∧ _))
theorem small_orbit {x:ℕ} (hit:x=1 ∨ x=2) (n:ℕ):T^[n] x=1 ∨ T^[n] x=2:=by
  induction n with
  | zero=>exact hit
  | succ k ih=>rw [Function.iterate_succ_apply'];rcases ih with e|e <;> rw [e] <;> decide
theorem survivors (b:Bool) (j:ℕ):Safe (T^[j] (neg b)):=by
  have finite:∀i:Fin 200,Safe (WalletDifferentPermanent.run i (neg b)):=by cases b <;> decide +kernel
  by_cases lt:j<200
  · simpa only [WalletDifferentPermanent.eqT] using finite ⟨j,lt⟩
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (by omega:200≤j)
  rw [hd,Nat.add_comm,Function.iterate_add_apply]
  have last:T^[200] (neg b)=1 ∨ T^[200] (neg b)=2:=by cases b <;> decide +kernel
  rcases small_orbit last d with e|e <;> rw [e] <;> decide
theorem owner_large (z:Row) (b:Bool) (R:ℕ):¬Safe (owner z b R):=by
  cases z <;> cases b <;> simp only [Safe,owner,intercept,slope] <;> omega
theorem genuine {z b j h R n}
    (p:Path j h ((3199029554:ℤ)+3^19*n) ((owner z b R:ℤ)+1)):0≤n:=by
  have pos:0<(3199029554:ℤ)+3^19*n:=by
    by_contra! no
    have:=nonpos p no;omega
  by_contra! bad
  have poss:n= -1 ∨ n= -2:=by omega
  rcases poss with rfl|rfl
  · have eq:(3199029554:ℤ)+3^19*(-1)=(neg false:ℤ)+1:=by decide
    rw [eq] at p
    have stop:=forward p
    have same:owner z b R=T^[j] (neg false):=by omega
    exact owner_large z b R (same ▸ survivors false j)
  · have eq:(3199029554:ℤ)+3^19*(-2)=(neg true:ℤ)+1:=by decide
    rw [eq] at p
    have stop:=forward p
    have same:owner z b R=T^[j] (neg true):=by omega
    exact owner_large z b R (same ▸ survivors true j)
#print axioms genuine
#print axioms owner_eq
end CollatzConjecture.WalletChartNaturalPorts
