import Collatz.Community.Ledger.OriginalSignedWallSingleChild
import Collatz.Community.Ledger.OriginalSignedWallIteration

/-! # A different crossed reduction after the stationary rule stops

The two original trajectories from Z meet the opposite arms from a smaller
positive Y at offsets of thirty ordinary shortcut steps. The incoming
centered mass and a new one at Y differ by exactly 2^30/3^10.
-/
namespace CollatzConjecture.OriginalSignedWallTerminalExit

open Function
open OriginalSinglePairReduction (Coupled upper)
open OriginalSignedWallIteration (centered)
open private line positive_upper from Collatz.Community.Ledger.OriginalSignedWallSingleChild
local notation "T" => shortcutStep

def Address (Z : ℕ) : Prop := Z≡8490970459 [MOD 3^21]

/-- The signed rational center reached from the stationary center after
the common thirty-step clock offset. -/
def mass (Y : ℕ) := 148638724176771*Y+31958592617504131

structure Exit (Z Y : ℕ) : Prop where
  smaller : Y<Z
  positive : 0<Y
  profile : Y%144=127
  equation : 3^19*Y+7798220251=2^30*(Z+6)
  lower : T^[4] Z=T^[34] (upper Y)
  upper_arm : T^[8] (upper Z)=T^[38] Y

theorem Exit.coupled {Z Y : ℕ} (e : Exit Z Y) : Coupled Z Y :=
  .inr ⟨⟨4,34,e.lower⟩,⟨8,38,e.upper_arm⟩⟩

theorem Exit.admitted {Z Y : ℕ} (e : Exit Z Y) : Y%9=1 := by
  have p:=e.profile;omega

/-- The new child has exited the previous binary center completely. -/
theorem Exit.odd_old_mass {Z Y : ℕ} (e : Exit Z Y) : Odd (centered Y) := by
  obtain ⟨a,ha⟩ : Odd Y := Nat.odd_iff.mpr (by have p:=e.profile;omega)
  refine ⟨7551629537*a+877768345363,?_⟩
  rw [ha];dsimp only [centered];ring

theorem Exit.balance {Z Y : ℕ} (e : Exit Z Y) : 3^10*mass Y=2^30*centered Z := by
  calc _=7551629537*(3^19*Y+7798220251)+2^30*1702675283968 := by dsimp only [mass];ring
       _=_ := by rw [e.equation];dsimp only [centered];ring

private abbrev zb : ℕ := 1064986643962
private abbrev zs : ℕ := 2677850419968
private abbrev yb : ℕ := 983875602943
private abbrev ys : ℕ := 2473901162496

set_option maxRecDepth 12000 in
private theorem at_index (t : ℕ) : Exit (zb+zs*t) (yb+ys*t) := by
  refine ⟨Nat.add_lt_add_of_lt_of_le (by decide +kernel) (Nat.mul_le_mul_right t (by decide +kernel)),
    Nat.add_pos_left (by decide : 0<yb) _,?_,?_,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod,show ys%144=0 by decide,Nat.zero_mul];rfl
  · dsimp only [yb,ys,zb,zs];ring
  · unfold upper
    rw [positive_upper (by decide : 0<yb),line (by decide : 2^4∣zs),
      line (by decide : 2^34∣9*ys),show T^[4] zb=T^[34] (9*yb-1) by decide +kernel,
      show shortcutSlope 4 zb*(zs/2^4)=shortcutSlope 34 (9*yb-1)*(9*ys/2^34) by decide +kernel]
  · unfold upper
    rw [positive_upper (by decide : 0<zb),line (by decide : 2^8∣9*zs),
      line (by decide : 2^38∣ys),show T^[8] (9*zb-1)=T^[38] yb by decide +kernel,
      show shortcutSlope 8 (9*zb-1)*(9*zs/2^8)=shortcutSlope 38 yb*(ys/2^38) by decide +kernel]

/-- Both ordinary arm comparisons hold on the entire mixed-prime
progression, with no size restriction on the cofactor. -/
theorem exists_exit {Z : ℕ} (dyadic : 2^8∣Z+6) (address : Address Z) : ∃ Y, Exit Z Y := by
  obtain ⟨u,hu⟩:=dyadic
  change Z+6=256*u at hu
  have phase : 256*u≡256*4160104078 [MOD 3^21] := by
    rw [←hu];exact (address.add_right 6).trans (by decide +kernel)
  have residue : u % 3^21=4160104078 := Nat.ModEq.cancel_left_of_coprime
    (by decide +kernel : (3^21).Coprime 256) phase
  have form:=Nat.mod_add_div u (3^21)
  rw [residue] at form
  let t:=u/(3^21)
  have repr : Z=zb+zs*t := Nat.add_right_cancel <| calc
    Z+6=256*u := hu
    _=256*(4160104078+3^21*t) := congrArg (256*·) form.symm
    _=(zb+zs*t)+6 := by dsimp only [zb,zs];ring
  exact ⟨yb+ys*t,repr ▸ at_index t⟩

/-- Admission of the new original parent already forces the displayed
ternary address of its predecessor. -/
theorem Exit.address {Z Y : ℕ} (e : Exit Z Y) : Address Z := by
  have p : Y≡1 [MOD 9] := e.admitted
  have scaled : 3^19*Y+7798220251≡3^19*1+7798220251 [MOD 3^21] :=
    (p.mul_left' (3^19)).add_right _
  rw [e.equation] at scaled
  have base : 3^19*1+7798220251≡2^30*(8490970459+6) [MOD 3^21] := by decide +kernel
  exact Nat.ModEq.add_right_cancel' 6 (Nat.ModEq.cancel_left_of_coprime
    (by decide +kernel : (3^21).Coprime (2^30)) (scaled.trans base))

theorem exists_iff {Z : ℕ} (dyadic : 2^8∣Z+6) : (∃ Y, Exit Z Y) ↔ Address Z :=
  ⟨fun ⟨_,e⟩=>e.address,exists_exit dyadic⟩

theorem Exit.unique {Z X Y : ℕ} (a : Exit Z X) (b : Exit Z Y) : X=Y :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0<3^19) (Nat.add_right_cancel (a.equation.trans b.equation.symm))

/-- The new centered mass is a ternary unit for every integer child. -/
theorem mass_mod_three (Y : ℕ) : mass Y%3=1 := by unfold mass;omega

/-- Changing the rational center preserves the incoming binary precision
and adds another thirty digits. -/
theorem Exit.binary {Z Y : ℕ} (e : Exit Z Y) :
    (mass Y).factorization 2=30+(centered Z).factorization 2 := by
  have eqn:=congrArg (fun n : ℕ=>n.factorization 2) e.balance
  change (3^10*mass Y).factorization 2=(2^30*centered Z).factorization 2 at eqn
  rw [Nat.factorization_mul (by decide) (by dsimp [mass];omega),
    Nat.factorization_mul (by decide) (by dsimp [centered];omega),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣3^10),Nat.zero_add] at eqn
  exact eqn

#print axioms exists_exit
#print axioms Exit.balance
end CollatzConjecture.OriginalSignedWallTerminalExit
