import Collatz.Community.Ledger.OriginalOddTowerContactWindow
import Collatz.Community.Ledger.OriginalSinglePairReduction
import Collatz.Community.Ledger.MonksArithmetic
import Collatz.Community.Ledger.TowerDescentPlacement
import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.ShortcutForkFirstContact

/-! # One earlier original pair following every deep all-odd donor

Fix an original binary meeting word. First choose an admitted representative
on that word. Its common image is a ternary unit. A power of two with the
opposite ternary residue then supplies a fixed run of halvings on a
translated original pair. That run ends exactly where the donor's odd run
ends. The proof uses only natural-number shortcut trajectories.
-/
namespace CollatzConjecture.OriginalMeetingWordAncestor

open Function
open OriginalSinglePairReduction (upper)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep
set_option Elab.async false

private theorem stays_unit {n : ℕ} (hu : ¬3∣n) (j : ℕ) : ¬3∣T^[j] n := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    rw [iterate_succ_apply']
    intro h
    exact ih ((shortcutStep_dvd_three_iff _).mp h).2

/-- A single choice gives both the negative power-of-two reference and
the extra factor nine needed for original parent admission. -/
private theorem choose_clock (o a bound : ℕ) (unit : ¬3∣a) :
    ∃ k w, bound≤k ∧ 9∣w ∧ a+2^k=3^o*w := by
  let Q:=3^(o+2)
  have qp : 0<Q := by dsimp only [Q];positivity
  let target:=Q*(a+1)-a
  have le : a≤Q*(a+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ qp)
  have sum : a+target=Q*(a+1) := Nat.add_sub_of_le le
  have triple : 3∣Q := dvd_pow_self 3 (by omega : o+2≠0)
  have three : 3∣a+target := sum ▸ triple.trans (dvd_mul_right Q (a+1))
  have tu : ¬3∣target := by intro bad;apply unit;omega
  obtain ⟨k,big,power⟩:=Monks.two_power_unit_multiple (o+2) 1 target bound (by decide) tu
  have prime : 2^k≡target [MOD Q] := by simpa only [Nat.mul_one] using power
  have cash : Q∣a+2^k := Nat.modEq_zero_iff_dvd.mp
    ((prime.add_left a).trans (Nat.modEq_zero_iff_dvd.mpr ⟨_,sum⟩))
  obtain ⟨v,bal⟩:=cash
  refine ⟨k,9*v,big,dvd_mul_right ..,?_⟩
  rw [bal];dsimp only [Q];rw [pow_add];ring

/-- The construction works already on the smallest positive odd tower of
the requested depth. Its multiplier is a positive power of three divisible
by nine, and the old binary word is preserved on every produced parent. -/
theorem universal {l b : ℕ} (four : 4≤l) (bp : 0<b) (small : b<2^l) (digit : b%16=10)
    (sync : ∀ C, C≡b [MOD 2^l] → T^[l] C=T^[l] (upper C)) :
    ∃ d D E : ℕ, l≤d ∧ 0<D ∧ 9∣D ∧ ∀ y, 2^d∣y+1 →
      let C:=D*(y+1)-E
      0<C ∧ C%144=10 ∧ C≡b [MOD 2^l] ∧
        T^[d] C=T^[d] y ∧ T^[d] (upper C)=T^[d] y := by
  obtain ⟨z,_,select⟩:=linear_class (p:=9) (a:=2^l) (b:=b) (t:=1) (by decide)
    ((by decide : Nat.Coprime 3 2).pow 2 l)
  let c:=b+2^l*z
  have cpos : 0<c := Nat.add_pos_left bp _
  have entry : c%2^l=b := (Nat.add_mul_mod_self_left b (2^l) z).trans (Nat.mod_eq_of_lt small)
  have cb : c≡b [MOD 2^l] := entry.trans (Nat.mod_eq_of_lt small).symm
  have c9 : c≡1 [MOD 9] := (select z).mpr Nat.ModEq.rfl
  let a:=T^[l] c
  let o:=shortcutOddCount l c
  let S:=3^o
  have slope : shortcutSlope l c=S := shortcutSlope_eq_three_pow ..
  have unit : ¬3∣a := stays_unit (by change c%9=1 at c9;omega) l
  have sp : 0<S := by dsimp only [S];positivity
  obtain ⟨k,w,huge,wnine,word⟩:=choose_clock o a (S*c+a+o+2) unit
  have cap : S*c+a+o+2 ≤ 2^k := huge.trans (Nat.lt_two_pow_self (n:=k)).le
  have cw : c≤w := by
    apply Nat.le_of_mul_le_mul_left (c:=S) _ sp
    change a+2^k=S*w at word
    rw [←word];omega
  have lo : c≤2^l*w := cw.trans (Nat.le_mul_of_pos_left w (by positivity))
  let E:=2^l*w-c
  have correction : E+c=2^l*w := Nat.sub_add_cancel lo
  let d:=l+k
  let D:=3^(d-o)
  have deep : o+2≤d := by dsimp only [d];omega
  have dp : 0<D := by dsimp only [D];positivity
  have dnine : 9∣D := pow_dvd_pow 3 (by omega : 2≤d-o)
  have span : 9≤D := Nat.le_of_dvd dp dnine
  have coeff : S*D=3^d := by
    dsimp only [S,D];rw [←pow_add];congr 1;omega
  refine ⟨d,D,E,Nat.le_add_right l k,dp,dnine,fun y address=>?_⟩
  obtain ⟨v,vp,start,ytop⟩:=OriginalOddTowerContactWindow.tower address
  have mass : y+1=2^d*v := by
    rw [start,Nat.sub_add_cancel (by positivity : 0<2^d*v)]
  let h:=D*(2^k*v)
  have room : w≤h := calc
    w ≤ S*w := Nat.le_mul_of_pos_left _ sp
    _ = a+2^k := word.symm
    _ ≤ 2*2^k := by omega
    _ ≤ D*2^k := Nat.mul_le_mul_right _ (by omega)
    _ ≤ h := by
      dsimp only [h];rw [←Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ vp
  let t:=h-w
  have tw : t+w=h := Nat.sub_add_cancel room
  have tnine : 9∣t := Nat.dvd_sub (dnine.trans (dvd_mul_right D (2^k*v))) wnine
  let C:=D*(y+1)-E
  have repr : C=c+2^l*t := by
    have bal : D*(y+1)=(c+2^l*t)+E := calc
      D*(y+1) = 2^l*h := by rw [mass];dsimp only [d,h];rw [pow_add];ring
      _ = 2^l*(t+w) := by rw [tw]
      _ = _ := by rw [Nat.mul_add,←correction];ring
    dsimp only [C];rw [bal,Nat.add_sub_cancel]
  have Cpos : 0<C := repr ▸ Nat.add_pos_left cpos _
  have Cb : C≡b [MOD 2^l] := by
    rw [repr];exact (show c+2^l*t≡c [MOD 2^l] from Nat.add_mul_mod_self_left ..).trans cb
  have nine : C%9=1 := by
    have same:= (Nat.modEq_zero_iff_dvd.mpr (tnine.mul_left (2^l))).add_left c
    change C≡1 [MOD 9]
    rw [repr]
    exact same.trans (by simpa only [Nat.add_zero] using c9)
  have sixteen : C%16=10 := Eq.trans (show C%16=b%16 from Cb.of_dvd (pow_dvd_pow 2 four)) digit
  have Tlo : T^[l] C=2^k*(3^d*v-1) := by
    rw [repr,shortcutIterate_add_pow,slope]
    change a+S*t=_
    apply Nat.add_right_cancel (m:=2^k)
    have positive : 0<3^d*v := by positivity
    calc
      a+S*t+2^k = (a+2^k)+S*t := by ring
      _ = S*(t+w) := by rw [word];dsimp only [S];ring
      _ = 2^k*(3^d*v) := by rw [tw];dsimp only [h];rw [←coeff];ring
      _ = 2^k*(3^d*v-1)+2^k := by
        simpa only [Nat.mul_add,Nat.mul_one] using
          congrArg (fun n:ℕ=>2^k*n) (Nat.sub_add_cancel positive).symm
  have lower : T^[d] C=T^[d] y := by
    rw [show d=k+l by dsimp only [d];omega,iterate_add_apply]
    rw [Tlo,shortcutFork_halvings,←show d=k+l by dsimp only [d];omega,ytop]
  have upperHit : T^[d] (upper C)=T^[d] C := by
    rw [show d=k+l by dsimp only [d];omega,iterate_add_apply,iterate_add_apply,←sync C Cb]
  exact ⟨Cpos,by change C%144=10;omega,Cb,lower,upperHit.trans lower⟩

/-- A fixed affine chart for the requested original input word, in a form
that can be used together with any prescribed donor-size cutoff. -/
theorem chart {l b : ℕ} (four : 4≤l) (bp : 0<b) (small : b<2^l) (digit : b%16=10)
    (sync : ∀ C, C≡b [MOD 2^l] → T^[l] C=T^[l] (upper C)) :
    ∃ d D E M : ℕ, 0<D ∧ ∀ y, M≤y → 2^d∣y+1 →
      let C:=D*(y+1)-E
      0<C ∧ C%144=10 ∧ C≡b [MOD 2^l] ∧
        T^[d] C=T^[d] y ∧ T^[d] (upper C)=T^[d] y := by
  obtain ⟨d,D,E,_,dp,_,all⟩:=universal four bp small digit sync
  exact ⟨d,D,E,0,dp,fun y _ ha=>all y ha⟩

#print axioms universal
#print axioms chart
end CollatzConjecture.OriginalMeetingWordAncestor
