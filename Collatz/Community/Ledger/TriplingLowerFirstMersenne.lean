import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Community.Ledger.TriplingInitialInterval38

/-! An original-budget return on an explicit Mersenne progression. -/

namespace CollatzConjecture.TriplingLowerFirstMersenne
open Function
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

private theorem halve (h t : ℕ) : shortcutStep^[h] (2^h*t)=t := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',Nat.mul_assoc,iterate_succ_apply]
    simpa [shortcutStep,Nat.even_iff] using ih

private theorem label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply];exact (hp x).trans (ih _)

private theorem tail_orbit (a : ℕ) :
    shortcutStep^[57] (3796943504198860781+2^57*(27*a))=16273586573695024+16677181699666569*a := by
  have hx := shortcutIterate_add_pow 57 3796943504198860781 (27*a)
  rw [show shortcutStep^[57] 3796943504198860781=16273586573695024 by decide,
      show shortcutSlope 57 3796943504198860781=617673396283947 by decide] at hx
  convert hx using 1;ring

private theorem funded {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {s u : ℕ} (C : 1+729*s=2^40*u) (bin : u%32768=31975)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    (P (9*(1+729*s)-1) ↔ P 1) ∧ (P (19+18432*s) ↔ P (9*(19+18432*s)-1)) := by
  let a:=u/32768
  have ua : u=31975+32768*a := by clear * -bin;dsimp [a];omega
  clear_value a
  let H:=10+8748*s
  let B:=19+18432*s
  have cap := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have light : W H≤H := TriplingAffineRoute.light_sound hw (c:=(10,8748)) (by decide) s
  have gate := below H (by clear * -s;dsimp [H];omega) (by clear * -s;dsimp [H];omega)
    (light.trans_lt ((show H<B by clear * -s;dsimp [H,B];omega).trans_le cap))
  have left : shortcutStep^[2] H=9*(1+729*s)-1 := by
    rw [show H=10+2^2*(2187*s) by dsimp [H];ring,
      shortcutIterate_add_pow,show shortcutStep^[2] 10=8 by decide,show shortcutSlope 2 10=3 by decide];clear * -s;omega
  let endSite:=16273586573695024+16677181699666569*a
  have right : shortcutStep^[57] (9*H-1)=endSite := by
    have form : 9*H-1=3796943504198860781+2^57*(27*a) := by
      change 9*(10+8748*s)-1=_
      have e : 9*(10+8748*s)=3796943504198860781+2^57*(27*a)+1 := by
        rw [ua] at C
        nlinarith only [C]
      rw [e,Nat.add_sub_cancel]
    exact (congrArg (shortcutStep^[57]) form).trans (tail_orbit a)
  have cheap : 38*endSite<B := by rw [ua] at C;dsimp [B,endSite];nlinarith only [C,Nat.zero_le a]
  have paid := TriplingInitialInterval38.initial_interval hp hw below
    (show 0<endSite by dsimp [endSite];positivity) (cheap.trans_le cap)
  have hl:=label hp 2 H
  have hr:=label hp 57 (9*H-1)
  rw [left] at hl
  rw [right] at hr
  have upper := hl.symm.trans (gate.trans (hr.trans paid))
  have lower : P (1+729*s) ↔ P 1 := by
    rw [C]
    have c:=label hp 40 (2^40*u)
    rw [halve] at c
    exact c.trans (TriplingInitialInterval38.initial_interval hp hw below
      (by clear * -ua;omega) ((show 38*u<B by clear * -C;dsimp [B];omega).trans_le cap))
  have l₁ : shortcutStep^[11] B = 9*(1+729*s)-1 := by
    rw [show B=19+2^11*(9*s) by dsimp [B];ring,shortcutIterate_add_pow,
      show shortcutStep^[11] 19=8 by decide,show shortcutSlope 11 19=729 by decide];clear * -s;omega
  have l₂ : shortcutStep^[11] (9*B-1)=1+729*s := by
    rw [show 9*B-1=170+2^11*(81*s) by clear * -s;dsimp [B];omega,shortcutIterate_add_pow,
      show shortcutStep^[11] 170=1 by decide,show shortcutSlope 11 170=9 by decide];ring
  have pl:=label hp 11 B
  have pr:=label hp 11 (9*B-1)
  rw [l₁] at pl
  rw [l₂] at pr
  exact ⟨upper,pl.trans (upper.trans (lower.symm.trans pr.symm))⟩

private theorem special_aux (q p j : ℕ)
    (fixed : Nat.powMod 2 q 42391158275216203514294433201=25599491708890262989397175007)
    (per : Nat.powMod 2 p 42391158275216203514294433201=1) :
    ∃ n, 2^(q+2+p*j)=3^42*(935833603+1549681956*n)+1 := by
  let R:=25599491708890262989397175007
  let M:=42391158275216203514294433201
  have h₁ : 2^q≡R [MOD M] := by
    change 2^q%M=R%M
    rw [Nat.mod_eq_of_lt (show R<M by decide),←Nat.powMod_def];exact fixed
  have h₂ : 2^p≡1 [MOD M] := by
    change 2^p%M=1%M
    rw [Nat.mod_eq_of_lt (show 1<M by decide),←Nat.powMod_def];exact per
  let e:=q+p*j
  have tr : 2^e≡R [MOD M] := by
    dsimp [e];rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using h₁.mul (h₂.pow j)
  let w:=2^e/M
  have rep := Nat.mod_add_div (2^e) M
  change 2^e%M=R%M at tr
  rw [tr,Nat.mod_eq_of_lt (show R<M by decide)] at rep
  refine ⟨w,?_⟩
  rw [show q+2+p*j=e+2 by dsimp [e];omega,pow_add]
  change R+M*w=2^e at rep
  clear_value w
  change 2^e*4=3^42*(935833603+1549681956*w)+1
  clear * -rep
  dsimp only [R,M] at rep
  omega

private theorem special (j : ℕ) :
    ∃ n, 2^(13282977782496023143241537502+28260772183477469009529622134*j)=3^42*(935833603+1549681956*n)+1 :=
  special_aux 13282977782496023143241537500 28260772183477469009529622134 j (by simp) (by simp)

private theorem binary {A v : ℕ} (ph : A=3^42*v+1) (dv : 32768∣A) : v%32768=31975 := by
  rw [ph] at dv
  have eq := (Nat.modEq_zero_iff_dvd.mpr dv).trans (show 0 ≡ 3^42*31975+1 [MOD 32768] by decide)
  have mult := Nat.ModEq.add_right_cancel' 1 eq
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 32768 (3^42)=1) mult

/-- On the depth-forty row, fifteen low binary digits of the crest
suffice to pay the upper endpoint at the original parent. -/
theorem signed_return {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (u : ℕ) (row : (2^40*u)%729=1) (crest : 2^15∣3^42*u+1) :
    let C:=2^40*u; let B:=(2048*C-509)/81
    TriplingAgreementBelowWith W P B → (P (9*C-1) ↔ P 1) ∧ (P B ↔ P (9*B-1)) := by
  let C:=2^40*u
  let s:=C/729
  have sd : 1+729*s=C := by
    have z := Nat.mod_add_div C 729
    change C%729=1 at row
    simpa only [row] using z
  clear_value s
  have key (z : ℕ) : 19+18432*z=(2048*(1+729*z)-509)/81 := by clear * -z;omega
  have bd := key s
  rw [sd] at bd
  dsimp only
  intro below
  have result:=funded hp hw sd (binary rfl crest) (bd ▸ below)
  rw [sd,bd] at result
  exact result

/-- The entire exponent progression gives original-budget agreement at the
physical parent and payment of the second crest. -/
theorem whole_exponent_progression (j : ℕ) :
    let J:=13282977782496023143241537502+28260772183477469009529622134*j
    ∃ n : ℕ, let u:=935833603+1549681956*n; let C:=2^40*u; let B:=(2048*C-509)/81
      2^J=3^42*u+1 ∧ ∀ {P : ℕ → Prop} {W : ℕ → ℕ}, (∀ x, P x ↔ P (shortcutStep x)) →
        TriplingRaisedWeightCompatible W → TriplingAgreementBelowWith W P B →
        (P (3^J-1) ↔ P 1) ∧ (P (9*C-1) ↔ P 1) ∧ (P B ↔ P (9*B-1)) := by
  let J:=13282977782496023143241537502+28260772183477469009529622134*j
  obtain ⟨n,ph⟩:=special j
  let u:=935833603+1549681956*n
  let C:=2^40*u
  let B:=(2048*C-509)/81
  change 2^J=3^42*u+1 at ph
  refine ⟨n,ph,?_⟩
  intro P W hp hw below
  change TriplingAgreementBelowWith W P B at below
  change (P (3^J-1) ↔ P 1) ∧ (P (9*C-1) ↔ P 1) ∧ (P B ↔ P (9*B-1))
  have row : (2^40*u)%729=1 := by dsimp [u];omega
  have d15 : 2^15∣2^J := Nat.pow_dvd_pow 2 (show 15 ≤ J by dsimp [J];omega)
  have ⟨up,comparison⟩ := signed_return hp hw u row (ph ▸ d15) below
  refine ⟨?_,up,comparison⟩
  let k:=(J-1)/2
  have jk : J=2*k+2 := by clear * -j;dsimp [k,J];omega
  have vp : 0<u := by dsimp [u];positivity
  have link : shortcutStep^[40] (9*C-1)=2^J-2 := by
    rw [show 9*C=2^40*(9*u) by dsimp [C];ring,adaptive_odd_shift _ _ (by positivity)]
    rw [ph];clear * -vp;omega
  have halveE : shortcutStep (2^J-2)=2^(2*k+1)-1 := by
    rw [jk,show 2*k+2=2*k+1+1 by omega,pow_succ' 2 (2*k+1)]
    have pos : 0<2^(2*k+1) := by positivity
    rw [show 2*2^(2*k+1)-2=2*(2^(2*k+1)-1) by clear * -pos;omega]
    exact (by simpa only [iterate_one,pow_one] using halve 1 (2^(2*k+1)-1))
  have phase : 3^(2*k+1)%4=3 := by
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have free:=adaptive_free_phase hp (x:=3^(2*k+1)) phase
  have run : shortcutStep^[2*k+1] (2^(2*k+1)-1)=3^(2*k+1)-1 := by
    simpa only [mul_one] using adaptive_odd_shift (2*k+1) 1 (by decide)
  have next := hp (2^J-2)
  rw [halveE] at next
  have a:=label hp 40 (9*C-1)
  have b:=label hp (2*k+1) (2^(2*k+1)-1)
  rw [link] at a;rw [run] at b
  have ee := a.trans (next.trans (b.trans free))
  rw [jk,show 2*k+2=2*k+1+1 by omega,pow_succ' 3 (2*k+1)] 
  exact ee.symm.trans up

#print axioms signed_return
#print axioms whole_exponent_progression
end CollatzConjecture.TriplingLowerFirstMersenne
