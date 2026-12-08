import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute
import Collatz.Community.Ledger.TriplingLowerFirstOddE4
import Collatz.Community.Ledger.TriplingLowerFirstEvenFour
import Collatz.Community.Ledger.TriplingLowerFirstPositiveReturn

namespace CollatzConjecture.LowerFirstShortReturns
open TriplingAffineRoute

open private follow walk_label from Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute


private def price (b x : Form) : Bool :=
  light x && decide (x.1 < b.1 ∧ x.2 ≤ b.2)

private def reachesInterval (b x : Form) (w : List ℕ) : Bool :=
  match follow (price b) x w with
  | none => false
  | some y => decide (0 < y.1 ∧ 38*y.1 < b.1 ∧ 38*y.2 ≤ b.2)

private theorem paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {b x : Form} (w : List ℕ) (check : reachesInterval b x w = true) (k : ℕ)
    (below : TriplingAgreementBelowWith W P (value b k)) : P (value x k) ↔ P 1 := by
  have rank := (extendedTriplingWeight_ge (value b k)).trans (hw.1 _)
  unfold reachesInterval at check
  cases done : follow (price b) x w with
  | none => simp [done] at check
  | some y =>
    simp only [done,decide_eq_true_eq] at check
    have gates (c : Form) (pos : 0 < value c k) (adm : value c k%9=1) (use : price b c=true) :
        P (value c k) ↔ P (9*value c k-1) := by
      simp only [price,Bool.and_eq_true,decide_eq_true_eq] at use
      have lt : value c k < value b k := by
        dsimp [value]; have h:=Nat.mul_le_mul_right k use.2.2;omega
      exact below _ pos adm ((light_sound hw use.1 k).trans_lt (lt.trans_le rank))
    have ep : 0 < value y k := by dsimp [value];omega
    have cap : 38*value y k < value b k := by
      dsimp [value]; nlinarith only [check.2.1,Nat.mul_le_mul_right k check.2.2]
    exact (walk_label hp gates w x y done).trans
      (TriplingInitialInterval38.initial_interval hp hw below ep (cap.trans_le rank))

private theorem chart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B a m z s : ℕ} (l r : List ℕ) (integral : 2048*a=81*z+509 ∧ 2048*m=81*s)
    (cl : reachesInterval (z,s) (a,m) l=true)
    (cr : reachesInterval (z,s) (9*a-1,9*m) r=true)
    (_aPos : 0<a) (aSmall : a < m) (resid : C ≡ a [MOD m])
    (physical : 2048*C=81*B+509) (below : TriplingAgreementBelowWith W P B) :
    P C ↔ P (9*C-1) := by
  let k:=C/m
  have h:=Nat.mod_add_div C m
  have rm : C%m=a := (show C%m=a%m from resid).trans (Nat.mod_eq_of_lt aSmall)
  rw [rm] at h
  have hc : C = a+m*k := h.symm
  have hb : B = z+s*k := by
    rw [hc] at physical
    nlinarith only [physical,integral.1,Nat.mul_le_mul_right k integral.2.le,
      Nat.mul_le_mul_right k integral.2.ge]
  rw [hb] at below
  have left := paid hp hw l cl k below
  have right := paid hp hw r cr k below
  change P (a+m*k) ↔ P 1 at left
  change P (9*a-1+9*m*k) ↔ P 1 at right
  rw [hc,show 9*(a+m*k)-1=9*a-1+9*m*k by rw [Nat.mul_add,←Nat.mul_assoc];omega]
  exact left.trans right.symm


private theorem residues {C a r p q : ℕ} (co : p.Coprime q) (v : a%p=r ∧ a%q=1)
    (h₂ : C%p=r) (h₃ : C%q=1) : C ≡ a [MOD p*q] :=
  (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h₂.trans v.1.symm,h₃.trans v.2.symm⟩

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

private theorem ternaryEven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B : ℕ} (binary : C%2=0) (ternary : C%4782969=1) (phys : 2048*C=81*B+509)
    (below : TriplingAgreementBelowWith W P B) : P C ↔ P (9*C-1) :=
  chart hp hw (a:=4782970) (m:=9565938) (z:=120932371) (s:=241864704)
    [1] [0,0,0,0,3,0,5,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (residues (a:=4782970) (by decide : Nat.Coprime 2 4782969) (by decide) binary ternary) phys below

private theorem ternaryThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B : ℕ} (binary : C%8=3) (ternary : C%4782969=1) (phys : 2048*C=81*B+509)
    (below : TriplingAgreementBelowWith W P B) : P C ↔ P (9*C-1) :=
  chart hp hw (a:=9565939) (m:=38263752) (z:=241864723) (s:=967458816)
    [2,0,0,0,0,0,0,3,0,5,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1] [0,0,0,0,3,0,5,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (residues (a:=9565939) (by decide : Nat.Coprime 8 4782969) (by decide) binary ternary) phys below

private theorem ternaryFive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B : ℕ} (binary : C%8=5) (ternary : C%4782969=1) (phys : 2048*C=81*B+509)
    (below : TriplingAgreementBelowWith W P B) : P C ↔ P (9*C-1) :=
  chart hp hw (a:=19131877) (m:=38263752) (z:=483729427) (s:=967458816)
    [2,1,1] [0,0,0,0,3,0,5,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (residues (a:=19131877) (by decide : Nat.Coprime 8 4782969) (by decide) binary ternary) phys below

private theorem ternarySeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B : ℕ} (binary : C%8=7) (ternary : C%4782969=1) (phys : 2048*C=81*B+509)
    (below : TriplingAgreementBelowWith W P B) : P C ↔ P (9*C-1) :=
  chart hp hw (a:=28697815) (m:=38263752) (z:=725594131) (s:=967458816)
    [0,0,0,0,0,0,0,3,0,5,2,2,1,1,2,2,1,2,1,1,1,1,3,3] [0,0,0,0,3,0,5,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (residues (a:=28697815) (by decide : Nat.Coprime 8 4782969) (by decide) binary ternary) phys below

private theorem negativeEight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B : ℕ} (binary : C%1099511627776=1099511627768) (ternary : C%729=1) (phys : 2048*C=81*B+509)
    (below : TriplingAgreementBelowWith W P B) : P C ↔ P (9*C-1) :=
  chart hp hw (a:=217703302299640) (m:=801543976648704) (z:=5504399544563731) (s:=20266198323167232)
    [1] [3,0,4,2,1,1,2,1,1,1,4,2,1,2,1,1,2,5,1,2,2,1,1,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (residues (a:=217703302299640) (by decide : Nat.Coprime 1099511627776 729) (by decide) binary ternary) phys below

private theorem negativeSeventeen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B : ℕ} (binary : C%1099511627776=1099511627759) (ternary : C%729=1) (phys : 2048*C=81*B+509)
    (below : TriplingAgreementBelowWith W P B) : P C ↔ P (9*C-1) :=
  chart hp hw (a:=435406604599279) (m:=801543976648704) (z:=11008799089127443) (s:=20266198323167232)
    [2,2,2,2,1,2,2,2,1,1,3,0,3,0,4,2,1,2,1,1,2,5,1,3] [1,2,2,1,1,2,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (residues (a:=435406604599279) (by decide : Nat.Coprime 1099511627776 729) (by decide) binary ternary) phys below

private theorem negativeOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B : ℕ} (binary : C%1099511627776=1099511627775) (ternary : C%729=1) (phys : 2048*C=81*B+509)
    (below : TriplingAgreementBelowWith W P B) : P C ↔ P (9*C-1) :=
  chart hp hw (a:=582741162721279) (m:=801543976648704) (z:=14733998780903443) (s:=20266198323167232)
    [0,0,0,3,0,4,2,1,2,2,1,1,2,1,1,1,1,1,1,3] [3,0,4,2,1,2,1,2,1,2,2,1,2,1,1,1,2,1,1,1,1,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (residues (a:=582741162721279) (by decide : Nat.Coprime 1099511627776 729) (by decide) binary ternary) phys below

private theorem binaryShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B : ℕ} (binary : C%8192=2031) (ternary : C%729=1) (phys : 2048*C=81*B+509)
    (below : TriplingAgreementBelowWith W P B) : P C ↔ P (9*C-1) :=
  chart hp hw (a:=4220911) (m:=5971968) (z:=106721299) (s:=150994944)
    [2,2,2,2,1,2,2,2,1,1,1,1] [1,2,2,1,1,2,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (residues (a:=4220911) (by decide : Nat.Coprime 8192 729) (by decide) binary ternary) phys below

private theorem binaryDeep {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B : ℕ} (binary : C%262144=194543) (ternary : C%729=1) (phys : 2048*C=81*B+509)
    (below : TriplingAgreementBelowWith W P B) : P C ↔ P (9*C-1) :=
  chart hp hw (a:=54982639) (m:=191102976) (z:=1390178323) (s:=4831838208)
    [2,2,2,2,1,2,2,2,1,1,1,1] [1,2,2,1,1,2,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (residues (a:=54982639) (by decide : Nat.Coprime 262144 729) (by decide) binary ternary) phys below

/-- Repair the ternary-one charge outside the already settled 512-divisible
row, and the five indicated binary charges, at the original parent. -/
private theorem short_charged_agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {C B : ℕ} (row : C%729=1) (phys : 2048*C=81*B+509)
    (exc : (C%4782969=1 ∧ C%8≠1) ∨ C%1099511627776=1099511627768 ∨
      C%1099511627776=1099511627759 ∨ C%1099511627776=1099511627775 ∨
      C%8192=2031 ∨ C%262144=194543)
    (below : TriplingAgreementBelowWith W P B) : P C ↔ P (9*C-1) := by
  rcases exc with ⟨tr,ns⟩|a|b|c|d|e
  · rcases (show C%2=0 ∨ C%8=3 ∨ C%8=5 ∨ C%8=7 by clear * - ns; omega) with f|f|f|f
    · exact ternaryEven hp hw f tr phys below
    · exact ternaryThree hp hw f tr phys below
    · exact ternaryFive hp hw f tr phys below
    · exact ternarySeven hp hw f tr phys below
  · exact negativeEight hp hw a row phys below
  · exact negativeSeventeen hp hw b row phys below
  · exact negativeOne hp hw c row phys below
  · exact binaryShallow hp hw d row phys below
  · exact binaryDeep hp hw e row phys below

end CollatzConjecture.LowerFirstShortReturns

namespace CollatzConjecture.TriplingLowerFirstEvenSector

open Function
set_option maxHeartbeats 500000
open private pricedUpper from Collatz.Community.Ledger.TriplingLowerFirstOddE4

private noncomputable abbrev W := shallowAdaptiveTriplingWeight
private abbrev Stable (P : ℕ → Prop) := ∀ x, P x ↔ P (shortcutStep x)
private abbrev Below (P : ℕ → Prop) := TriplingAgreementBelowWith W P
private abbrev C (s : ℕ) := 1+729*s
private abbrev B (s : ℕ) := 19+18432*s

private theorem label {P : ℕ → Prop} (hp : Stable P) (n x : ℕ) :
    P x ↔ P (shortcutStep^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply];exact (hp x).trans (ih _)

private theorem arms (s : ℕ) :
    shortcutStep^[11] (B s)=9*C s-1 ∧ shortcutStep^[11] (9*B s-1)=C s := by
  constructor
  · rw [show B s=19+2^11*(9*s) by unfold B;ring,shortcutIterate_add_pow,
      show shortcutStep^[11] 19=8 by decide,show shortcutSlope 11 19=729 by decide]
    unfold C;omega
  · rw [show 9*B s-1=170+2^11*(81*s) by unfold B;omega,shortcutIterate_add_pow,
      show shortcutStep^[11] 170=1 by decide,show shortcutSlope 11 170=9 by decide]
    unfold C;omega

private theorem eight {P : ℕ → Prop} (hp : Stable P) (s : ℕ)
    (hs : C s%8=1) (below : Below P (B s)) : P (B s) ↔ P (9*B s-1) := by
  let k:=64*s
  have sk : 512∣k := by dsimp [k];unfold C at hs;omega
  have eq : 19+288*k=B s := by dsimp [k,B];ring
  have adj := TriplingLowerFirstPositiveReturn.of_dvd_512 hp shallowAdaptiveTriplingWeight_compatible sk
    (eq ▸ below)
  have l : shortcutStep^[5] (B s)=17+243*k := by
    rw [show B s=19+2^5*(576*s) by unfold B;ring,shortcutIterate_add_pow,
      show shortcutStep^[5] 19=17 by decide,show shortcutSlope 5 19=27 by decide]
    dsimp [k];ring
  have r : shortcutStep^[5] (9*B s-1)=16+243*k := by
    rw [show 9*B s-1=170+2^5*(5184*s) by unfold B;omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 170=16 by decide,show shortcutSlope 5 170=3 by decide]
    dsimp [k];ring
  exact (l ▸ label hp 5 _).trans (adj.trans (r ▸ label hp 5 _).symm)

private theorem rank (b : ℕ) : b≤W b :=
  (extendedTriplingWeight_ge _).trans (shallowAdaptiveTriplingWeight_compatible.1 _)

private theorem five {P : ℕ → Prop} (hp : Stable P) (s : ℕ)
    (phase : C s%8=5) (charge : TriplingFreePhaseBase (C s) ∨ 274877906944∣3*C s+1)
    (below : Below P (B s)) : P (C s) ↔ P (9*C s-1) := by
  let r:=s/8
  have shape : s=4+8*r := by clear * -phase;dsimp [r,C] at *;omega
  let Y := 2188+4374*r
  have sc : 3*C s+1=4*Y := by clear * -shape; dsimp only [C,Y];omega
  have ev : Y%2=0 := by dsimp only [Y];omega
  have adm : Y%243=1 := by dsimp [Y];omega
  have pos : 1<Y := by clear * -ev adm;omega
  have cap : 32*Y≤B s := by rw [shape];dsimp only [B,Y];omega
  have yc : shortcutStep (C s)=2*Y := by
    clear * -phase sc; simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
  have hal (m : ℕ) : shortcutStep (2*m)=m := by
    simp [shortcutStep]
  have halfLabel (m : ℕ) : P (2*m) ↔ P m := by
    have step := hp (2*m)
    rwa [hal m] at step
  have ystep : shortcutStep Y=Y/2 := by simp [shortcutStep,Nat.even_iff,ev]
  have yp := (ystep ▸ hp Y).trans (TriplingInitialInterval38.initial_interval hp
    shallowAdaptiveTriplingWeight_compatible below (show 0<Y/2 by clear * -pos;omega)
    ((show 38*(Y/2)<B s by clear * -pos cap;omega).trans_le (rank _)))
  have yp' := (yc ▸ hp (C s)).trans ((hal Y ▸ hp (2*Y)).trans yp)
  have upper : P (3*Y-1) ↔ P 1 := by
    rcases charge with ⟨h,u,fac,odd,ph⟩ | heavy
    · exact pricedUpper hp ev adm (show Y=2^h*u by clear * -sc fac;omega) odd.pos ph cap below
    · let n := 729+1458*r
      have yn : 1+3*n=Y := by dsimp only [n,Y];ring
      have dn : 81∣n := ⟨9+18*r,by dsimp only [n];ring⟩
      have dy : 128∣Y := by
        obtain ⟨t,et⟩ := heavy
        exact ⟨536870912*t,by clear * -et sc;omega⟩
      have cost : 10+64*n<B s := by clear * -yn pos cap;omega
      have f := TriplingTiedDeepBridge.fundedPair hp shallowAdaptiveTriplingWeight_compatible
        (B:=B s) dn (yn.symm ▸ dy) cost below
      rw [yn] at f
      have turn : shortcutStep (2*Y-1)=3*Y-1 := by
        clear * -pos; simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
      exact (turn ▸ hp (2*Y-1)).symm.trans f.2
  have high : P (9*C s-1) ↔ P (3*Y-1) := by
    rw [show 9*C s-1=2*(2*(3*Y-1)) by clear * -sc;omega]
    exact (halfLabel (2*(3*Y-1))).trans (halfLabel (3*Y-1))
  exact yp'.trans (high.trans upper).symm

private theorem direct {P : ℕ → Prop} (s : ℕ)
    (sh : C s%8≠1) (lo : ¬16∣C s)
    (simple : ¬((C s%4782969=1 ∧ C s%8≠1) ∨ C s%1099511627776=1099511627768 ∨
      C s%1099511627776=1099511627759 ∨ C s%1099511627776=1099511627775 ∨
      C s%8192=2031 ∨ C s%262144=194543))
    (charge : ¬(TriplingFreePhaseBase (C s) ∨ 274877906944∣3*C s+1))
    (below : Below P (B s)) : P (C s) ↔ P (9*C s-1) := by
  push Not at simple charge
  have h₁ : C s%4782969≠1 := fun h => sh (simple.1 h)
  have h₁₇ : C s%4782969≠4782952 := by
    intro e
    have m:=congrArg (·%729) e
    rw [Nat.mod_mod_of_dvd _ (show 729∣4782969 by decide)] at m
    clear * -m; dsimp only [C] at m;omega
  have avoid (a : ℕ) (ha : a%8=1) : C s%16≠a := fun e => sh
    ((Nat.mod_mod_of_dvd (C s) (show 8∣16 by decide)).symm.trans ((congrArg (·%8) e).trans ha))
  have b₁ := avoid 1 (by decide)
  have b₉ := avoid 9 (by decide)
  have b₀ : C s%1099511627776≠0 := fun e =>
    lo ((show 16∣1099511627776 by decide).trans (Nat.dvd_of_mod_eq_zero e))
  have w : W (C s)=C s := by
    simp [W,shallowAdaptiveTriplingWeight,deepAdaptiveTriplingWeight,adaptiveTriplingWeight,extendedTriplingWeight,
      charge.1,charge.2,h₁,h₁₇,b₁,b₉,b₀,simple.2.1,simple.2.2.1,simple.2.2.2.1,simple.2.2.2.2.1,simple.2.2.2.2.2]
  have cap : C s < B s := by clear * -s; dsimp [C,B];omega
  have pos : 0<C s := by dsimp [C];positivity
  have adm : C s%9=1 := by clear * -s; dsimp [C];omega
  exact below (C s) pos adm (by rw [w];exact cap.trans_le (rank _))

private theorem mod_five (a b : ℕ) (e : 3*a+1=4*b) (sh : a%8≠1) : a%8=5 := by omega

/-- The comparison at the original parent throughout the even-parameter sector
outside the charged deep cofactor phase. -/
private theorem agreement_outside_residual {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (s : ℕ) (outside : ¬(1099511627776∣1+729*s ∧ (10+9216*s)%4782969=4782952 ∧
      ∃ h u : ℕ, 1+729*s=2^h*u ∧ Odd u ∧ (3^h*u)%4=3))
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (19+18432*s)) :
    P (19+18432*s) ↔ P (9*(19+18432*s)-1) := by
  change P (B s) ↔ P (9*B s-1)
  by_cases lo : 16∣C s
  · exact TriplingLowerFirstEvenFour.agreement_outside_residual hp
      shallowAdaptiveTriplingWeight_compatible s lo outside below
  by_cases sh : C s%8=1
  · exact eight hp s sh below
  obtain ⟨l,r⟩ := arms s
  apply (l ▸ label hp 11 _).trans
  apply Iff.trans _ (r ▸ label hp 11 _).symm
  apply Iff.symm
  by_cases simple : (C s%4782969=1 ∧ C s%8≠1) ∨ C s%1099511627776=1099511627768 ∨
      C s%1099511627776=1099511627759 ∨ C s%1099511627776=1099511627775 ∨
      C s%8192=2031 ∨ C s%262144=194543
  · exact LowerFirstShortReturns.short_charged_agreement hp shallowAdaptiveTriplingWeight_compatible
      (by unfold C;omega) (by dsimp [C,B];ring) simple below
  by_cases charge : TriplingFreePhaseBase (C s) ∨ 274877906944∣3*C s+1
  · have ph : C s%8=5 := by
      rcases charge with ⟨h,u,fac,hu,hh⟩ | dv
      · exact mod_five _ _ fac sh
      · obtain ⟨q,hq⟩ := (show 4∣274877906944 by decide).trans dv
        exact mod_five _ _ hq sh
    exact five hp s ph charge below
  exact direct s sh lo simple charge below




/-- The original lower-first row for every multiple of 32 outside a single
charged progression with prescribed odd-cofactor phase. -/
theorem agreement_at_multiples_of_32 {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (outside : ¬∃ s : ℕ, t=2*s ∧ 1099511627776 ∣ 1+729*s ∧
      (10+9216*s)%4782969=4782952 ∧
      ∃ z u : ℕ, 1+729*s=2^z*u ∧ Odd u ∧ (3^z*u)%4=3)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (19+9216*t)) :
    P (17+7776*t) ↔ P (16+7776*t) := by
  rcases Nat.even_or_odd t with ⟨s,hs⟩|ht
  · have ts : t=2*s := by omega
    clear hs
    subst t
    have residual : ¬(1099511627776 ∣ 1+729*s ∧ (10+9216*s)%4782969=4782952 ∧
        ∃ z u : ℕ, 1+729*s=2^z*u ∧ Odd u ∧ (3^z*u)%4=3) :=
      fun hx => outside ⟨s,rfl,hx⟩
    have lim : 19+9216*(2*s)=19+18432*s := by ring
    rw [lim] at below
    have main := agreement_outside_residual hp s residual below
    obtain ⟨a,b,_,_⟩ := TriplingLowerFirstDepthZeroFrontier.row_orbits (64*s)
    have left := label hp 5 (19+288*(64*s))
    have right := label hp 5 (9*(19+288*(64*s))-1)
    rw [a] at left
    rw [b] at right
    have base : 19+288*(64*s)=19+18432*s := by ring
    rw [base] at left right
    have both := left.symm.trans (main.trans right)
    convert both using 2 <;> ring
  · exact TriplingLowerFirstOddE4.agreement_of_odd_cofactor hp t ht below

#print axioms agreement_at_multiples_of_32
end CollatzConjecture.TriplingLowerFirstEvenSector
