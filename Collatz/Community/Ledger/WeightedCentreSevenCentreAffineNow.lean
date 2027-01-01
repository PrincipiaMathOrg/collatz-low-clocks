import Collatz.Community.Ledger.WeightedCentreSevenCentreRawNow
import Collatz.Community.Ledger.WeightedCentreAffinePriceCompilerNow
import Collatz.Community.Ledger.WeightedCentreWholeFastRawCashNow

namespace CollatzConjecture.WeightedCentreSevenCentreAffineNow
open Function
open WeightedCentreSevenCentrePrefixNow (Case rho C h bL bU)
open WeightedCentreSevenCentreRawNow (JL JU AL AU whole at_index)
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
open WeightedCentreAffinePriceCompilerNow (paid_affine price_order)
open WeightedCentreWholeFastRawCashNow (Receipt)
open OriginalDirectSixRowsNow (row)
open UniversalIntegerRelay (W)
set_option maxHeartbeats 6000000

/-- A physically proved affine terminal contract, with independently
chosen raw precision, price coefficient/debt and exact clock. -/
structure TerminalAt (r : Bool) (b : ℕ) where
  prec : ℕ
  mult : ℕ
  debt : ℕ
  extra : ℕ
  attach : ∀ x v J a : ℕ, 1<x → x%2=1 → 0<J →
    x+b=3^prec*v → shortcutStep^[J] x=a →
    ∃ z : ℕ, 0<OriginalDirectSixRowsNow.C r z ∧
      OriginalDirectSixRowsNow.C r z%576=row r ∧
      OriginalDirectSixRowsNow.C r z%9=1 ∧ W (OriginalDirectSixRowsNow.C r z)=81000*OriginalDirectSixRowsNow.C r z ∧
      OriginalDirectSixRowsNow.C r z+debt=576*mult*v ∧
      shortcutStep^[J+extra] (OriginalDirectSixRowsNow.C r z)=a

def Budget (rho ell off R p J dL dU ML MU DL DU : ℕ) : Prop :=
  rho*2^(dL+J)*ML<ell*3^R*3^p ∧
  rho*2^(dU+J)*MU<ell*3^R*3^p ∧
  off*3^p≤rho*2^(dL+J)*DL ∧
  off*3^p≤rho*2^(dU+J)*DU ∧
  MU≤ML ∧ MU+DL<ML+DU

/-- Literal exact attachment at a supplied valuation, without any
leading or actual cash premise. -/
theorem exact_at_index {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hmod : ∀ i, P.x i%1024=120)
    (hg : ∀ i, g i=9*f i-1)
    (c : Case) (r : Bool) (L : TerminalAt r (bL c)) (U : TerminalAt r (bU c))
    (n u R : ℕ)
    (hn : 2≤n) (hu : 2≤u) (hJ : 10≤J)
    (hRL : (WeightedCentrePrefixRawTransportNow.rot (bL c)).count true*n+L.prec≤
      R+WeightedCentreSevenCentrePrefixNow.o c)
    (hRU : (WeightedCentrePrefixRawTransportNow.rot (bU c)).count true*u+U.prec≤
      R+WeightedCentreSevenCentrePrefixNow.p c)
    (hJL : 0<JL c n J) (hJU : 0<JU c u J)
    (i : ℕ) (hraw : 3^R∣rho c*P.x i+C c) :
    ∃ w zL zU : ℕ, 0<w ∧ rho c*P.x i+C c=2^(h c)*3^R*w ∧
      0<OriginalDirectSixRowsNow.C r zL ∧ 0<OriginalDirectSixRowsNow.C r zU ∧
      OriginalDirectSixRowsNow.C r zL%576=row r ∧ OriginalDirectSixRowsNow.C r zU%576=row r ∧
      OriginalDirectSixRowsNow.C r zL%9=1 ∧ OriginalDirectSixRowsNow.C r zU%9=1 ∧
      W (OriginalDirectSixRowsNow.C r zL)=81000*OriginalDirectSixRowsNow.C r zL ∧
      W (OriginalDirectSixRowsNow.C r zU)=81000*OriginalDirectSixRowsNow.C r zU ∧
      OriginalDirectSixRowsNow.C r zL+L.debt=576*L.mult*AL c n R L.prec*w ∧
      OriginalDirectSixRowsNow.C r zU+U.debt=576*U.mult*AU c u R U.prec*w ∧
      shortcutStep^[JL c n J+L.extra] (OriginalDirectSixRowsNow.C r zL)=f i ∧
      shortcutStep^[JU c u J+U.extra] (OriginalDirectSixRowsNow.C r zU)=9*f i-1 := by
  obtain ⟨w,XL,XU,wp,seed,balL,balU,lp,up,lo,uo,lh,uh,_,_⟩ := at_index P hDiff hmod hg c n u R L.prec U.prec hn hu hJ hRL hRU i hraw
  obtain ⟨zL,lpos,lrow,lunit,lfee,lprice,lt⟩ :=
    L.attach XL (AL c n R L.prec*w) (JL c n J) (f i) lp lo hJL balL lh
  obtain ⟨zU,upos,urow,uunit,ufee,uprice,ut⟩ :=
    U.attach XU (AU c u R U.prec*w) (JU c u J) (9*f i-1) up uo hJU balU uh
  have ml : OriginalDirectSixRowsNow.C r zL+L.debt=576*L.mult*AL c n R L.prec*w := by
    rw [lprice]
    ring
  have mu : OriginalDirectSixRowsNow.C r zU+U.debt=576*U.mult*AU c u R U.prec*w := by
    rw [uprice]
    ring
  exact ⟨w,zL,zU,wp,seed,lpos,upos,lrow,urow,lunit,uunit,lfee,ufee,ml,mu,lt,ut⟩

/-- Pointwise exact affine purchase at a supplied raw valuation
index. This is the physical half of the restricted actual converse. -/
theorem paid_at_index {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hmod : ∀ i, P.x i%1024=120)
    (hg : ∀ i, g i=9*f i-1)
    (c : Case) (r : Bool) (L : TerminalAt r (bL c)) (U : TerminalAt r (bU c))
    (n u R dL dU : ℕ)
    (hn : 2≤n) (hu : 2≤u) (hJ : 10≤J)
    (hRL : (WeightedCentrePrefixRawTransportNow.rot (bL c)).count true*n+L.prec≤
      R+WeightedCentreSevenCentrePrefixNow.o c)
    (hRU : (WeightedCentrePrefixRawTransportNow.rot (bU c)).count true*u+U.prec≤
      R+WeightedCentreSevenCentrePrefixNow.p c)
    (hJL : 0<JL c n J) (hJU : 0<JU c u J)
    (budget : Budget (rho c) (2^(h c)) (C c) R (q+2) J dL dU
      (576*L.mult*AL c n R L.prec) (576*U.mult*AU c u R U.prec) L.debt U.debt)
    (i : ℕ) (hraw : 3^R∣rho c*P.x i+C c) :
    Receipt r (f i) (JL c n J+L.extra) (JU c u J+U.extra) dL dU := by
  obtain ⟨w,zL,zU,wp,seed,lpos,upos,lrow,urow,lunit,uunit,lfee,ufee,ml,mu,lt,ut⟩ :=
    exact_at_index P hDiff hmod hg c r L U n u R hn hu hJ hRL hRU hJL hJU i hraw
  obtain ⟨cashL,cashU,headL,headU,ord,bound⟩ := budget
  have hp : 0<rho c := by cases c <;> decide
  have ol := price_order _ _ _ _ w _ _ wp ml mu ord bound
  have sl := paid_affine (rho c) (2^(h c)) (C c) (3^R) w (P.x i) (f i) J (q+2) dL _ _ _
    hp wp seed (P.countX i) (P.contactX i) ml cashL headL
  have su := paid_affine (rho c) (2^(h c)) (C c) (3^R) w (P.x i) (f i) J (q+2) dU _ _ _
    hp wp seed (P.countX i) (P.contactX i) mu cashU headU
  exact ⟨zL,zU,JL c n J+L.extra,JU c u J+U.extra,le_rfl,le_rfl,
    ⟨lpos,lrow,lunit,lfee⟩,⟨upos,urow,uunit,ufee⟩,ol,sl,su,lt,ut⟩

/-- All seven centres share the same exact affine price compiler.
Unlike a rounded terminal bound, this preserves each terminal multiplier
and debt separately, and prices the entire positive quotient cylinder. -/
theorem whole_paid {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hmod : ∀ i, P.x i%1024=120)
    (hg : ∀ i, g i=9*f i-1)
    (c : Case) (r : Bool) (L : TerminalAt r (bL c)) (U : TerminalAt r (bU c))
    (n u R dL dU : ℕ)
    (hn : 2≤n) (hu : 2≤u) (hJ : 10≤J)
    (hRL : (WeightedCentrePrefixRawTransportNow.rot (bL c)).count true*n+L.prec≤
      R+WeightedCentreSevenCentrePrefixNow.o c)
    (hRU : (WeightedCentrePrefixRawTransportNow.rot (bU c)).count true*u+U.prec≤
      R+WeightedCentreSevenCentrePrefixNow.p c)
    (hJL : 0<JL c n J) (hJU : 0<JU c u J)
    (budget : Budget (rho c) (2^(h c)) (C c) R (q+2) J dL dU
      (576*L.mult*AL c n R L.prec) (576*U.mult*AU c u R U.prec) L.debt U.debt) :
    ∃ a : ℕ, a<3^R ∧ (∀ v : ℕ, 3^R∣rho c*P.x (a+3^R*v)+C c) ∧
      ∀ v : ℕ, Receipt r (f (a+3^R*v)) (JL c n J+L.extra) (JU c u J+U.extra) dL dU := by
  have hunit : rho c%3≠0 := by cases c <;> decide
  obtain ⟨a,ha,hraw⟩ := WeightedCentreRawValuationLiftNow.whole_raw P (rho c) (C c) R hunit
  refine ⟨a,ha,hraw,?_⟩
  intro v
  exact paid_at_index P hDiff hmod hg c r L U n u R dL dU
    hn hu hJ hRL hRU hJL hJU budget (a+3^R*v) (hraw v)

#print axioms exact_at_index
#print axioms paid_at_index
#print axioms whole_paid
end CollatzConjecture.WeightedCentreSevenCentreAffineNow
