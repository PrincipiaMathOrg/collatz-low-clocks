import Collatz.Community.Ledger.UniformRiseWindowBounds
import Mathlib.Data.Nat.Factorization.Basic

/-! Full S3 remains OPEN. Exact own minimal-fall descent and gap-divisible
cofactor reduction; the u=2^e-1 FAMILY inherits C4 logarithmic/query
bounds. Zero whole new numerical rows. Original C4/Run/Mathlib credits
are preserved below. GPT-6.1-Sol. -/


/-!
Exact common-cofactor descent for the full arbitrary-fall two-rise problem.
This does NOT prove S3 or discharge any whole current row. It replaces
all gcd-scaled falls on one reduced coefficient ratio by a least fall.
C4, original ThreeRiseArithmetic/Run/affine authors and Mathlib retain
their credits. No literature-priority claim. GPT-6.1-Sol.
-/
namespace CollatzConjecture.S3MinimalFall
open ThreeRiseArithmetic
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

structure Pair where
  a : ℕ
  e : ℕ
  k : ℕ
  t : ℕ
  u : ℕ
  apos : 0<a
  epos : 0<e
  ek : e<k
  tpos : 0<t
  upos : 0<u
  todd : Odd t
  uodd : Odd u
  balance : 3^a*t+(2^e-1)=2^k*u

def Pair.source (P : Pair) := 2^P.a*P.t
def Pair.score (P : Pair) := P.a+(P.k-P.e)

theorem power_pred_pos {d : ℕ} (hd : 0<d) : 0<(2:ℕ)^d-1 := by
  have h : (2:ℕ)^0<2^d := Nat.pow_lt_pow_right (by decide) hd
  omega

theorem power_pred_odd {d : ℕ} (hd : 0<d) : Odd ((2:ℕ)^d-1) := by
  have hp : (2:ℕ)^d=2*2^(d-1) := by
    calc
      _=2^(d-1+1) := by congr 1;omega
      _=2*2^(d-1) := by rw [pow_succ];ring
  refine ⟨2^(d-1)-1,?_⟩
  have := Nat.two_pow_pos (d-1)
  omega

theorem odd_shift_pred {b u : ℕ} (hb : 0<b) (hu : 0<u) :
    Odd ((2:ℕ)^b*u-1) ∧ ((2:ℕ)^b*u-1)+1=2^b*u := by
  have hp : (2:ℕ)^b=2*2^(b-1) := by
    calc
      _=2^(b-1+1) := by congr 1;omega
      _=2*2^(b-1) := by rw [pow_succ];ring
  have hpos : 0<(2:ℕ)^(b-1)*u := Nat.mul_pos (Nat.two_pow_pos _) hu
  constructor
  · refine ⟨2^(b-1)*u-1,?_⟩
    have heq : (2:ℕ)^b*u=2*(2^(b-1)*u) := by rw [hp];ring
    rw [heq]
    omega
  · have h : 0<(2:ℕ)^b*u := Nat.mul_pos (Nat.two_pow_pos _) hu
    omega

/-- Every arithmetic Pair represents genuine positive integer Run data. -/
theorem realizes (P : Pair) : ∃ x y f z,
    Run P.a P.e x y ∧ Run (P.k-P.e) f y z ∧
    x+1=P.source ∧ y+1=2^(P.k-P.e)*P.u := by
  let x:=2^P.a*P.t-1
  let y:=2^(P.k-P.e)*P.u-1
  have hx:=odd_shift_pred P.apos P.tpos
  have hy:=odd_shift_pred (by have:=P.ek;omega : 0<P.k-P.e) P.upos
  have he : 2^P.e*2^(P.k-P.e)=(2:ℕ)^P.k := by
    rw [←pow_add]
    congr 1
    have:=P.ek
    omega
  have hepos:=Nat.two_pow_pos P.e
  have hpred : (2:ℕ)^P.e-1+1=2^P.e := by omega
  have hfirst : 3^P.a*P.t=2^P.e*y+1 := by
    have h:=P.balance
    dsimp only [y]
    nlinarith [congrArg (fun n:ℕ=>2^P.e*n) hy.2]
  have r₁ : Run P.a P.e x y :=
    ⟨by have:=P.apos;omega,by have:=P.epos;omega,hy.1,
      ⟨P.t,hx.2,hfirst⟩⟩
  have hp3 : 1<(3:ℕ)^(P.k-P.e) := by
    have h:=Nat.pow_lt_pow_right (by decide : (1:ℕ)<3)
      (by have:=P.ek;omega : 0<P.k-P.e)
    simpa using h
  have hproduct : 1<3^(P.k-P.e)*P.u := by nlinarith [P.upos]
  obtain ⟨f,z,hz,hm⟩:=Nat.exists_eq_two_pow_mul_odd
    (by omega : 3^(P.k-P.e)*P.u-1≠0)
  have hf : 0<f := by
    by_contra! hn
    have hodd : Odd (3^(P.k-P.e)*P.u) := (by decide : Odd (3:ℕ)).pow.mul P.uodd
    have heven := Nat.Odd.sub_odd hodd (by decide : Odd (1:ℕ))
    rw [show f=0 by omega] at hm
    norm_num at hm
    rw [hm] at heven
    exact (Nat.not_even_iff_odd.mpr hz) heven
  refine ⟨x,y,f,z,r₁,⟨by have:=P.ek;omega,by omega,hz,⟨P.u,hy.2,?_⟩⟩,hx.2,hy.2⟩
  omega

/-- Source-compatible translation of any actual two-Run pair. -/
theorem of_runs {a e b f x y z : ℕ} (r₁ : Run a e x y)
    (r₂ : Run b f y z) : ∃ P : Pair,
    P.source=x+1 ∧ P.score=a+b ∧ P.a=a ∧ P.e=e ∧ P.k=e+b := by
  obtain ⟨t,ht,hto,hx,hp⟩:=run_quotient r₁
  obtain ⟨u,hu,huo,hy,_⟩:=run_quotient r₂
  have hepos:=Nat.two_pow_pos e
  have hD : (2:ℕ)^e-1+1=2^e := by omega
  have hbal : 3^a*t+(2^e-1)=2^(e+b)*u := by
    rw [pow_add]
    nlinarith [congrArg (fun n:ℕ=>2^e*n) hy]
  let P : Pair:=⟨a,e,e+b,t,u,by have:=r₁.apos;omega,
    by have:=r₁.epos;omega,by have:=r₂.apos;omega,ht,hu,
    Nat.odd_iff.mpr hto,Nat.odd_iff.mpr huo,hbal⟩
  refine ⟨P,?_,?_,rfl,rfl,rfl⟩
  · exact hx.symm
  · dsimp [P,Pair.score]
    omega

/-- Any common positive factor yields a positive reduced residual r.
Using the gcd additionally makes p,q coprime, though descent needs no
coprimality assumption. -/
theorem reduced_balance (P : Pair) {g p q : ℕ} (hg : 0<g)
    (ht : P.t=g*q) (hu : P.u=g*p) : ∃ r,
    0<r ∧ (2^P.e-1)=g*r ∧ 3^P.a*q+r=2^P.k*p := by
  have hbal : g*(3^P.a*q)+(2^P.e-1)=g*(2^P.k*p) := by
    have h:=P.balance
    rw [ht,hu] at h
    nlinarith [h]
  have hlt : 3^P.a*q<2^P.k*p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=g)
    have hp:=power_pred_pos P.epos
    omega
  let r:=2^P.k*p-3^P.a*q
  have hr : 0<r := by dsimp [r];omega
  have hsum : 3^P.a*q+r=2^P.k*p := by dsimp [r];omega
  exact ⟨r,hr,by nlinarith [hbal,hsum],hsum⟩

/-- Lowering the fall to ANY earlier admissible period simultaneously
lowers both cofactors, preserves total k, and raises the rise score. -/
theorem descend (P : Pair) {g p q r d : ℕ}
    (hg : 0<g) (hr : 0<r) (ht : P.t=g*q) (hu : P.u=g*p)
    (hD : (2^P.e-1)=g*r) (hbal : 3^P.a*q+r=2^P.k*p)
    (hd : 0<d) (hde : d≤P.e) (hdiv : r∣2^d-1) :
    ∃ Q : Pair, Q.a=P.a ∧ Q.k=P.k ∧ Q.e=d ∧
      Q.source≤P.source ∧ P.score≤Q.score := by
  obtain ⟨g₀,hg₀⟩:=hdiv
  have hD₀ : (2:ℕ)^d-1=g₀*r := by nlinarith [hg₀]
  have hg₀pos : 0<g₀ := by
    have:=power_pred_pos hd
    nlinarith [hD₀]
  have hgle : g₀≤g := by
    apply Nat.le_of_mul_le_mul_right (c:=r)
    · have hpow : (2:ℕ)^d≤2^P.e := Nat.pow_le_pow_right (by decide) hde
      omega
    · exact hr
  have hq : 0<q := by have:=P.tpos;rw [ht] at this;nlinarith
  have hp : 0<p := by have:=P.upos;rw [hu] at this;nlinarith
  have hqo : Odd q := by have h:=P.todd;rw [ht] at h;exact Nat.Odd.of_mul_right h
  have hpo : Odd p := by have h:=P.uodd;rw [hu] at h;exact Nat.Odd.of_mul_right h
  have hgo : Odd g₀ := by
    have h:=power_pred_odd hd
    rw [hD₀] at h
    exact Nat.Odd.of_mul_left h
  have hbal₀ : 3^P.a*(g₀*q)+(2^d-1)=2^P.k*(g₀*p) := by
    nlinarith [hbal,hD₀]
  let Q : Pair:=⟨P.a,d,P.k,g₀*q,g₀*p,P.apos,hd,
    by have:=P.ek;omega,Nat.mul_pos hg₀pos hq,Nat.mul_pos hg₀pos hp,
    hgo.mul hqo,hgo.mul hpo,hbal₀⟩
  refine ⟨Q,rfl,rfl,rfl,?_,?_⟩
  · dsimp [Q,Pair.source]
    rw [ht]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q hgle)
  · dsimp [Q,Pair.score]
    omega

/-- Full-domain minimal-fall representative. The residual can be taken
from the gcd factorization of the original two cofactors. This theorem
does NOT bound the score of the remaining representatives. -/
theorem exists_minimal (P : Pair) : ∃ Q : Pair, ∃ g p q r : ℕ,
    0<g ∧ 0<r ∧ P.t=g*q ∧ P.u=g*p ∧
    3^P.a*q+r=2^P.k*p ∧ Q.a=P.a ∧ Q.k=P.k ∧
    Q.source≤P.source ∧ P.score≤Q.score ∧
    r∣2^Q.e-1 ∧ ∀ d, 0<d → d<Q.e → ¬r∣2^d-1 := by
  let g:=Nat.gcd P.t P.u
  have hg : 0<g := Nat.gcd_pos_of_pos_left P.u P.tpos
  obtain ⟨q,ht⟩:=Nat.gcd_dvd_left P.t P.u
  obtain ⟨p,hu⟩:=Nat.gcd_dvd_right P.t P.u
  obtain ⟨r,hr,hD,hbal⟩:=reduced_balance P hg ht hu
  have hex : ∃ d,0<d ∧ r∣2^d-1 := ⟨P.e,P.epos,⟨g,by nlinarith [hD]⟩⟩
  let d:=Nat.find hex
  have hd : 0<d ∧ r∣2^d-1 := Nat.find_spec hex
  have hde : d≤P.e := Nat.find_min' hex ⟨P.epos,⟨g,by nlinarith [hD]⟩⟩
  obtain ⟨Q,hQa,hQk,hQe,hQs,hQsc⟩:=descend P hg hr ht hu hD hbal hd.1 hde hd.2
  refine ⟨Q,g,p,q,r,hg,hr,ht,hu,hbal,hQa,hQk,hQs,hQsc,?_,?_⟩
  · simpa only [hQe] using hd.2
  · intro j hj hjd hdiv
    have hmin : d≤j := Nat.find_min' hex ⟨hj,hdiv⟩
    omega

#print axioms realizes
#print axioms of_runs
#print axioms reduced_balance
#print axioms descend
#print axioms exists_minimal
end CollatzConjecture.S3MinimalFall


/-!
Lossless arbitrary-fall reduction when the binary fall gap divides the
next odd cofactor. The matching-cofactor family u=2^e-1 then inherits
C4's already accepted logarithmic cofactor-one theorem and rapid queries.
FULL S3 and whole new table rows remain unproved. All C4/Run/order/Mathlib
and accepted weighted-budget credits are retained. GPT-6.1-Sol.
-/
namespace CollatzConjecture.S3GapReduction
open ThreeRiseArithmetic S3MinimalFall
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- The sufficiently large next-cofactor branch is already elementary. -/
theorem large_next (P : Pair) {N : ℕ} (hs : P.source≤2^N)
    (hu : 3^P.a≤P.u) : P.score≤N := by
  obtain ⟨x,y,f,z,r₁,r₂,hx,hy⟩:=realizes P
  have hw : 3^P.a≤2^(P.e+0)*P.u := by
    have hpu : P.u≤2^(P.e+0)*P.u := by
      simpa using Nat.mul_le_mul_right P.u
        (show 1≤(2:ℕ)^(P.e+0) from Nat.two_pow_pos _)
    exact hu.trans hpu
  simpa [Pair.score] using AlgebraicCofactorBudget.score_of_weight (K:=0) r₁ r₂ hy
    (hx.trans_le hs) hw

/-- If the whole binary gap divides u, remove its3-free part from BOTH
cofactors and cancel its3-primary part against a. No source-height loss.
The remaining next cofactor is the exact quotient u/(2^e-1). -/
theorem divide_gap (P : Pair) (hdiv : (2^P.e-1)∣P.u) :
    3^P.a≤P.u ∨ ∃ Q : Pair,
      Q.e=1 ∧ Q.u=P.u/(2^P.e-1) ∧
      Q.source≤P.source ∧ P.score≤Q.score := by
  have hDpos:=power_pred_pos P.epos
  obtain ⟨v,hu⟩:=hdiv
  have hv : 0<v := by have:=P.upos;rw [hu] at this;nlinarith
  have hvo : Odd v := by have h:=P.uodd;rw [hu] at h;exact Nat.Odd.of_mul_right h
  obtain ⟨c,d,hd,hD⟩:=Nat.exists_eq_pow_mul_and_not_dvd
    (by omega : (2:ℕ)^P.e-1≠0) 3 (by decide)
  have hdpos : 0<d := by
    by_contra! hdz
    have hd0 : d=0 := by omega
    rw [hd0,Nat.mul_zero] at hD
    omega
  by_cases hca : P.a≤c
  · left
    have hpc : (3:ℕ)^P.a≤3^c := Nat.pow_le_pow_right (by decide) hca
    have hcd : (3:ℕ)^c≤2^P.e-1 := by
      rw [hD]
      simpa using Nat.mul_le_mul_left ((3:ℕ)^c) (by omega : 1≤d)
    have hDu : (2:ℕ)^P.e-1≤P.u := by
      rw [hu]
      simpa using Nat.mul_le_mul_left ((2:ℕ)^P.e-1) (by omega : 1≤v)
    exact hpc.trans (hcd.trans hDu)
  right
  have hAc : 0<P.a-c := by omega
  have hkpos : 0<P.k := by have:=P.epos;have:=P.ek;omega
  have hBpos : 0<2^P.k*v := Nat.mul_pos (Nat.two_pow_pos _) hv
  have heq : 3^P.a*P.t=(2^P.e-1)*(2^P.k*v-1) := by
    have h:=P.balance
    rw [hu] at h
    have hpred : (2:ℕ)^P.k*v-1+1=2^P.k*v := by omega
    nlinarith
  have hcop : Nat.Coprime d (3^P.a) :=
    (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hd).pow_left P.a).symm
  have hdt : d∣P.t := hcop.dvd_of_dvd_mul_left
    ⟨3^c*(2^P.k*v-1),by rw [hD] at heq;nlinarith [heq]⟩
  obtain ⟨q,ht⟩:=hdt
  have hq : 0<q := by have:=P.tpos;rw [ht] at this;nlinarith
  have hqo : Odd q := by have h:=P.todd;rw [ht] at h;exact Nat.Odd.of_mul_right h
  have hsplit : (3:ℕ)^P.a=3^c*3^(P.a-c) := by
    rw [←pow_add]
    congr 1
    omega
  have hred : 3^(P.a-c)*q+1=2^P.k*v := by
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (by positivity : 0<(3:ℕ)^c) hdpos)
    have h:=P.balance
    rw [ht,hu,hD,hsplit] at h
    nlinarith [h]
  have hce : c<P.e := by
    have hcd : (3:ℕ)^c≤2^P.e-1 := by
      rw [hD]
      simpa using Nat.mul_le_mul_left ((3:ℕ)^c) (by omega : 1≤d)
    have h23 : (2:ℕ)^P.e≤3^P.e := Nat.pow_le_pow_left (by decide) P.e
    by_contra! hn
    have hpc : (3:ℕ)^P.e≤3^c := Nat.pow_le_pow_right (by decide) hn
    omega
  let Q : Pair:=⟨P.a-c,1,P.k,q,v,hAc,by decide,
    by have:=P.epos;have:=P.ek;omega,hq,hv,hqo,hvo,by simpa using hred⟩
  refine ⟨Q,rfl,?_,?_,?_⟩
  · change v=P.u/(2^P.e-1)
    rw [hu]
    exact (Nat.mul_div_cancel_left v hDpos).symm
  · dsimp [Q,Pair.source]
    have hqle : q≤P.t := by rw [ht];nlinarith
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le P.a c)) hqle
  · dsimp [Q,Pair.score]
    have:=P.ek
    omega

/-- The whole gap-matching cofactor family has the SAME logarithmic
bound as C4's e=1/u=1 theorem, at every height. This is stronger than S3
on this family. Both original falls and the first cofactor are arbitrary. -/
theorem logarithmic_family (P : Pair) {N : ℕ} (hN : 2≤N)
    (hs : P.source≤2^N) (hu : P.u=2^P.e-1) :
    P.score≤N+Nat.log2 N := by
  have hDpos:=power_pred_pos P.epos
  rcases divide_gap P (by rw [hu]) with hlarge | ⟨Q,hQe,hQu,hQs,hQsc⟩
  · have h:=large_next P hs hlarge
    omega
  have hQu1 : Q.u=1 := by rw [hQu,hu,Nat.div_self (by omega)]
  obtain ⟨x,y,f,z,r₁,r₂,hx,hy⟩:=realizes Q
  rw [hQe] at r₁
  rw [hQu1,Nat.mul_one] at hy
  have h:=NextCofactorOneRiseBound.score_bound hN r₁ r₂ hy
    (hx.trans_le (hQs.trans hs))
  exact hQsc.trans h

/-- Existing24 rapid certificates now cover the ENTIRE matching-cofactor
family at all original falls. This is24 FAMILY certificates, not24rows. -/
theorem all_query_families (R : RapidRiseOrderTable.Query)
    (hR : R∈RapidRiseOrderTable.queries) (P : Pair)
    (hs : P.source≤2^R.N) (hu : P.u=2^P.e-1) : P.score≤R.N+R.K := by
  have hDpos:=power_pred_pos P.epos
  rcases divide_gap P (by rw [hu]) with hlarge | ⟨Q,hQe,hQu,hQs,hQsc⟩
  · have h:=large_next P hs hlarge
    omega
  have hQu1 : Q.u=1 := by rw [hQu,hu,Nat.div_self (by omega)]
  obtain ⟨x,y,f,z,r₁,r₂,hx,hy⟩:=realizes Q
  rw [hQe] at r₁
  rw [hQu1,Nat.mul_one] at hy
  have h:=RapidRiseOrderTable.all_bounds R hR r₁ r₂ hy
    (hx.trans_le (hQs.trans hs))
  exact hQsc.trans h

/-- Actual Run client retaining the exact terminal gap cofactor. -/
theorem actual_pair {a e b f x y z : ℕ} (r₁ : Run a e x y)
    (r₂ : Run b f y z) (hy : y+1=2^b*(2^e-1)) : ∃ P : Pair,
    P.source=x+1 ∧ P.score=a+b ∧ P.u=2^P.e-1 := by
  obtain ⟨t,ht,hto,hx,hp⟩:=run_quotient r₁
  have he : 0<e := by have:=r₁.epos;omega
  have hpos:=Nat.two_pow_pos e
  have hpred : (2:ℕ)^e-1+1=2^e := by omega
  have hbal : 3^a*t+(2^e-1)=2^(e+b)*(2^e-1) := by
    rw [pow_add]
    nlinarith [congrArg (fun n:ℕ=>2^e*n) hy]
  let P : Pair:=⟨a,e,e+b,t,2^e-1,by have:=r₁.apos;omega,he,
    by have:=r₂.apos;omega,ht,power_pred_pos he,
    Nat.odd_iff.mpr hto,power_pred_odd he,hbal⟩
  refine ⟨P,hx.symm,?_,rfl⟩
  dsimp [P,Pair.score]
  omega

theorem actual_logarithmic_family {N a e b f x y z : ℕ}
    (hN : 2≤N) (r₁ : Run a e x y) (r₂ : Run b f y z)
    (hy : y+1=2^b*(2^e-1)) (hs : x+1≤2^N) : a+b≤N+Nat.log2 N := by
  obtain ⟨P,hx,hscore,hu⟩:=actual_pair r₁ r₂ hy
  rw [←hscore]
  exact logarithmic_family P hN (hx.trans_le hs) hu

theorem actual_query_families (R : RapidRiseOrderTable.Query)
    (hR : R∈RapidRiseOrderTable.queries) {a e b f x y z : ℕ}
    (r₁ : Run a e x y) (r₂ : Run b f y z)
    (hy : y+1=2^b*(2^e-1)) (hs : x+1≤2^R.N) : a+b≤R.N+R.K := by
  obtain ⟨P,hx,hscore,hu⟩:=actual_pair r₁ r₂ hy
  rw [←hscore]
  exact all_query_families R hR P (hx.trans_le hs) hu

#print axioms large_next
#print axioms divide_gap
#print axioms logarithmic_family
#print axioms all_query_families
#print axioms actual_pair
#print axioms actual_logarithmic_family
#print axioms actual_query_families
end CollatzConjecture.S3GapReduction
