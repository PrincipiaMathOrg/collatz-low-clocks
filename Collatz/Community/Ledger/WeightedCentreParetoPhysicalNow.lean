import Collatz.Community.Ledger.WeightedCentreSevenCentreScheduleNow
import Collatz.Community.Ledger.WeightedCentreCanonicalPriceNow
import Collatz.Community.Ledger.WeightedCentreParetoMenuNow
import Collatz.Community.Ledger.PureFastRawCofinalNow

namespace CollatzConjecture.WeightedCentreParetoPhysicalNow
open Function
open TriplingNineStackedThree
open WeightedCentreSevenCentrePrefixNow
open WeightedCentreSevenCentreAffineNow (TerminalAt Budget paid_at_index exact_at_index)
open WeightedCentreSevenCentreRawNow (JL JU AL AU)
open WeightedCentreSevenCentreTerminalNow (original extra)
open WeightedCentrePrefixRawTransportNow (rot)
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
open WeightedCentreWholeFastRawCashNow (Receipt)
set_option maxHeartbeats 10000000

/-- The twelve strict-leading plus two exact-debt physical row244 representatives of the frozen
admissible common-row menu. The constructors distinguish the two r30
terminal choices. No new search is involved. -/
inductive Pair where
  | p0 | p16 | p17 | p25 | p26 | p30a | p30b | p31 | p39 | p41 | p44 | p45
  | p26debt | p44debt
  deriving DecidableEq

def route : Pair → Case
  | .p0 => .r0
  | .p16 => .r16
  | .p17 => .r17
  | .p25 => .r25
  | .p26 | .p26debt => .r26
  | .p30a | .p30b => .r30
  | .p31 => .r31
  | .p39 => .r39
  | .p41 => .r41
  | .p44 | .p44debt => .r44
  | .p45 => .r45

def lower : (s : Pair) → TerminalAt true (bL (route s))
  | .p0 => extra .even244
  | .p16 => extra .five244
  | .p17 => extra .even244
  | .p25 => extra .even244
  | .p26 => original true true true
  | .p26debt | .p44debt => extra .seven244
  | .p30a => extra .seven244
  | .p30b => original true true true
  | .p31 => extra .five244
  | .p39 => extra .even244
  | .p41 => extra .five244
  | .p44 => original true true true
  | .p45 => extra .five244

def upper : (s : Pair) → TerminalAt true (bU (route s))
  | .p0 => original true true true
  | .p16 => extra .five244
  | .p17 => original true true true
  | .p25 => extra .even244
  | .p26 | .p26debt => extra .five244
  | .p30a | .p30b => extra .even244
  | .p31 => extra .even244
  | .p39 => extra .even244
  | .p41 => extra .five244
  | .p44 | .p44debt => extra .even244
  | .p45 => original true true true

def code : Pair → WeightedCentreParetoMenuNow.Choice
  | .p0 => ⟨0,0,5⟩
  | .p16 => ⟨16,3,3⟩
  | .p17 => ⟨17,0,5⟩
  | .p25 => ⟨25,0,0⟩
  | .p26 => ⟨26,5,3⟩
  | .p30a => ⟨30,4,0⟩
  | .p30b => ⟨30,5,0⟩
  | .p31 => ⟨31,3,0⟩
  | .p39 => ⟨39,0,0⟩
  | .p41 => ⟨41,3,3⟩
  | .p44 => ⟨44,5,0⟩
  | .p45 => ⟨45,3,5⟩
  | .p26debt => ⟨26,4,3⟩
  | .p44debt => ⟨44,4,0⟩

def allPairs : List Pair :=
  [.p0,.p16,.p17,.p25,.p26,.p30a,.p30b,.p31,.p39,.p41,.p44,.p45]

theorem code_cover (c : WeightedCentreParetoMenuNow.Choice)
    (hc : c∈WeightedCentreParetoMenuNow.retained) : ∃ s : Pair, code s=c := by
  have e : allPairs.map code=WeightedCentreParetoMenuNow.retained := by decide +kernel
  rw [←e] at hc
  obtain ⟨s,_,hs⟩ := List.mem_map.mp hc
  exact ⟨s,hs⟩

/-- The extra two constructors retain actual debt in equal-price moves. -/
theorem debt_code_cover (c : WeightedCentreParetoMenuNow.Choice)
    (hc : c∈WeightedCentreParetoMenuNow.debtRetained) : ∃ s : Pair, code s=c := by
  have e : (allPairs++[Pair.p26debt,Pair.p44debt]).map code=WeightedCentreParetoMenuNow.debtRetained := by decide +kernel
  rw [←e] at hc
  obtain ⟨s,_,hs⟩ := List.mem_map.mp hc
  exact ⟨s,hs⟩

def HL (s : Pair) : ℕ := (rot (bL (route s))).length
def HU (s : Pair) : ℕ := (rot (bU (route s))).length
def KL (s : Pair) : ℕ := (rot (bL (route s))).count true
def KU (s : Pair) : ℕ := (rot (bU (route s))).count true
def aL (s : Pair) (n : ℕ) : ℕ :=
  HL s*n+m (route s)+(lower s).extra-j (route s)
def aU (s : Pair) (u : ℕ) : ℕ :=
  HU s*u+l (route s)+(upper s).extra-k (route s)
def rL (s : Pair) (n : ℕ) : ℕ :=
  KL s*n+(lower s).prec-o (route s)
def rU (s : Pair) (u : ℕ) : ℕ :=
  KU s*u+(upper s).prec-p (route s)
def logRho (s : Pair) : ℕ := (rho (route s)).log2

/-- Constant physical metadata used in the cleared price identities. -/
theorem physical_data (s : Pair) :
    1 ≤ HL s ∧ 1 ≤ HU s ∧ 1 ≤ KL s ∧ 1 ≤ KU s ∧
    rho (route s)=2^logRho s ∧
    logRho s+shiftL (route s)+j (route s)=h (route s)+m (route s) ∧
    logRho s+shiftU (route s)+k (route s)=h (route s)+l (route s) ∧
    6 ≤ (lower s).extra ∧ 6 ≤ (upper s).extra ∧
    (lower s).mult=2^((lower s).extra-6) ∧
    (upper s).mult=2^((upper s).extra-6) ∧
    0<(lower s).debt ∧ 0<(upper s).debt ∧
    (lower s).debt<2^37 ∧ C (route s) ≤ 13 ∧
    j (route s) ≤ 10 ∧ k (route s) ≤ 10 ∧ o (route s) ≤ 10 ∧ p (route s) ≤ 10 := by
  cases s <;> decide +kernel

/-- The exact link to the metadata used by the 431-to-12 dominance
certificate; the integral offsets permit negative valuation constants. -/
theorem metadata (s : Pair) :
    (WeightedCentreParetoMenuNow.routeAt (code s)).rho=rho (route s) ∧
    (WeightedCentreParetoMenuNow.routeAt (code s)).C=C (route s) ∧
    WeightedCentreParetoMenuNow.H (WeightedCentreParetoMenuNow.lowerAt (code s)).b=HL s ∧
    WeightedCentreParetoMenuNow.H (WeightedCentreParetoMenuNow.upperAt (code s)).b=HU s ∧
    WeightedCentreParetoMenuNow.K (WeightedCentreParetoMenuNow.lowerAt (code s)).b=KL s ∧
    WeightedCentreParetoMenuNow.K (WeightedCentreParetoMenuNow.upperAt (code s)).b=KU s ∧
    WeightedCentreParetoMenuNow.offset (WeightedCentreParetoMenuNow.routeAt (code s))
        (WeightedCentreParetoMenuNow.lowerAt (code s)) false =
      (m (route s) : ℤ)+(lower s).extra-j (route s) ∧
    WeightedCentreParetoMenuNow.offset (WeightedCentreParetoMenuNow.routeAt (code s))
        (WeightedCentreParetoMenuNow.upperAt (code s)) true =
      (l (route s) : ℤ)+(upper s).extra-k (route s) ∧
    WeightedCentreParetoMenuNow.trits (WeightedCentreParetoMenuNow.routeAt (code s))
        (WeightedCentreParetoMenuNow.lowerAt (code s)) false =
      ((lower s).prec : ℤ)-o (route s) ∧
    WeightedCentreParetoMenuNow.trits (WeightedCentreParetoMenuNow.routeAt (code s))
        (WeightedCentreParetoMenuNow.upperAt (code s)) true =
      ((upper s).prec : ℤ)-p (route s) := by
  cases s <;> decide +kernel

/-- Link each retained physical terminal to its exact frozen debt. -/
theorem physical_debt (s : Pair) :
    (lower s).debt=WeightedCentreParetoMenuNow.debtAt (code s).lower ∧
    (upper s).debt=WeightedCentreParetoMenuNow.debtAt (code s).upper ∧
    (lower s).mult=WeightedCentreParetoMenuNow.multAt (code s).lower ∧
    (upper s).mult=WeightedCentreParetoMenuNow.multAt (code s).upper ∧
    (lower s).debt<2^37 ∧ (upper s).debt<2^37 := by
  cases s <;> decide +kernel

/-- For the large repeat counts used by the paid menu, the signed
metadata rays give the actual natural contact/valuation coordinates. -/
theorem coordinates (s : Pair) (n u : ℕ) (hn : 41 ≤ n) (hu : 41 ≤ u) :
    let c := code s
    let M := WeightedCentreParetoMenuNow.routeAt c
    let L := WeightedCentreParetoMenuNow.lowerAt c
    let U := WeightedCentreParetoMenuNow.upperAt c
    (aL s n : ℤ)=WeightedCentreParetoMenuNow.offset M L false+
        WeightedCentreParetoMenuNow.H L.b*n ∧
    (aU s u : ℤ)=WeightedCentreParetoMenuNow.offset M U true+
        WeightedCentreParetoMenuNow.H U.b*u ∧
    (rL s n : ℤ)=WeightedCentreParetoMenuNow.trits M L false+
        WeightedCentreParetoMenuNow.K L.b*n ∧
    (rU s u : ℤ)=WeightedCentreParetoMenuNow.trits M U true+
        WeightedCentreParetoMenuNow.K U.b*u := by
  dsimp only
  obtain ⟨_,_,a,b,c,d,e,f,g,h'⟩ := metadata s
  obtain ⟨hHL,hHU,hKL,hKU,_,_,_,_,_,_,_,_,_,_,_,hj,hk,ho,hp⟩ := physical_data s
  have fL : n ≤ HL s*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hHL
  have fU : u ≤ HU s*u := by simpa only [one_mul] using Nat.mul_le_mul_right u hHU
  have vL : n ≤ KL s*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hKL
  have vU : u ≤ KU s*u := by simpa only [one_mul] using Nat.mul_le_mul_right u hKU
  rw [a,b,c,d,e,f,g,h']
  unfold aL aU rL rU
  push_cast [Nat.cast_sub (by omega : j (route s) ≤ HL s*n+m (route s)+(lower s).extra),
    Nat.cast_sub (by omega : k (route s) ≤ HU s*u+l (route s)+(upper s).extra),
    Nat.cast_sub (by omega : o (route s) ≤ KL s*n+(lower s).prec),
    Nat.cast_sub (by omega : p (route s) ≤ KU s*u+(upper s).prec)]
  exact ⟨by ring,by ring,by ring,by ring⟩

private theorem pow_two_dvd (e : ℕ) (he : 41 ≤ e) : (2:ℕ)^41∣2^e := by
  refine ⟨2^(e-41),?_⟩
  rw [←pow_add,show 41+(e-41)=e by omega]

/-- Exact canonical price normalization for both physical arms. The
valuation hypothesis is only the raw divisibility requirement. -/
theorem balances (s : Pair) (n u R : ℕ) (hn : 41 ≤ n) (hu : 41 ≤ u)
    (hl : rL s n ≤ R) (hr : rU s u ≤ R) :
    let c := route s
    let ML := 576*(lower s).mult*AL c n R (lower s).prec
    let MU := 576*(upper s).mult*AU c u R (upper s).prec
    rho c*3^(rL s n)*ML=9*2^(aL s n)*2^(h c)*3^R ∧
    rho c*3^(rU s u)*MU=9*2^(aU s u)*2^(h c)*3^R ∧
    (2:ℕ)^41∣ML ∧ (2:ℕ)^41∣MU ∧
    KL s*n+(lower s).prec ≤ R+o c ∧ KU s*u+(upper s).prec ≤ R+p c := by
  dsimp only
  obtain ⟨hHL,hHU,hKL,hKU,hρ,hcL,hcU,heL,heU,hmL,hmU,
    _,_,_,_,hj,hk,ho,hp⟩ := physical_data s
  have fL : n ≤ HL s*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hHL
  have fU : u ≤ HU s*u := by simpa only [one_mul] using Nat.mul_le_mul_right u hHU
  have vL : n ≤ KL s*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hKL
  have vU : u ≤ KU s*u := by simpa only [one_mul] using Nat.mul_le_mul_right u hKU
  have rl : KL s*n+(lower s).prec ≤ R+o (route s) := by
    unfold rL at hl
    omega
  have ru : KU s*u+(upper s).prec ≤ R+p (route s) := by
    unfold rU at hr
    omega
  have vl : rL s n+(R+o (route s)-KL s*n-(lower s).prec)=R := by
    unfold rL
    omega
  have vu : rU s u+(R+p (route s)-KU s*u-(upper s).prec)=R := by
    unfold rU
    omega
  have cl : logRho s+((lower s).extra-5)+5+(shiftL (route s)+HL s*n)=
      h (route s)+aL s n := by
    unfold aL
    omega
  have cu : logRho s+((upper s).extra-5)+5+(shiftU (route s)+HU s*u)=
      h (route s)+aU s u := by
    unfold aU
    omega
  have ml := WeightedCentreCanonicalPriceNow.literal_multiplier
    (logRho s) (h (route s)) (aL s n) (rL s n) R ((lower s).extra-5)
    (shiftL (route s)+HL s*n) (R+o (route s)-KL s*n-(lower s).prec)
    (by omega) cl vl
  have mu := WeightedCentreCanonicalPriceNow.literal_multiplier
    (logRho s) (h (route s)) (aU s u) (rU s u) R ((upper s).extra-5)
    (shiftU (route s)+HU s*u) (R+p (route s)-KU s*u-(upper s).prec)
    (by omega) cu vu
  have eL : (lower s).extra-5-1=(lower s).extra-6 := by omega
  have eU : (upper s).extra-5-1=(upper s).extra-6 := by omega
  rw [eL,←hmL,←hρ] at ml
  rw [eU,←hmU,←hρ] at mu
  change rho (route s)*3^(rL s n)*(576*(lower s).mult*AL (route s) n R (lower s).prec)=_ at ml
  change rho (route s)*3^(rU s u)*(576*(upper s).mult*AU (route s) u R (upper s).prec)=_ at mu
  have dl := pow_two_dvd (shiftL (route s)+HL s*n) (by omega)
  have du := pow_two_dvd (shiftU (route s)+HU s*u) (by omega)
  change (2:ℕ)^41∣2^(shiftL (route s)+HL s*n) at dl
  change (2:ℕ)^41∣2^(shiftU (route s)+HU s*u) at du
  have dL : (2:ℕ)^41∣AL (route s) n R (lower s).prec := dvd_mul_of_dvd_left dl _
  have dU : (2:ℕ)^41∣AU (route s) u R (upper s).prec := dvd_mul_of_dvd_left du _
  exact ⟨ml,mu,dvd_mul_of_dvd_right dL _,dvd_mul_of_dvd_right dU _,rl,ru⟩

/-- The fourteen exact-debt representatives have actual literal prices
at a supplied index without requiring the leading wallet test. -/
theorem representative_exact {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hmod : ∀ i, P.x i%1024=120)
    (hg : ∀ i, g i=9*f i-1) (s : Pair) (n u R : ℕ)
    (hn : 133 ≤ n) (hu : 133 ≤ u) (hJ : 20 ≤ J)
    (hl : rL s n ≤ R) (hr : rU s u ≤ R)
    (i : ℕ) (hraw : 3^R∣rho (route s)*P.x i+C (route s)) :
    ∃ zL zU : ℕ,
      let l := OriginalDirectSixRowsNow.C true zL
      let v := OriginalDirectSixRowsNow.C true zU
      0<l ∧ 0<v ∧ l%576=244 ∧ v%576=244 ∧ l%9=1 ∧ v%9=1 ∧
      UniversalIntegerRelay.W l=81000*l ∧ UniversalIntegerRelay.W v=81000*v ∧
      rho (route s)*3^(rL s n)*(l+(lower s).debt)=
        9*2^(aL s n)*(rho (route s)*P.x i+C (route s)) ∧
      rho (route s)*3^(rU s u)*(v+(upper s).debt)=
        9*2^(aU s u)*(rho (route s)*P.x i+C (route s)) ∧
      (2:ℕ)^133∣l+(lower s).debt ∧ (2:ℕ)^133∣v+(upper s).debt ∧
      shortcutStep^[J+aL s n] l=f i ∧ shortcutStep^[J+aU s u] v=9*f i-1 := by
  let c := route s
  let L := lower s
  let U := upper s
  obtain ⟨balL,balU,_,_,reqL,reqU⟩ := balances s n u R (by omega) (by omega) hl hr
  obtain ⟨hHL,hHU,_,_,_,_,_,_,_,_,_,_,_,_,_,hj,hk,_,_⟩ := physical_data s
  have bj : 0<JL c n J := by
    unfold JL
    dsimp only [c]
    omega
  have bk : 0<JU c u J := by
    unfold JU
    dsimp only [c]
    omega
  obtain ⟨w,zL,zU,wp,seed,lp,up,lr,ur,lu,uu,lf,uf,ml,mu,lt,ut⟩ :=
    exact_at_index P hDiff hmod hg c true L U n u R
      (by omega) (by omega) (by omega) reqL reqU bj bk i hraw
  have bL : rho c*3^(rL s n)*(OriginalDirectSixRowsNow.C true zL+L.debt)=
      9*2^(aL s n)*(rho c*P.x i+C c) := calc
    _ = (rho c*3^(rL s n)*(576*L.mult*AL c n R L.prec))*w := by rw [ml]; ring
    _ = _ := by rw [balL,seed]; ring
  have bU : rho c*3^(rU s u)*(OriginalDirectSixRowsNow.C true zU+U.debt)=
      9*2^(aU s u)*(rho c*P.x i+C c) := calc
    _ = (rho c*3^(rU s u)*(576*U.mult*AU c u R U.prec))*w := by rw [mu]; ring
    _ = _ := by rw [balU,seed]; ring
  have hn' : 133 ≤ shiftL c+HL s*n := by
    have h := Nat.mul_le_mul_right n hHL
    simp only [one_mul] at h
    omega
  have hu' : 133 ≤ shiftU c+HU s*u := by
    have h := Nat.mul_le_mul_right u hHU
    simp only [one_mul] at h
    omega
  have dL : (2:ℕ)^133∣AL c n R L.prec := by
    have hd : (2:ℕ)^133∣2^(shiftL c+HL s*n) := by
      refine ⟨2^(shiftL c+HL s*n-133),?_⟩
      rw [←pow_add,show 133+(shiftL c+HL s*n-133)=shiftL c+HL s*n by omega]
    exact dvd_mul_of_dvd_left hd _
  have dU : (2:ℕ)^133∣AU c u R U.prec := by
    have hd : (2:ℕ)^133∣2^(shiftU c+HU s*u) := by
      refine ⟨2^(shiftU c+HU s*u-133),?_⟩
      rw [←pow_add,show 133+(shiftU c+HU s*u-133)=shiftU c+HU s*u by omega]
    exact dvd_mul_of_dvd_left hd _
  have dl : (2:ℕ)^133∣OriginalDirectSixRowsNow.C true zL+L.debt := by
    rw [ml]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dL _) _
  have du : (2:ℕ)^133∣OriginalDirectSixRowsNow.C true zU+U.debt := by
    rw [mu]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dU _) _
  have clkL : JL c n J+L.extra=J+aL s n := by
    have nH : n ≤ (rot (WeightedCentreSevenCentrePrefixNow.bL (route s))).length*n := by
      simpa only [one_mul,HL] using Nat.mul_le_mul_right n hHL
    unfold JL aL HL
    dsimp only [c,L]
    omega
  have clkU : JU c u J+U.extra=J+aU s u := by
    have uH : u ≤ (rot (WeightedCentreSevenCentrePrefixNow.bU (route s))).length*u := by
      simpa only [one_mul,HU] using Nat.mul_le_mul_right u hHU
    unfold JU aU HU
    dsimp only [c,U]
    omega
  rw [clkL] at lt
  rw [clkU] at ut
  exact ⟨zL,zU,lp,up,lr,ur,lu,uu,lf,uf,bL,bU,dl,du,lt,ut⟩

/-- Sufficient pointwise physical bridge from the twelve representative
leading-coordinate pairs. It constructs actual distinct W1 donors,
rather than assuming that the frozen leading-price geometry is a
trajectory. A large-valuation grade is an explicit premise. -/
theorem representative_paid {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hmod : ∀ i, P.x i%1024=120)
    (hg : ∀ i, g i=9*f i-1) (s : Pair) (n u R dL dU : ℕ)
    (hn : 41 ≤ n) (hu : 41 ≤ u) (hJ : 20 ≤ J) (hq : q+2 ≤ 12)
    (hdL : 101 ≤ dL) (hdU : 101 ≤ dU)
    (hl : rL s n ≤ R) (hr : rU s u ≤ R)
    (cashL : 9*2^(dL+J+aL s n)<3^(q+2+rL s n))
    (cashU : 9*2^(dU+J+aU s u)<3^(q+2+rU s u))
    (ord : 2^(aU s u)*3^(rL s n)<2^(aL s n)*3^(rU s u))
    (i : ℕ) (hraw : 3^R∣rho (route s)*P.x i+C (route s)) :
    Receipt true (f i) (J+aL s n) (J+aU s u) dL dU := by
  let c := route s
  let L := lower s
  let U := upper s
  let ML := 576*L.mult*AL c n R L.prec
  let MU := 576*U.mult*AU c u R U.prec
  obtain ⟨balL,balU,divL,divU,reqL,reqU⟩ := balances s n u R hn hu hl hr
  obtain ⟨hHL,hHU,_,_,rhoEq,_,_,_,_,_,_,dposL,dposU,dmax,hC,hj,hk,_,_⟩ := physical_data s
  have hp : 0<rho c := by dsimp [c]; rw [rhoEq]; positivity
  have hcl := (WeightedCentreCanonicalPriceNow.cash_iff (rho c) (2^(h c)) R
    (q+2) J dL (rL s n) (aL s n) ML (by positivity) balL).mpr cashL
  have hcu := (WeightedCentreCanonicalPriceNow.cash_iff (rho c) (2^(h c)) R
    (q+2) J dU (rU s u) (aU s u) MU (by positivity) balU).mpr cashU
  have hor := (WeightedCentreCanonicalPriceNow.order_iff (rho c) (2^(h c)) R
    (rL s n) (rU s u) (aL s n) (aU s u) ML MU hp (by positivity) balL balU).mpr ord
  have cashL' : rho c*2^(dL+J)*ML*3^0<2^(h c)*3^(q+2)*3^R := by
    simp only [pow_zero,mul_one]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hcl
  have cashU' : rho c*2^(dU+J)*MU*3^0<2^(h c)*3^(q+2)*3^R := by
    simp only [pow_zero,mul_one]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hcu
  have ord' : MU*3^0*3^R<ML*3^0*3^R := by
    simp only [pow_zero,mul_one]
    exact Nat.mul_lt_mul_of_pos_right hor (by positivity)
  have b := WeightedCentreSevenCentreScheduleNow.reduced_budget
    (rho c) (2^(h c)) (C c) R (q+2) J dL dU ML MU L.debt U.debt R R 0 0
    hp hC hq hJ hdL hdU dposL dposU dmax (by omega) (by omega) divL divU
    cashL' cashU' ord'
  simp only [add_zero,Nat.sub_self,pow_zero,mul_one] at b
  have bj : 0<JL c n J := by unfold JL; dsimp only [c]; omega
  have bk : 0<JU c u J := by unfold JU; dsimp only [c]; omega
  have receipt := paid_at_index P hDiff hmod hg c true L U n u R dL dU
    (by omega) (by omega) (by omega) reqL reqU bj bk b i hraw
  have clkL : JL c n J+L.extra=J+aL s n := by
    have nH : n ≤ (rot (WeightedCentreSevenCentrePrefixNow.bL (route s))).length*n := by
      simpa only [one_mul,HL] using Nat.mul_le_mul_right n hHL
    unfold JL aL HL
    dsimp only [c,L]
    omega
  have clkU : JU c u J+U.extra=J+aU s u := by
    have uH : u ≤ (rot (WeightedCentreSevenCentrePrefixNow.bU (route s))).length*u := by
      simpa only [one_mul,HU] using Nat.mul_le_mul_right u hHU
    unfold JU aU HU
    dsimp only [c,U]
    omega
  rw [clkL,clkU] at receipt
  exact receipt

/-- On the actual grade, both labels are purchased at the matching
W1 Below by the selected pointwise pair. Unlike a cofinal refinement
the grade is not shifted to manufacture the required valuation. -/
theorem pointwise_labels (t IL IU dL dU : ℕ)
    (hL : 101 ≤ dL) (hU : 101 ≤ dU)
    (hIL : IL<PureIntegerRelayTail.a t) (hIU : IU<PureIntegerRelayTail.a t)
    (hit : Receipt true (PureIntegerRelayTail.B t) IL IU dL dU) :
    ∃ cL cU i k : ℕ,
      0<cL ∧ 0<cU ∧ cL%576=244 ∧ cU%576=244 ∧
      UniversalIntegerRelay.W cL=81000*cL ∧ UniversalIntegerRelay.W cU=81000*cU ∧
      cU<cL ∧ UniversalIntegerRelay.W cU<UniversalIntegerRelay.W cL ∧
      UniversalIntegerRelay.W cL<UniversalIntegerRelay.W (PureIntegerRelayTail.B t) ∧
      2^dL*cL<PureIntegerRelayTail.B t ∧ 2^dU*cU<PureIntegerRelayTail.B t ∧
      i ≤ IL ∧ k ≤ IU ∧ i<PureIntegerRelayTail.a t ∧ k<PureIntegerRelayTail.a t ∧
      shortcutStep^[i] cL=PureIntegerRelayTail.B t ∧
      shortcutStep^[k] cU=9*PureIntegerRelayTail.B t-1 ∧
      ∀ P : ℕ→Prop, (∀ z,P z ↔ P (shortcutStep z)) →
        TriplingAgreementBelowWith UniversalIntegerRelay.W P
          (PureIntegerRelayTail.B t) →
        (P (PureIntegerRelayTail.B t) ↔ P 1) ∧
        (P (9*PureIntegerRelayTail.B t-1) ↔ P 1) := by
  obtain ⟨zL,zU,kL,kU,bL,bU,pl,pu,order,sl,su,cl,cu⟩ := hit
  obtain ⟨lp,lr,_,lf⟩ := pl
  obtain ⟨up,ur,_,uf⟩ := pu
  let l := OriginalDirectSixRowsNow.C true zL
  let u := OriginalDirectSixRowsNow.C true zU
  have hkL : kL<PureIntegerRelayTail.a t := by omega
  have hkU : kU<PureIntegerRelayTail.a t := by omega
  have wn : UniversalIntegerRelay.W u<UniversalIntegerRelay.W l := by
    dsimp [u,l]
    rw [uf,lf]
    omega
  have hp2 : 1 ≤ (2:ℕ)^dL := Nat.succ_le_of_lt (by positivity)
  have hsize : l<PureIntegerRelayTail.B t := by
    have h := Nat.mul_le_mul_right l hp2
    rw [one_mul] at h
    change 2^dL*l<PureIntegerRelayTail.B t at sl
    omega
  have wp : UniversalIntegerRelay.W l<UniversalIntegerRelay.W (PureIntegerRelayTail.B t) := by
    dsimp only [l]
    rw [lf]
    change 81000*l<EvenCoverActualParent.W (PureIntegerRelayTail.B t)
    rw [PureIntegerRelayTail.parent_fee]
    omega
  refine ⟨l,u,kL,kU,lp,up,lr,ur,lf,uf,order,wn,wp,sl,su,bL,bU,hkL,hkU,cl,cu,?_⟩
  intro Q inv below
  exact ⟨PureCompatibleModNineBandsNow.paid_label Q t _ dL kL _ inv below hL lp sl cl,
    PureCompatibleModNineBandsNow.paid_label Q t _ dU kU _ inv below hU up su cu⟩

#print axioms code_cover
#print axioms debt_code_cover
#print axioms physical_data
#print axioms physical_debt
#print axioms representative_exact
#print axioms metadata
#print axioms coordinates
#print axioms balances
#print axioms representative_paid
#print axioms pointwise_labels
end CollatzConjecture.WeightedCentreParetoPhysicalNow
