import Collatz.Community.Ledger.WeightedCentreParetoPhysicalNow

namespace CollatzConjecture.WeightedCentreParetoTransportNow
open Function
open WeightedCentreParetoMenuNow
open WeightedCentreParetoPhysicalNow (Pair code code_cover route aL aU rL rU coordinates representative_paid)
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
open WeightedCentreWholeFastRawCashNow (Receipt)
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-- This strengthens the already pinned signed-shift check using only
the same 431 literal move records. Fixed-point repeats lose at most 29;
the other two fixed words lose at most 152. Thus the translated repeats
are still well inside the large-repeat regime of the physical bridge. -/
def strong (m : Move) : Bool :=
  decide ((if (lowerAt m.src).b=1 then (-29 : ℤ) else -152) ≤ m.sL ∧
    (if (upperAt m.src).b=1 then (-29 : ℤ) else -152) ≤ m.sU)

theorem strong_shift (m : Move) (hm : m∈moves) :
    (if (lowerAt m.src).b=1 then (-29 : ℤ) else -152) ≤ m.sL ∧
    (if (upperAt m.src).b=1 then (-29 : ℤ) else -152) ≤ m.sU := by
  have h : moves.all strong=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) m hm)

theorem source_unit (c : Choice) (hc : c∈allChoices) :
    Nat.Coprime 3 (routeAt c).rho := by
  have h : allChoices.all (fun s=>decide (Nat.Coprime 3 (routeAt s).rho))=true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) c hc)

private def bounds (s : Choice) : Bool :=
  decide (6 ≤ offset (routeAt s) (lowerAt s) false ∧
    6 ≤ offset (routeAt s) (upperAt s) true ∧
    trits (routeAt s) (lowerAt s) false ≤ 8 ∧
    trits (routeAt s) (upperAt s) true ≤ 8)

theorem source_bounds (c : Choice) (hc : c∈allChoices) :
    6 ≤ offset (routeAt c) (lowerAt c) false ∧
    6 ≤ offset (routeAt c) (upperAt c) true ∧
    trits (routeAt c) (lowerAt c) false ≤ 8 ∧
    trits (routeAt c) (upperAt c) true ≤ 8 := by
  have h : allChoices.all bounds=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) c hc)

/-- If the two power slopes are ordered, impossibility of the leading
cash inequality at one repeat cap excludes all smaller repeats. -/
private theorem count_barrier (h k N n : ℕ) (hn : n ≤ N)
    (sl : (2:ℕ)^h ≤ 3^k)
    (stop : (3:ℕ)^(20+k*N) ≤ 2^(127+h*N))
    (cash : (2:ℕ)^(127+h*n)<3^(20+k*n)) : False := by
  have hN : N=n+(N-n) := by omega
  have eh : h*N=h*n+h*(N-n) := calc
    _ = h*(n+(N-n)) := congrArg (fun x : ℕ=>h*x) hN
    _ = _ := by ring
  have ek : k*N=k*n+k*(N-n) := calc
    _ = k*(n+(N-n)) := congrArg (fun x : ℕ=>k*x) hN
    _ = _ := by ring
  have sm : (2:ℕ)^(h*(N-n)) ≤ 3^(k*(N-n)) := by
    simp only [pow_mul]
    exact Nat.pow_le_pow_left sl _
  have bad : (2:ℕ)^(127+h*N)<3^(20+k*N) := calc
    _ = 2^(127+h*n)*2^(h*(N-n)) := by rw [eh,←add_assoc,pow_add]
    _ < 3^(20+k*n)*2^(h*(N-n)) := Nat.mul_lt_mul_of_pos_right cash (by positivity)
    _ ≤ 3^(20+k*n)*3^(k*(N-n)) := Nat.mul_le_mul_left _ sm
    _ = 3^(20+k*N) := by rw [ek]; simp only [pow_add]; ring
  exact (not_lt_of_ge stop) bad

/-- Large-repeat transport is automatic from a strict paid leading
comparison. Only universal seed bounds J>=20, P<=12 are needed, not the
nine seed-specific repeat thresholds. -/
theorem cash_repeats (b n a r P J d : ℕ) (A R : ℤ)
    (ha : 6 ≤ A) (hr : R ≤ 8) (hp : P ≤ 12) (hJ : 20 ≤ J) (hd : 101 ≤ d)
    (ca : (a:ℤ)=A+H b*n) (cr : (r:ℤ)=R+K b*n)
    (cash : 9*2^(d+J+a)<3^(P+r)) :
    (if b=1 then 70 else 193) ≤ n := by
  have weak : (2:ℕ)^(d+J+a)<3^(P+r) := by
    have h := Nat.mul_le_mul_right (2^(d+J+a)) (by decide : 1 ≤ (9:ℕ))
    rw [one_mul] at h
    exact h.trans_lt cash
  by_cases hb : b=1
  · simp [hb,H,K] at ca cr ⊢
    by_contra! low
    have h1 : (2:ℕ)^(127+n) ≤ 2^(d+J+a) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (3:ℕ)^(P+r) ≤ 3^(20+n) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact count_barrier 1 1 69 n (by omega) (by decide) (by decide)
      (by simpa using h1.trans_lt (weak.trans_le h2))
  · simp [hb,H,K] at ca cr ⊢
    by_contra! low
    have h1 : (2:ℕ)^(127+3*n) ≤ 2^(d+J+a) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (3:ℕ)^(P+r) ≤ 3^(20+2*n) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact count_barrier 3 2 192 n (by omega) (by decide) (by decide)
      (h1.trans_lt (weak.trans_le h2))

/-- Extract the exact transport information from the existing certificate
without evaluating a grade or re-solving an old schedule. -/
theorem move_data (m : Move) (hm : good m=true) :
    m.dst∈retained ∧
    (routeAt m.src).C*(routeAt m.dst).rho=(routeAt m.dst).C*(routeAt m.src).rho ∧
    (3:ℕ)^m.jL ≤ 2^m.iL ∧ (3:ℕ)^m.jU*2^m.iL ≤ 3^m.jL*2^m.iU ∧
    ((lowerAt m.src).row=303 → 17 ≤ m.jL ∧ 17 ≤ m.jU ∧ 27 ≤ m.iL ∧ 27 ≤ m.iU) ∧
    H (lowerAt m.src).b=H (lowerAt m.dst).b ∧
    K (lowerAt m.src).b=K (lowerAt m.dst).b ∧
    H (upperAt m.src).b=H (upperAt m.dst).b ∧
    K (upperAt m.src).b=K (upperAt m.dst).b ∧
    offset (routeAt m.src) (lowerAt m.src) false =
      offset (routeAt m.dst) (lowerAt m.dst) false+H (lowerAt m.src).b*m.sL+m.iL ∧
    trits (routeAt m.src) (lowerAt m.src) false =
      trits (routeAt m.dst) (lowerAt m.dst) false+K (lowerAt m.src).b*m.sL+m.jL ∧
    offset (routeAt m.src) (upperAt m.src) true =
      offset (routeAt m.dst) (upperAt m.dst) true+H (upperAt m.src).b*m.sU+m.iU ∧
    trits (routeAt m.src) (upperAt m.src) true =
      trits (routeAt m.dst) (upperAt m.dst) true+K (upperAt m.src).b*m.sU+m.jU := by
  simp only [good,armGood,Bool.and_eq_true,decide_eq_true_eq] at hm
  tauto

private theorem upper_factor (iL iU jL jU : ℕ)
    (hL : (3:ℕ)^jL ≤ 2^iL) (hU : (3:ℕ)^jU*2^iL ≤ 3^jL*2^iU) :
    (3:ℕ)^jU ≤ 2^iU := by
  by_contra! bad
  have e : (2:ℕ)^iU*2^iL<3^jU*2^iL :=
    Nat.mul_lt_mul_of_pos_right bad (by positivity)
  have f : (3:ℕ)^jL*2^iU ≤ 2^iL*2^iU := Nat.mul_le_mul_right _ hL
  rw [mul_comm (2^iU) (2^iL)] at e
  omega

/-- Integer-only cash transport; no rounding or logarithmic comparison. -/
theorem cash_reduce (P J d a r i j : ℕ) (h : (3:ℕ)^j ≤ 2^i)
    (cash : 9*2^(d+J+(a+i))<3^(P+(r+j))) :
    9*2^(d+J+a)<3^(P+r) := by
  by_contra! bad
  exact (not_lt_of_ge (show 3^(P+(r+j)) ≤ 9*2^(d+J+(a+i)) from calc
    _ = (3:ℕ)^(P+r)*3^j := by rw [←pow_add]; congr 1 <;> omega
    _ ≤ (9*2^(d+J+a))*2^i := Nat.mul_le_mul bad h
    _ = 9*2^(d+J+(a+i)) := by rw [mul_assoc,←pow_add,add_assoc (d+J) a i])) cash

/-- Integer-only strict ordering transport for both simultaneous moves. -/
theorem order_reduce (aL aU rL rU iL iU jL jU : ℕ)
    (h : (3:ℕ)^jU*2^iL ≤ 3^jL*2^iU)
    (ord : 2^(aU+iU)*3^(rL+jL)<2^(aL+iL)*3^(rU+jU)) :
    2^aU*3^rL<2^aL*3^rU := by
  by_contra! bad
  exact (not_lt_of_ge (show 2^(aL+iL)*3^(rU+jU) ≤ 2^(aU+iU)*3^(rL+jL) from calc
    _ = (2^aL*3^rU)*((3:ℕ)^jU*2^iL) := by simp only [pow_add];ring
    _ ≤ (2^aU*3^rL)*(3^jL*2^iU) := Nat.mul_le_mul bad h
    _ = _ := by simp only [pow_add];ring)) ord

/-- The same rational centre gives the same divisibility at every
depth, even when the two prefix maps use different unit denominators. -/
theorem transport_raw (rho rho' C C' x R : ℕ)
    (hu : Nat.Coprime 3 rho) (eq : C*rho'=C'*rho)
    (h : 3^R∣rho*x+C) : 3^R∣rho'*x+C' := by
  have bal : rho*(rho'*x+C')=rho'*(rho*x+C) := by
    calc
      _ = rho*rho'*x+C'*rho := by ring
      _ = rho*rho'*x+C*rho' := by rw [eq]
      _ = _ := by ring
  apply (hu.pow_left R).dvd_of_dvd_mul_left
  rw [bal]
  exact dvd_mul_of_dvd_right h _

/-- The exact 431-member common-row certificate reduces any sufficiently
large strictly feasible *leading* pair to an actual row244 pair on the
same supplied raw valuation grade. Both independent caps survive and
the valuation requirement can only decrease. The separate late converse
is needed before this can be used for arbitrary actual frozen-menu
receipts, not assumed here. -/
theorem replace_paid {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hmod : ∀ i, P.x i%1024=120)
    (hg : ∀ i, g i=9*f i-1)
    (src : Choice) (hsrc : src∈allChoices)
    (n u aL0 aU0 rL0 rU0 R dL dU capL capU : ℕ)
    (hJ : 20 ≤ J) (hq : q+2 ≤ 12) (hdL : 101 ≤ dL) (hdU : 101 ≤ dU)
    (al : (aL0:ℤ)=offset (routeAt src) (lowerAt src) false+H (lowerAt src).b*n)
    (au : (aU0:ℤ)=offset (routeAt src) (upperAt src) true+H (upperAt src).b*u)
    (rl : (rL0:ℤ)=trits (routeAt src) (lowerAt src) false+K (lowerAt src).b*n)
    (ru : (rU0:ℤ)=trits (routeAt src) (upperAt src) true+K (upperAt src).b*u)
    (vL : rL0 ≤ R) (vU : rU0 ≤ R) (cL : J+aL0 ≤ capL) (cU : J+aU0 ≤ capU)
    (cashL : 9*2^(dL+J+aL0)<3^(q+2+rL0))
    (cashU : 9*2^(dU+J+aU0)<3^(q+2+rU0))
    (ord : 2^aU0*3^rL0<2^aL0*3^rU0) :
    ∃ s : Pair, ∃ n' u' : ℕ,
      rL s n' ≤ rL0 ∧ rU s u' ≤ rU0 ∧
      J+aL s n' ≤ capL ∧ J+aU s u' ≤ capU ∧
      ((lowerAt src).row=303 →
        rL s n'+17 ≤ rL0 ∧ rU s u'+17 ≤ rU0 ∧
        aL s n'+27 ≤ aL0 ∧ aU s u'+27 ≤ aU0) ∧
      (routeAt src).C*WeightedCentreSevenCentrePrefixNow.rho (route s)=
        WeightedCentreSevenCentrePrefixNow.C (route s)*(routeAt src).rho ∧
      (∀ V : ℕ, rL s n' ≤ V → rU s u' ≤ V → ∀ idx : ℕ,
        3^V∣WeightedCentreSevenCentrePrefixNow.rho (route s)*P.x idx+
          WeightedCentreSevenCentrePrefixNow.C (route s) →
        Receipt true (f idx) (J+aL s n') (J+aU s u') dL dU) ∧
      (∀ idx : ℕ, 3^R∣(routeAt src).rho*P.x idx+(routeAt src).C →
        Receipt true (f idx) (J+aL s n') (J+aU s u') dL dU) := by
  obtain ⟨aMinL,aMinU,rMaxL,rMaxU⟩ := source_bounds src hsrc
  have hn := cash_repeats (lowerAt src).b n aL0 rL0 (q+2) J dL
    _ _ aMinL rMaxL hq hJ hdL al rl cashL
  have hu := cash_repeats (upperAt src).b u aU0 rU0 (q+2) J dU
    _ _ aMinU rMaxU hq hJ hdU au ru cashU
  obtain ⟨m,hm,hms,goodm⟩ := covered src hsrc
  obtain ⟨ds,ce,facL,facU,saves,HL,KL,HU,KU,xL,yL,xU,yU⟩ := move_data m goodm
  obtain ⟨s,hs⟩ := code_cover m.dst ds
  have ssh := strong_shift m hm
  rw [hms] at ssh
  obtain ⟨shL,shU⟩ := ssh
  let n' := ((n:ℤ)+m.sL).toNat
  let u' := ((u:ℤ)+m.sU).toNat
  have nn : 41 ≤ (n:ℤ)+m.sL := by
    by_cases h : (lowerAt src).b=1 <;> simp [h] at hn shL <;> omega
  have uu : 41 ≤ (u:ℤ)+m.sU := by
    by_cases h : (upperAt src).b=1 <;> simp [h] at hu shU <;> omega
  have ne : (n':ℤ)=(n:ℤ)+m.sL := Int.toNat_of_nonneg (by omega)
  have ue : (u':ℤ)=(u:ℤ)+m.sU := Int.toNat_of_nonneg (by omega)
  have hn' : 41 ≤ n' := by omega
  have hu' : 41 ≤ u' := by omega
  obtain ⟨al',au',rl',ru'⟩ := coordinates s n' u' hn' hu'
  rw [hs,ne] at al' rl'
  rw [hs,ue] at au' ru'
  rw [←HL] at al'
  rw [←KL] at rl'
  rw [←HU] at au'
  rw [←KU] at ru'
  rw [←hms,xL] at al
  rw [←hms,yL] at rl
  rw [←hms,xU] at au
  rw [←hms,yU] at ru
  have eal : aL0=aL s n'+m.iL := by
    have e : (aL0:ℤ)=(aL s n':ℤ)+m.iL := by rw [al,al'];ring
    omega
  have erl : rL0=rL s n'+m.jL := by
    have e : (rL0:ℤ)=(rL s n':ℤ)+m.jL := by rw [rl,rl'];ring
    omega
  have eau : aU0=aU s u'+m.iU := by
    have e : (aU0:ℤ)=(aU s u':ℤ)+m.iU := by rw [au,au'];ring
    omega
  have eru : rU0=rU s u'+m.jU := by
    have e : (rU0:ℤ)=(rU s u':ℤ)+m.jU := by rw [ru,ru'];ring
    omega
  rw [eal,erl] at cashL
  rw [eau,eru] at cashU
  rw [eal,eau,erl,eru] at ord
  have lpay := cash_reduce _ _ _ _ _ _ _ facL cashL
  have upay := cash_reduce _ _ _ _ _ _ _ (upper_factor _ _ _ _ facL facU) cashU
  have ord' := order_reduce _ _ _ _ _ _ _ _ facU ord
  obtain ⟨den,cen,_⟩ := WeightedCentreParetoPhysicalNow.metadata s
  rw [hs] at den cen
  rw [den,cen,hms] at ce
  have many (V : ℕ) (vl : rL s n' ≤ V) (vu : rU s u' ≤ V) (idx : ℕ)
      (raw : 3^V∣WeightedCentreSevenCentrePrefixNow.rho (route s)*P.x idx+
        WeightedCentreSevenCentrePrefixNow.C (route s)) :
      Receipt true (f idx) (J+aL s n') (J+aU s u') dL dU :=
    representative_paid P hDiff hmod hg s n' u' V dL dU
      hn' hu' hJ hq hdL hdU vl vu lpay upay ord' idx raw
  refine ⟨s,n',u',by omega,by omega,by omega,by omega,?_,ce,many,?_⟩
  · intro row303
    rw [hms] at saves
    obtain ⟨h1,h2,h3,h4⟩ := saves row303
    exact ⟨by omega,by omega,by omega,by omega⟩
  · intro idx raw
    have rr := transport_raw _ _ _ _ _ _ (source_unit src hsrc) ce raw
    exact many R (by omega) (by omega) idx rr

private theorem actual_count_barrier (h k N n : ℕ) (hn : n ≤ N)
    (sl : (2:ℕ)^h ≤ 3^k)
    (stop : (3:ℕ)^(20+k*N) ≤ 2^(126+h*N))
    (cash : (2:ℕ)^(126+h*n)<3^(20+k*n)) : False := by
  have hN : N=n+(N-n) := by omega
  have eh : h*N=h*n+h*(N-n) := calc
    _ = h*(n+(N-n)) := congrArg (fun x : ℕ=>h*x) hN
    _ = _ := by ring
  have ek : k*N=k*n+k*(N-n) := calc
    _ = k*(n+(N-n)) := congrArg (fun x : ℕ=>k*x) hN
    _ = _ := by ring
  have sm : (2:ℕ)^(h*(N-n)) ≤ 3^(k*(N-n)) := by
    simp only [pow_mul]
    exact Nat.pow_le_pow_left sl _
  have bad : (2:ℕ)^(126+h*N)<3^(20+k*N) := calc
    _ = 2^(126+h*n)*2^(h*(N-n)) := by rw [eh,←add_assoc,pow_add]
    _ < 3^(20+k*n)*2^(h*(N-n)) := Nat.mul_lt_mul_of_pos_right cash (by positivity)
    _ ≤ 3^(20+k*n)*3^(k*(N-n)) := Nat.mul_le_mul_left _ sm
    _ = 3^(20+k*N) := by rw [ek]; simp only [pow_add]; ring
  exact (not_lt_of_ge stop) bad

/-- Actual cash implies this weaker power comparison; it is enough
for the uniform source and translated repeat floors. -/
theorem actual_cash_repeats (b n a r P J d : ℕ) (A R : ℤ)
    (ha : 6 ≤ A) (hr : R ≤ 8) (hp : P ≤ 12) (hJ : 20 ≤ J) (hd : 101 ≤ d)
    (ca : (a:ℤ)=A+H b*n) (cr : (r:ℤ)=R+K b*n)
    (cash : 9*2^(d+J+a)<2*3^(P+r)) :
    (if b=1 then 162 else 555) ≤ n := by
  have weak : (2:ℕ)^(d+J+a)<3^(P+r) := by omega
  by_cases hb : b=1
  · simp [hb,H,K] at ca cr ⊢
    by_contra! low
    have h1 : (2:ℕ)^(126+n) ≤ 2^(d+J+a) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (3:ℕ)^(P+r) ≤ 3^(20+n) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact actual_count_barrier 1 1 161 n (by omega) (by decide) (by decide)
      (by simpa using h1.trans_lt (weak.trans_le h2))
  · simp [hb,H,K] at ca cr ⊢
    by_contra! low
    have h1 : (2:ℕ)^(126+3*n) ≤ 2^(d+J+a) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (3:ℕ)^(P+r) ≤ 3^(20+2*n) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact actual_count_barrier 3 2 554 n (by omega) (by decide) (by decide)
      (h1.trans_lt (weak.trans_le h2))

/-- Exact same-index physical replacement from a certified repaired move.
The source augmented prices must have their literal canonical values;
the source repeat floor, lattice and nonintersection are explicit
premises, derived in the paper from actual cash and frozen metadata.
Exact paid witnesses on the retained literal family, including the
physical time and both canonical augmented-price equations. -/
def LiteralTarget (s : Pair) (x B J n u dL dU : ℕ) : Prop :=
  133 ≤ n ∧ 133 ≤ u ∧ ∃ cL cU : ℕ,
    0<cL ∧ 0<cU ∧ cL%576=244 ∧ cU%576=244 ∧
    cL%9=1 ∧ cU%9=1 ∧
    UniversalIntegerRelay.W cL=81000*cL ∧ UniversalIntegerRelay.W cU=81000*cU ∧
    WeightedCentreSevenCentrePrefixNow.rho (route s)*3^(rL s n)*
      (cL+(WeightedCentreParetoPhysicalNow.lower s).debt)=
        9*2^(aL s n)*(WeightedCentreSevenCentrePrefixNow.rho (route s)*x+
          WeightedCentreSevenCentrePrefixNow.C (route s)) ∧
    WeightedCentreSevenCentrePrefixNow.rho (route s)*3^(rU s u)*
      (cU+(WeightedCentreParetoPhysicalNow.upper s).debt)=
        9*2^(aU s u)*(WeightedCentreSevenCentrePrefixNow.rho (route s)*x+
          WeightedCentreSevenCentrePrefixNow.C (route s)) ∧
    cU<cL ∧ 2^dL*cL<B ∧ 2^dU*cU<B ∧
    shortcutStep^[J+aL s n] cL=B ∧ shortcutStep^[J+aU s u] cU=9*B-1

theorem actual_move_at_index {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hmod : ∀ i, P.x i%1024=120)
    (hg : ∀ i, g i=9*f i-1) (src : Choice) (hsrc : src∈allChoices)
    (n u aL0 aU0 rL0 rU0 R dL dU capL capU idx cL0 cU0 : ℕ)
    (hJ : 20 ≤ J)
    (hn : (if (lowerAt src).b=1 then 162 else 555) ≤ n)
    (hu : (if (upperAt src).b=1 then 162 else 555) ≤ u)
    (al : (aL0:ℤ)=offset (routeAt src) (lowerAt src) false+H (lowerAt src).b*n)
    (au : (aU0:ℤ)=offset (routeAt src) (upperAt src) true+H (upperAt src).b*u)
    (rl : (rL0:ℤ)=trits (routeAt src) (lowerAt src) false+K (lowerAt src).b*n)
    (ru : (rU0:ℤ)=trits (routeAt src) (upperAt src) true+K (upperAt src).b*u)
    (vL : rL0 ≤ R) (vU : rU0 ≤ R) (cL : J+aL0 ≤ capL) (cU : J+aU0 ≤ capU)
    (raw : 3^R∣(routeAt src).rho*P.x idx+(routeAt src).C)
    (srcL : (routeAt src).rho*3^rL0*(cL0+debtAt src.lower)=
      9*2^aL0*((routeAt src).rho*P.x idx+(routeAt src).C))
    (srcU : (routeAt src).rho*3^rU0*(cU0+debtAt src.upper)=
      9*2^aU0*((routeAt src).rho*P.x idx+(routeAt src).C))
    (debtL : debtAt src.lower<2^37) (debtU : debtAt src.upper<2^37)
    (bigL : 64*2^37 ≤ cL0+debtAt src.lower)
    (bigU : 64*2^37 ≤ cU0+debtAt src.upper)
    (latL : (2:ℕ)^162∣cL0+debtAt src.lower)
    (latU : (2:ℕ)^162∣cU0+debtAt src.upper)
    (ne : cL0+debtAt src.lower≠cU0+debtAt src.upper)
    (ord : cU0<cL0) (cashL : 2^dL*cL0<f idx) (cashU : 2^dU*cU0<f idx) :
    ∃ s : Pair, ∃ n' u' : ℕ,
      rL s n' ≤ rL0 ∧ rU s u' ≤ rU0 ∧
      J+aL s n' ≤ capL ∧ J+aU s u' ≤ capU ∧
      ((lowerAt src).row=303 →
        rL s n'+17 ≤ rL0 ∧ rU s u'+17 ≤ rU0 ∧
        aL s n'+27 ≤ aL0 ∧ aU s u'+27 ≤ aU0) ∧
      Receipt true (f idx) (J+aL s n') (J+aU s u') dL dU ∧
      LiteralTarget s (P.x idx) (f idx) J n' u' dL dU := by
  obtain ⟨m,hm,hms,goodm⟩ := debt_covered src hsrc
  have G := goodm
  simp only [actualGood,armGood,Bool.and_eq_true,decide_eq_true_eq] at G
  have ds : m.dst∈debtRetained := by tauto
  have ce : (routeAt m.src).C*(routeAt m.dst).rho=(routeAt m.dst).C*(routeAt m.src).rho := by tauto
  have facU : (3:ℕ)^m.jU*2^m.iL ≤ 3^m.jL*2^m.iU := by tauto
  have saves : (lowerAt m.src).row=303 → m.dst∈retained ∧
      17 ≤ m.jL ∧ 17 ≤ m.jU ∧ 27 ≤ m.iL ∧ 27 ≤ m.iU := by tauto
  have shL : (if (lowerAt m.src).b=1 then (-29:ℤ) else -152) ≤ m.sL := by tauto
  have shU : (if (upperAt m.src).b=1 then (-29:ℤ) else -152) ≤ m.sU := by tauto
  have discL : discount m.src.lower m.dst.lower m.iL m.jL := by tauto
  have discU : discount m.src.upper m.dst.upper m.iU m.jU := by tauto
  have HL : H (lowerAt m.src).b=H (lowerAt m.dst).b := by tauto
  have KL : K (lowerAt m.src).b=K (lowerAt m.dst).b := by tauto
  have HU : H (upperAt m.src).b=H (upperAt m.dst).b := by tauto
  have KU : K (upperAt m.src).b=K (upperAt m.dst).b := by tauto
  have xL : offset (routeAt m.src) (lowerAt m.src) false =
      offset (routeAt m.dst) (lowerAt m.dst) false+H (lowerAt m.src).b*m.sL+m.iL := by tauto
  have yL : trits (routeAt m.src) (lowerAt m.src) false =
      trits (routeAt m.dst) (lowerAt m.dst) false+K (lowerAt m.src).b*m.sL+m.jL := by tauto
  have xU : offset (routeAt m.src) (upperAt m.src) true =
      offset (routeAt m.dst) (upperAt m.dst) true+H (upperAt m.src).b*m.sU+m.iU := by tauto
  have yU : trits (routeAt m.src) (upperAt m.src) true =
      trits (routeAt m.dst) (upperAt m.dst) true+K (upperAt m.src).b*m.sU+m.jU := by tauto
  obtain ⟨s,hs⟩ := WeightedCentreParetoPhysicalNow.debt_code_cover m.dst ds
  rw [hms] at shL shU
  let n' := ((n:ℤ)+m.sL).toNat
  let u' := ((u:ℤ)+m.sU).toNat
  have nn : 133 ≤ (n:ℤ)+m.sL := by
    by_cases h : (lowerAt src).b=1 <;> simp [h] at hn shL <;> omega
  have uu : 133 ≤ (u:ℤ)+m.sU := by
    by_cases h : (upperAt src).b=1 <;> simp [h] at hu shU <;> omega
  have en : (n':ℤ)=(n:ℤ)+m.sL := Int.toNat_of_nonneg (by omega)
  have eu : (u':ℤ)=(u:ℤ)+m.sU := Int.toNat_of_nonneg (by omega)
  have hn' : 133 ≤ n' := by omega
  have hu' : 133 ≤ u' := by omega
  obtain ⟨al',au',rl',ru'⟩ := coordinates s n' u' (by omega) (by omega)
  rw [hs,en] at al' rl'
  rw [hs,eu] at au' ru'
  rw [←HL] at al'
  rw [←KL] at rl'
  rw [←HU] at au'
  rw [←KU] at ru'
  rw [←hms,xL] at al
  rw [←hms,yL] at rl
  rw [←hms,xU] at au
  rw [←hms,yU] at ru
  have eal : aL0=aL s n'+m.iL := by
    have e : (aL0:ℤ)=(aL s n':ℤ)+m.iL := by rw [al,al'];ring
    omega
  have erl : rL0=rL s n'+m.jL := by
    have e : (rL0:ℤ)=(rL s n':ℤ)+m.jL := by rw [rl,rl'];ring
    omega
  have eau : aU0=aU s u'+m.iU := by
    have e : (aU0:ℤ)=(aU s u':ℤ)+m.iU := by rw [au,au'];ring
    omega
  have eru : rU0=rU s u'+m.jU := by
    have e : (rU0:ℤ)=(rU s u':ℤ)+m.jU := by rw [ru,ru'];ring
    omega
  obtain ⟨den,cen,_⟩ := WeightedCentreParetoPhysicalNow.metadata s
  rw [hs] at den cen
  rw [den,cen,hms] at ce
  have raw' := transport_raw _ _ _ _ _ _ (source_unit src hsrc) ce raw
  obtain ⟨zL,zU,lp,up,lr,ur,lu,uu',lf,uf,priceL,priceU,latticeL,latticeU,lt,ut⟩ :=
    WeightedCentreParetoPhysicalNow.representative_exact P hDiff hmod hg s n' u' R hn' hu' hJ
      (by omega) (by omega) idx raw'
  obtain ⟨dl,du,_,_,dmaxL,dmaxU⟩ := WeightedCentreParetoPhysicalNow.physical_debt s
  let cL' := OriginalDirectSixRowsNow.C true zL
  let cU' := OriginalDirectSixRowsNow.C true zU
  have hp : 0<(routeAt src).rho := by
    have h := source_unit src hsrc
    by_contra! e
    rw [show (routeAt src).rho=0 by omega] at h
    exact (by decide : ¬ Nat.Coprime 3 0) h
  have hp' : 0<WeightedCentreSevenCentrePrefixNow.rho (route s) := by
    cases s <;> decide
  rw [eal,erl] at srcL
  rw [eau,eru] at srcU
  have rL' := WeightedCentreCanonicalPriceNow.literal_ratio _ _ _ _ _
    _ _ _ _ _ _ hp hp' ce srcL priceL
  have rU' := WeightedCentreCanonicalPriceNow.literal_ratio _ _ _ _ _
    _ _ _ _ _ _ hp hp' ce srcU priceU
  rw [dl,hs] at dmaxL
  rw [du,hs] at dmaxU
  rw [hms] at discL discU
  have eqDL : (WeightedCentreParetoPhysicalNow.lower s).debt=debtAt m.dst.lower := by rw [dl,hs]
  have eqDU : (WeightedCentreParetoPhysicalNow.upper s).debt=debtAt m.dst.upper := by rw [du,hs]
  have discL' := WeightedCentreCanonicalPriceNow.discount_fraction _ _ _ _ discL
  have discU' := WeightedCentreCanonicalPriceNow.discount_fraction _ _ _ _ discU
  rw [←eqDL] at discL'
  rw [←eqDU] at discU'
  obtain ⟨payL,payU,order⟩ := WeightedCentreCanonicalPriceNow.actual_debt_pair
    cL0 cU0 cL' cU' (debtAt src.lower) (debtAt src.upper)
      (WeightedCentreParetoPhysicalNow.lower s).debt (WeightedCentreParetoPhysicalNow.upper s).debt
    _ _ bigL bigU debtL debtU (by rw [eqDL]; exact dmaxL) latL latU latticeL latticeU
    ne ord (by positivity) (WeightedCentreCanonicalPriceNow.ratio_order _ _ _ _ facU)
    rL' rU' discL' discU'
  have sl := (Nat.mul_le_mul_left (2^dL) payL).trans_lt cashL
  have su := (Nat.mul_le_mul_left (2^dU) payU).trans_lt cashU
  refine ⟨s,n',u',by omega,by omega,by omega,by omega,?_,?_⟩
  · intro row303
    rw [hms] at saves
    obtain ⟨_,h1,h2,h3,h4⟩ := saves row303
    exact ⟨by omega,by omega,by omega,by omega⟩
  · refine ⟨⟨zL,zU,J+aL s n',J+aU s u',le_rfl,le_rfl,
      ⟨lp,lr,lu,lf⟩,⟨up,ur,uu',uf⟩,order,sl,su,lt,ut⟩,?_⟩
    exact ⟨by omega,by omega,cL',cU',lp,up,lr,ur,lu,uu',lf,uf,
      priceL,priceU,order,sl,su,lt,ut⟩

/-- A parent-to-seed counted contact with bounded carry implies the
only parent-size estimate used in direct actual transport. -/
theorem parent_headroom (rho C x B P J S : ℕ)
    (hp : 0<rho) (hx : 2^(J+1) ≤ x)
    (carry : S ≤ 2^J*3^P)
    (contact : 2^J*B=3^P*x+S) :
    (B:ℚ) ≤ (3/2)*((3:ℚ)^P/2^J)*(((rho*x+C : ℕ):ℚ)/rho) := by
  have he : (2:ℚ)^J*B=3^P*x+S := by exact_mod_cast contact
  have hs : (S:ℚ) ≤ 2^J*3^P := by exact_mod_cast carry
  have hx' : (2:ℚ)^(J+1) ≤ x := by exact_mod_cast hx
  rw [pow_succ] at hx'
  have hb : (B:ℚ) ≤ ((3:ℚ)^P/2^J)*((x:ℚ)+2^J) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [he,hs]
  have hX : (x:ℚ) ≤ ((rho*x+C : ℕ):ℚ)/rho := by
    apply (le_div_iff₀ (by positivity)).2
    push_cast
    nlinarith only [show (0:ℚ) ≤ C by positivity]
  have hbb : (x:ℚ)+2^J ≤ (3/2)*(((rho*x+C : ℕ):ℚ)/rho) := by
    linarith
  refine hb.trans ((mul_le_mul_of_nonneg_left hbb (by positivity : 0 ≤ (3:ℚ)^P/2^J)).trans_eq ?_)
  ring

theorem weak_power_cash (rho C x B P J a r d c D : ℕ)
    (hp : 0<rho) (hx : 0<x)
    (hb : (B:ℚ) ≤ (3/2)*((3:ℚ)^P/2^J)*(((rho*x+C : ℕ):ℚ)/rho))
    (hd : 48*D ≤ c+D)
    (price : rho*3^r*(c+D)=9*2^a*(rho*x+C))
    (cash : 2^d*c<B) :
    9*2^(d+J+a)<2*3^(P+r) := by
  let X : ℚ := ((rho*x+C : ℕ):ℚ)/rho
  let beta : ℚ := (3:ℚ)^P/2^J
  let lam : ℚ := 9*WeightedCentreCanonicalPriceNow.slope a r
  have hx' : 0<X := by dsimp [X]; positivity
  have hb' : 0<beta := by dsimp [beta]; positivity
  have ht := WeightedCentreCanonicalPriceNow.weak_cash c D B d X beta lam
    hx' hb' hd (WeightedCentreCanonicalPriceNow.normalized_price _ _ _ _ _ hp price) hb cash
  have e : (9:ℚ)*2^(d+a)/3^r<((2:ℚ)*3^P)/2^J := by
    dsimp [lam,beta,WeightedCentreCanonicalPriceNow.slope] at ht
    calc
      _ = (2:ℚ)^d*(9*(2^a/3^r)) := by rw [pow_add];ring
      _ < 2*(3^P/2^J) := ht
      _ = _ := by ring
  have h := (div_lt_div_iff₀ (by positivity : 0<(3:ℚ)^r)
    (by positivity : 0<(2:ℚ)^J)).mp e
  have ex : (9:ℚ)*2^(d+J+a)<2*3^(P+r) := by
    simp only [pow_add] at h ⊢
    nlinarith only [h]
  exact_mod_cast ex

/-- Source augmented prices cannot tie once both source valuation
coordinates lie above the finite intersection window. -/
theorem source_price_ne (src : Choice) (hsrc : src∈allChoices)
    (rho X cL cU aL0 aU0 rL0 rU0 n u : ℕ)
    (hX : 0<X) (hp : 0<rho) (hr : 161 ≤ rL0)
    (al : (aL0:ℤ)=offset (routeAt src) (lowerAt src) false+H (lowerAt src).b*n)
    (au : (aU0:ℤ)=offset (routeAt src) (upperAt src) true+H (upperAt src).b*u)
    (rl : (rL0:ℤ)=trits (routeAt src) (lowerAt src) false+K (lowerAt src).b*n)
    (ru : (rU0:ℤ)=trits (routeAt src) (upperAt src) true+K (upperAt src).b*u)
    (srcL : rho*3^rL0*(cL+debtAt src.lower)=9*2^aL0*X)
    (srcU : rho*3^rU0*(cU+debtAt src.upper)=9*2^aU0*X) :
    cL+debtAt src.lower≠cU+debtAt src.upper := by
  intro eq
  have l := WeightedCentreCanonicalPriceNow.order_iff rho X 0
    rL0 rU0 aL0 aU0 (cL+debtAt src.lower) (cU+debtAt src.upper) hp hX
    (by simpa using srcL) (by simpa using srcU)
  have u' := WeightedCentreCanonicalPriceNow.order_iff rho X 0
    rU0 rL0 aU0 aL0 (cU+debtAt src.upper) (cL+debtAt src.lower) hp hX
    (by simpa using srcU) (by simpa using srcL)
  have l' : ¬ (2:ℕ)^aU0*3^rL0<2^aL0*3^rU0 := by
    intro e
    have bad := l.mpr e
    omega
  have u'' : ¬ (2:ℕ)^aL0*3^rU0<2^aU0*3^rL0 := by
    intro e
    have bad := u'.mpr e
    omega
  have powers : (2:ℕ)^aL0*3^rU0=2^aU0*3^rL0 := by omega
  obtain ⟨ea,er⟩ := WeightedCentreCanonicalPriceNow.power_pair_injective _ _ _ _ powers
  subst aU0
  subst rU0
  exact no_tie_coordinates src hsrc n u aL0 rL0 (by omega) al au rl ru

/-- All exact-price source hypotheses required by actual_move_at_index
are forced by actual cash, positive literal donor values, per-arm debt
bounds and the dyadic lattice from the literal word. -/
theorem source_arm_ready (src : Choice) (hsrc : src∈allChoices)
    (upper : Bool) (a r n d P J rho C x B c : ℕ)
    (hJ : 20 ≤ J) (hP : P ≤ 12) (hd : 101 ≤ d)
    (hp : 0<rho) (hx : 0<x) (hc : 0<c)
    (parent : (B:ℚ) ≤ (3/2)*((3:ℚ)^P/2^J)*(((rho*x+C : ℕ):ℚ)/rho))
    (coordA : (a:ℤ)=offset (routeAt src) (if upper then upperAt src else lowerAt src) upper+
      H (if upper then upperAt src else lowerAt src).b*n)
    (coordR : (r:ℤ)=trits (routeAt src) (if upper then upperAt src else lowerAt src) upper+
      K (if upper then upperAt src else lowerAt src).b*n)
    (debt : 48*debtAt (if upper then src.upper else src.lower) ≤ c+debtAt (if upper then src.upper else src.lower))
    (lit : (2:ℕ)^n∣c+debtAt (if upper then src.upper else src.lower))
    (bal : rho*3^r*(c+debtAt (if upper then src.upper else src.lower))=
      9*2^a*(rho*x+C))
    (cash : 2^d*c<B) :
    let b := (if upper then upperAt src else lowerAt src).b
    (if b=1 then 162 else 555) ≤ n ∧ 161 ≤ r ∧
       64*2^37 ≤ c+debtAt (if upper then src.upper else src.lower) ∧
       (2:ℕ)^162∣c+debtAt (if upper then src.upper else src.lower) := by
  dsimp only
  have w := weak_power_cash _ _ _ _ _ _ _ _ _ _ _ hp hx parent debt bal cash
  obtain ⟨aminL,aminU,rmaxL,rmaxU⟩ := source_bounds src hsrc
  have hmin : allChoices.all (fun t=>decide
      ((-1:ℤ) ≤ trits (routeAt t) (lowerAt t) false ∧
       (-1:ℤ) ≤ trits (routeAt t) (upperAt t) true))=true := by decide +kernel
  obtain ⟨rminL,rminU⟩ := of_decide_eq_true ((List.all_eq_true.mp hmin) src hsrc)
  have amin : (6:ℤ) ≤ offset (routeAt src) (if upper then upperAt src else lowerAt src) upper := by
    cases upper <;> simp_all
  have rmax : trits (routeAt src) (if upper then upperAt src else lowerAt src) upper ≤ 8 := by
    cases upper <;> simp_all
  have rmin : (-1:ℤ) ≤ trits (routeAt src) (if upper then upperAt src else lowerAt src) upper := by
    cases upper <;> simp_all
  have floor := actual_cash_repeats _ n a r P J d _ _ amin rmax hP hJ hd coordA coordR w
  have hn : 162 ≤ n := by
    by_cases h : (if upper then upperAt src else lowerAt src).b=1 <;> simp [h] at floor <;> omega
  have hr : 161 ≤ r := by
    by_cases h : (if upper then upperAt src else lowerAt src).b=1 <;>
      simp [K,h] at coordR <;> omega
  have dv : (2:ℕ)^162∣c+debtAt (if upper then src.upper else src.lower) := by
    have a : (2:ℕ)^162∣2^n := by
      refine ⟨2^(n-162),?_⟩
      rw [←pow_add,show 162+(n-162)=n by omega]
    exact a.trans lit
  have big := Nat.le_of_dvd (show 0<c+debtAt (if upper then src.upper else src.lower) by omega) dv
  exact ⟨floor,hr,by omega,dv⟩

/-- Full reduced actual-price bridge, with the seed headroom and source
literal lattice/debt estimates supplied by their physical word data.
No late-grade hypothesis occurs. -/
theorem replace_actual_paid {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hmod : ∀ i, P.x i%1024=120)
    (hg : ∀ i, g i=9*f i-1) (src : Choice) (hsrc : src∈allChoices)
    (n u aL0 aU0 rL0 rU0 R dL dU capL capU idx cL0 cU0 : ℕ)
    (hJ : 20 ≤ J) (hq : q+2 ≤ 12) (hdL : 101 ≤ dL) (hdU : 101 ≤ dU)
    (hx : 0<P.x idx) (lp : 0<cL0) (up : 0<cU0)
    (parent : (f idx:ℚ) ≤ (3/2)*((3:ℚ)^(q+2)/2^J)*
      ((((routeAt src).rho*P.x idx+(routeAt src).C : ℕ):ℚ)/(routeAt src).rho))
    (al : (aL0:ℤ)=offset (routeAt src) (lowerAt src) false+H (lowerAt src).b*n)
    (au : (aU0:ℤ)=offset (routeAt src) (upperAt src) true+H (upperAt src).b*u)
    (rl : (rL0:ℤ)=trits (routeAt src) (lowerAt src) false+K (lowerAt src).b*n)
    (ru : (rU0:ℤ)=trits (routeAt src) (upperAt src) true+K (upperAt src).b*u)
    (vL : rL0 ≤ R) (vU : rU0 ≤ R) (cL : J+aL0 ≤ capL) (cU : J+aU0 ≤ capU)
    (raw : 3^R∣(routeAt src).rho*P.x idx+(routeAt src).C)
    (srcL : (routeAt src).rho*3^rL0*(cL0+debtAt src.lower)=
      9*2^aL0*((routeAt src).rho*P.x idx+(routeAt src).C))
    (srcU : (routeAt src).rho*3^rU0*(cU0+debtAt src.upper)=
      9*2^aU0*((routeAt src).rho*P.x idx+(routeAt src).C))
    (debtL : debtAt src.lower<2^37) (debtU : debtAt src.upper<2^37)
    (relL : 48*debtAt src.lower ≤ cL0+debtAt src.lower)
    (relU : 48*debtAt src.upper ≤ cU0+debtAt src.upper)
    (litL : (2:ℕ)^n∣cL0+debtAt src.lower)
    (litU : (2:ℕ)^u∣cU0+debtAt src.upper)
    (ord : cU0<cL0) (cashL : 2^dL*cL0<f idx) (cashU : 2^dU*cU0<f idx) :
    ∃ s : Pair, ∃ n' u' : ℕ,
      rL s n' ≤ rL0 ∧ rU s u' ≤ rU0 ∧
      J+aL s n' ≤ capL ∧ J+aU s u' ≤ capU ∧
      ((lowerAt src).row=303 →
        rL s n'+17 ≤ rL0 ∧ rU s u'+17 ≤ rU0 ∧
        aL s n'+27 ≤ aL0 ∧ aU s u'+27 ≤ aU0) ∧
      Receipt true (f idx) (J+aL s n') (J+aU s u') dL dU ∧
      LiteralTarget s (P.x idx) (f idx) J n' u' dL dU := by
  have hp : 0<(routeAt src).rho := by
    have h := source_unit src hsrc
    by_contra! e
    rw [show (routeAt src).rho=0 by omega] at h
    exact (by decide : ¬ Nat.Coprime 3 0) h
  obtain ⟨hn,hr,bigL,latL⟩ := source_arm_ready src hsrc false aL0 rL0 n dL (q+2) J
    (routeAt src).rho (routeAt src).C (P.x idx) (f idx) cL0 hJ hq hdL hp hx lp parent
    al rl relL litL srcL cashL
  obtain ⟨hu,_,bigU,latU⟩ := source_arm_ready src hsrc true aU0 rU0 u dU (q+2) J
    (routeAt src).rho (routeAt src).C (P.x idx) (f idx) cU0 hJ hq hdU hp hx up parent
    au ru relU litU srcU cashU
  have hX : 0<(routeAt src).rho*P.x idx+(routeAt src).C := by positivity
  have ne := source_price_ne src hsrc _ _ cL0 cU0 aL0 aU0 rL0 rU0 n u
    hX hp hr al au rl ru srcL srcU
  exact actual_move_at_index P hDiff hmod hg src hsrc n u aL0 aU0 rL0 rU0 R
    dL dU capL capU idx cL0 cU0 hJ hn hu al au rl ru vL vU cL cU raw srcL srcU
    debtL debtU bigL bigU latL latU ne ord cashL cashU

#print axioms source_arm_ready
#print axioms replace_actual_paid
#print axioms parent_headroom
#print axioms weak_power_cash
#print axioms source_price_ne
#print axioms actual_cash_repeats
#print axioms actual_move_at_index

#print axioms strong_shift
#print axioms source_unit
#print axioms source_bounds
#print axioms cash_repeats
#print axioms move_data
#print axioms cash_reduce
#print axioms order_reduce
#print axioms transport_raw
#print axioms replace_paid
end CollatzConjecture.WeightedCentreParetoTransportNow
