import Mathlib

namespace CollatzConjecture.WeightedCentreCanonicalPriceNow

/-- The actual raw price multiplier with its row-independent cleared
normal form. Here d is the dyadic centre denominator exponent, not the
shrink request; a is the contact clock offset and r the valuation cost. -/
theorem cleared_multiplier (d h a r R u s : ℕ)
    (hclock : d+u=h+a) (hval : r+s=R) :
    2^d*3^r*(2^u*3^(s+2))=9*2^a*2^h*3^R := by
  have ht : (2:ℕ)^d*2^u=2^h*2^a := by rw [← pow_add,hclock,pow_add]
  have hc : (3:ℕ)^r*3^(s+2)=9*3^R := by
    calc
      _ = 3^(r+s+2) := by rw [← pow_add]; congr 1
      _ = _ := by rw [hval,pow_add]; norm_num; ring
  calc
    _ = ((2:ℕ)^d*2^u)*(3^r*3^(s+2)) := by ring
    _ = _ := by rw [ht,hc]; ring

/-- Specialization to the actual literal-terminal multiplier
576*mult*rawFactor under the pinned identity mult=2^(kT-1). -/
theorem literal_multiplier (d h a r R kT g s : ℕ)
    (hkT : 1≤kT) (hclock : d+kT+5+g=h+a) (hval : r+s=R) :
    2^d*3^r*(576*2^(kT-1)*(2^g*3^s))=9*2^a*2^h*3^R := by
  have hf : (576:ℕ)*2^(kT-1)*(2^g*3^s)=2^(kT+5+g)*3^(s+2) := calc
    _ = ((2:ℕ)^6*2^(kT-1)*2^g)*(3^s*3^2) := by norm_num; ring
    _ = _ := by
      rw [← pow_add (2:ℕ) 6 (kT-1), ← pow_add (2:ℕ) (6+(kT-1)) g,
          ← pow_add (3:ℕ) s 2]
      have he : 6+(kT-1)+g=kT+5+g := by omega
      rw [he]
  rw [hf]
  exact cleared_multiplier d h a r R (kT+5+g) s (by omega) hval

private theorem cancel_pos (x y k : ℕ) (hk : 0<k) :
    x*k < y*k ↔ x<y := by
  constructor
  · intro h
    by_contra! bad
    exact (not_lt_of_ge (Nat.mul_le_mul_right k bad)) h
  · intro h
    exact Nat.mul_lt_mul_of_pos_right h hk

/-- The terminal multiplier's whole-cylinder cash test reduces exactly
to a clock-offset and valuation comparison. No real log or rounding. -/
theorem cash_iff (rho ell R P J d r a M : ℕ)
    (hell : 0<ell)
    (bal : rho*3^r*M=9*2^a*ell*3^R) :
    rho*2^(d+J)*M < ell*3^R*3^P ↔
      9*2^(d+J+a) < 3^(P+r) := by
  have h1 : (rho*2^(d+J)*M)*3^r =
      (9*2^(d+J+a))*(ell*3^R) := calc
    _ = (rho*3^r*M)*2^(d+J) := by ring
    _ = _ := by rw [bal, pow_add 2 (d+J) a]; ring
  have h2 : (ell*3^R*3^P)*3^r = 3^(P+r)*(ell*3^R) := by
    rw [pow_add 3 P r]; ring
  calc
    _ ↔ (rho*2^(d+J)*M)*3^r < (ell*3^R*3^P)*3^r :=
      (cancel_pos _ _ _ (by positivity)).symm
    _ ↔ (9*2^(d+J+a))*(ell*3^R) < 3^(P+r)*(ell*3^R) := by rw [h1,h2]
    _ ↔ _ := cancel_pos _ _ _ (by positivity)

/-- Two independent terminal attachments have an exact strict slope
comparison on any shared raw quotient, without a debt-tie case. -/
theorem order_iff (rho ell R rL rU aL aU ML MU : ℕ)
    (hrho : 0<rho) (hell : 0<ell)
    (balL : rho*3^rL*ML=9*2^aL*ell*3^R)
    (balU : rho*3^rU*MU=9*2^aU*ell*3^R) :
    MU < ML ↔ 2^aU*3^rL < 2^aL*3^rU := by
  have hU : MU*(rho*3^rL*3^rU) =
      (2^aU*3^rL)*(9*ell*3^R) := calc
    _ = (rho*3^rU*MU)*3^rL := by ring
    _ = _ := by rw [balU]; ring
  have hL : ML*(rho*3^rL*3^rU) =
      (2^aL*3^rU)*(9*ell*3^R) := calc
    _ = (rho*3^rL*ML)*3^rU := by ring
    _ = _ := by rw [balL]; ring
  calc
    _ ↔ MU*(rho*3^rL*3^rU) < ML*(rho*3^rL*3^rU) :=
      (cancel_pos _ _ _ (by positivity)).symm
    _ ↔ (2^aU*3^rL)*(9*ell*3^R) < (2^aL*3^rU)*(9*ell*3^R) := by rw [hU,hL]
    _ ↔ _ := cancel_pos _ _ _ (by positivity)

/-- Exact reparametrization preserving both the clock and the valuation
when two pinned affine maps have the same ray. Signed shifts allow
translation in either direction, with actual positivity checked by the caller. -/
theorem translate (a0 a0' r0 r0' H K n s : ℤ)
    (ha : a0=a0'+H*s) (hr : r0=r0'+K*s) :
    a0+H*n=a0'+H*(n+s) ∧ r0+K*n=r0'+K*(n+s) := by
  constructor
  · rw [ha]; ring
  · rw [hr]; ring

/-- Fixed and short types have one possible intersection. This algebraic
core allows the finite metadata certificate to rule out paid ties. -/
theorem crossing (a r LF LS : ℤ)
    (hf : a-r=LF) (hs : 2*a-3*r=LS) :
    r=2*LF-LS ∧ a=3*LF-LS := by
  omega

/-- Normalized leading price, with row-independent clock/valuation
coordinates. The common positive factor 9*X is irrelevant. -/
def slope (a r : ℕ) : ℚ := (2:ℚ)^a / 3^r

/-- Exact effect of reducing both the clock offset and valuation. -/
theorem slope_reduce (a r i j : ℕ) :
    slope a r = ((3:ℚ)^j / 2^i) * slope (a+i) (r+j) := by
  unfold slope
  rw [pow_add, pow_add]
  have h2 : (2:ℚ)^i ≠ 0 := by positivity
  have h3 : (3:ℚ)^r ≠ 0 := by positivity
  have h4 : (3:ℚ)^j ≠ 0 := by positivity
  field_simp

/-- Universal simultaneous replacement: both actual leading wallets
and strict ordering survive when the upper price factor is no larger
than the lower factor, and both factors lie in (0,1]. This is the
arithmetic core of the frozen-ray Pareto certificate. -/
theorem pareto_replace (L U betaL betaU fL fU : ℚ)
    (hpL : 0<L) (hpU : 0<U)
    (hfL : fL≤1) (hfU : fU≤fL) (hfUpos : 0<fU)
    (cashL : L<betaL) (cashU : U<betaU) (ord : U<L) :
    fL*L<betaL ∧ fU*U<betaU ∧ fU*U<fL*L := by
  have hl : fL*L≤L := by
    simpa using mul_le_mul_of_nonneg_right hfL hpL.le
  have hu : fU*U≤U := by
    simpa using mul_le_mul_of_nonneg_right (hfU.trans hfL) hpU.le
  have hLpos : 0<fL := hfUpos.trans_le hfU
  exact ⟨hl.trans_lt cashL, hu.trans_lt cashU,
    (mul_le_mul_of_nonneg_right hfU hpU.le).trans_lt
      (mul_lt_mul_of_pos_left ord hLpos)⟩

/-- The two wallet bounds, strict order and independent valuation/clock
caps are preserved by the same literal power reductions. -/
theorem pareto_coordinates (aL aU rL rU iL iU jL jU V capL capU J : ℕ)
    (betaL betaU : ℚ)
    (hL : (3:ℚ)^jL / 2^iL≤1)
    (hU : (3:ℚ)^jU / 2^iU≤(3:ℚ)^jL / 2^iL)
    (caL : slope (aL+iL) (rL+jL)<betaL)
    (caU : slope (aU+iU) (rU+jU)<betaU)
    (ord : slope (aU+iU) (rU+jU)<slope (aL+iL) (rL+jL))
    (vL : rL+jL≤V) (vU : rU+jU≤V)
    (cL : J+aL+iL≤capL) (cU : J+aU+iU≤capU) :
    slope aL rL<betaL ∧ slope aU rU<betaU ∧
    slope aU rU<slope aL rL ∧ rL≤V ∧ rU≤V ∧
    J+aL≤capL ∧ J+aU≤capU := by
  have pL : 0<slope (aL+iL) (rL+jL) := by unfold slope; positivity
  have pU : 0<slope (aU+iU) (rU+jU) := by unfold slope; positivity
  obtain ⟨l,u,o⟩ := pareto_replace _ _ betaL betaU _ _ pL pU hL hU
    (by positivity) caL caU ord
  rw [slope_reduce aL rL iL jL, slope_reduce aU rU iU jU]
  exact ⟨l,u,o,by omega,by omega,by omega,by omega⟩

#print axioms cleared_multiplier
#print axioms literal_multiplier
#print axioms cash_iff
#print axioms order_iff
#print axioms translate
#print axioms crossing
#print axioms slope_reduce
#print axioms pareto_replace
#print axioms pareto_coordinates

/-- The physical debt is small compared with a positive literal raw
price. This proves the actual-to-weak-leading cash bound before a
large-repeat floor has been established. -/
theorem weak_cash (c D B d : ℕ) (X beta lam : ℚ)
    (hX : 0<X) (hb : 0<beta)
    (debt : 48*D≤c+D)
    (price : ((c+D : ℕ) : ℚ)=lam*X)
    (parent : (B:ℚ)≤(3/2)*beta*X)
    (cash : 2^d*c<B) :
    (2:ℚ)^d*lam<2*beta := by
  have hd : (48:ℚ)*D≤(c:ℚ)+D := by exact_mod_cast debt
  have hc : (2:ℚ)^d*c<B := by exact_mod_cast cash
  have hA : 47*((c:ℚ)+D)≤48*c := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hA (by positivity : 0≤(2:ℚ)^d)
  have hcash := mul_lt_mul_of_pos_left hc (by norm_num : (0:ℚ)<48)
  have hpar := mul_le_mul_of_nonneg_left parent (by norm_num : (0:ℚ)≤48)
  have hp : (c:ℚ)+D=lam*X := by simpa only [Nat.cast_add] using price
  have ht : 47*((2:ℚ)^d*lam)*X < 72*beta*X := by
    rw [hp] at hscaled
    nlinarith only [hscaled,hcash,hpar]
  have hbX : 0<beta*X := mul_pos hb hX
  have h1 : ((2:ℚ)^d*lam)*X < (2*beta)*X := by
    nlinarith only [ht,hbX]
  by_contra! hn
  exact (not_le_of_gt h1) (mul_le_mul_of_nonneg_right hn hX.le)

/-- Exact actual price reduction with literal debts: no late bound.
A strict factor has at least 1/64 slack, or equality preserves debt. -/
theorem debt_price_reduce (c c' D D' : ℕ) (f : ℚ)
    (large : 64*2^37≤c+D) (hd : D<2^37)
    (ratio : ((c'+D' : ℕ):ℚ)=f*((c+D : ℕ):ℚ))
    (price : (f=1 ∧ D≤D') ∨ f≤63/64) : c'≤c := by
  have hp : (c':ℚ)+D'=f*((c:ℚ)+D) := by
    simpa only [Nat.cast_add] using ratio
  have hl : (64:ℚ)*2^37≤(c:ℚ)+D := by exact_mod_cast large
  have hD : (D:ℚ)<2^37 := by exact_mod_cast hd
  suffices (c':ℚ)≤c by exact_mod_cast this
  rcases price with ⟨rfl,hD'⟩|hf
  · have hh : (D:ℚ)≤D' := by exact_mod_cast hD'
    rw [one_mul] at hp
    linarith
  · have kv := mul_le_mul_of_nonneg_right hf (by positivity : (0:ℚ)≤(c:ℚ)+D)
    rw [←hp] at kv
    linarith

/-- Positive lattice gaps dominate bounded literal debts exactly. -/
theorem lattice_gap (M L U : ℕ) (_hM : 0<M) (hL : M∣L) (hU : M∣U)
    (h : U<L) : U+M≤L := by
  obtain ⟨x,rfl⟩ := hL
  obtain ⟨y,rfl⟩ := hU
  have hxy : y<x := by
    by_contra! e
    exact (not_lt_of_ge (Nat.mul_le_mul_left M e)) h
  have gap := Nat.mul_le_mul_left M (show y+1≤x by omega)
  simpa only [Nat.mul_add,mul_one] using gap

theorem augmented_order (M cL cU DL DU : ℕ)
    (hM : 0<M) (hL : M∣cL+DL) (hU : M∣cU+DU)
    (hd : DU<M) (ne : cL+DL≠cU+DU) (ord : cU<cL) :
    cU+DU<cL+DL := by
  by_contra! e
  have st : cL+DL<cU+DU := lt_of_le_of_ne e ne
  have gap := lattice_gap M _ _ hM hU hL st
  omega

theorem literal_order (M cL cU DL DU : ℕ)
    (hM : 0<M) (hL : M∣cL+DL) (hU : M∣cU+DU)
    (hd : DL<M) (ord : cU+DU<cL+DL) :
    cU<cL := by
  have gap := lattice_gap M _ _ hM hL hU ord
  omega

/-- All money inequalities transfer simultaneously, using actual
augmented prices on both arms, not leading cash tests. -/
theorem actual_debt_pair (cL cU cL' cU' DL DU DL' DU' : ℕ)
    (fL fU : ℚ)
    (bigL : 64*2^37≤cL+DL) (bigU : 64*2^37≤cU+DU)
    (dL : DL<2^37) (dU : DU<2^37)
    (dL' : DL'<2^37)
    (latL : (2:ℕ)^162∣cL+DL) (latU : (2:ℕ)^162∣cU+DU)
    (latL' : (2:ℕ)^133∣cL'+DL') (latU' : (2:ℕ)^133∣cU'+DU')
    (hne : cL+DL≠cU+DU) (order : cU<cL)
    (fpos : 0<fU) (fcomp : fU≤fL)
    (ratioL : ((cL'+DL' : ℕ):ℚ)=fL*((cL+DL : ℕ):ℚ))
    (ratioU : ((cU'+DU' : ℕ):ℚ)=fU*((cU+DU : ℕ):ℚ))
    (discL : (fL=1 ∧ DL≤DL') ∨ fL≤63/64)
    (discU : (fU=1 ∧ DU≤DU') ∨ fU≤63/64) :
    cL'≤cL ∧ cU'≤cU ∧ cU'<cL' := by
  have ord := augmented_order (2^162) cL cU DL DU
    (by positivity) latL latU (by omega) hne order
  have o : ((cU+DU : ℕ):ℚ)<((cL+DL : ℕ):ℚ) := by exact_mod_cast ord
  have hfL : 0<fL := fpos.trans_le fcomp
  have o' : ((cU'+DU' : ℕ):ℚ)<((cL'+DL' : ℕ):ℚ) := by
    rw [ratioL,ratioU]
    exact (mul_le_mul_of_nonneg_right fcomp (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left o hfL)
  have oN : cU'+DU'<cL'+DL' := by exact_mod_cast o'
  exact ⟨debt_price_reduce _ _ _ _ _ bigL dL ratioL discL,
    debt_price_reduce _ _ _ _ _ bigU dU ratioU discU,
    literal_order (2^133) _ _ _ _ (by positivity) latL' latU'
      (by omega) oN⟩

/-- The normalized physical augmented price, after clearing the
unit centre denominator and the valuation denominator. -/
theorem normalized_price (rho X a r N : ℕ) (hp : 0<rho)
    (bal : rho*3^r*N=9*2^a*X) :
    (N:ℚ)=9*slope a r*((X:ℚ)/rho) := by
  have b : (rho:ℚ)*3^r*N=9*2^a*X := by exact_mod_cast bal
  have hr : (rho:ℚ) ≠ 0 := by positivity
  have h3 : (3:ℚ)^r ≠ 0 := by positivity
  unfold slope
  field_simp
  nlinarith only [b]

theorem shared_centre (rho rho' C C' x : ℕ) (hp : 0<rho) (hp' : 0<rho')
    (eq : C*rho'=C'*rho) :
    ((rho*x+C : ℕ):ℚ)/rho=((rho'*x+C' : ℕ):ℚ)/rho' := by
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  push_cast
  have e : (C:ℚ)*rho'=(C':ℚ)*rho := by exact_mod_cast eq
  nlinarith only [e]

/-- Exact literal discount from a shifted canonical ray at the same
physical seed. No assumption of strict leading cash. -/
theorem literal_ratio (rho rho' C C' x a r i j N N' : ℕ)
    (hp : 0<rho) (hp' : 0<rho') (eq : C*rho'=C'*rho)
    (old : rho*3^(r+j)*N=9*2^(a+i)*(rho*x+C))
    (new : rho'*3^r*N'=9*2^a*(rho'*x+C')) :
    (N':ℚ)=((3:ℚ)^j/2^i)*(N:ℚ) := by
  rw [normalized_price _ _ _ _ _ hp old,
    normalized_price _ _ _ _ _ hp' new]
  rw [slope_reduce a r i j,shared_centre rho rho' C C' x hp hp' eq]
  ring

theorem discount_fraction (i j D D' : ℕ)
    (h : ((3:ℕ)^j=2^i ∧ D≤D') ∨ 64*3^j≤63*2^i) :
    (((3:ℚ)^j/2^i)=1 ∧ D≤D') ∨ (3:ℚ)^j/2^i≤63/64 := by
  rcases h with ⟨eq,hd⟩|lt
  · left
    have e : (3:ℚ)^j=2^i := by exact_mod_cast eq
    rw [e,div_self (by positivity : (2:ℚ)^i≠0)]
    exact ⟨rfl,hd⟩
  · right
    apply (div_le_iff₀ (by positivity : 0<(2:ℚ)^i)).2
    have e : 64*(3:ℚ)^j≤63*2^i := by exact_mod_cast lt
    linarith

theorem ratio_order (iL iU jL jU : ℕ)
    (h : (3:ℕ)^jU*2^iL≤3^jL*2^iU) :
    (3:ℚ)^jU/2^iU≤(3:ℚ)^jL/2^iL := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  exact_mod_cast h

private theorem power_two_coordinate_le (a a' r r' : ℕ)
    (eq : (2:ℕ)^a*3^r'=2^a'*3^r) : a'≤a := by
  have hd : (2:ℕ)^a'∣2^a*3^r' := by
    rw [eq]
    exact dvd_mul_right _ _
  have hc := ((by decide : Nat.Coprime 2 3).pow_left a').pow_right r'
  rw [mul_comm] at hd
  have dd : (2:ℕ)^a'∣2^a := hc.dvd_of_dvd_mul_left hd
  by_contra! h
  exact (not_lt_of_ge (Nat.le_of_dvd (by positivity) dd)) (Nat.pow_lt_pow_right (by decide) h)

/-- No two different natural clock/valuation coordinates have the
same power price. This does not use logarithms or rational approximation. -/
theorem power_pair_injective (a a' r r' : ℕ)
    (eq : (2:ℕ)^a*3^r'=2^a'*3^r) : a=a' ∧ r=r' := by
  have ea : a=a' := le_antisymm (power_two_coordinate_le _ _ _ _ eq.symm)
    (power_two_coordinate_le _ _ _ _ eq)
  subst a'
  have ee : (3:ℕ)^r'=(3:ℕ)^r := by
    rcases lt_trichotomy ((3:ℕ)^r') ((3:ℕ)^r) with h|h|h
    · exact False.elim ((ne_of_lt (Nat.mul_lt_mul_of_pos_left h (by positivity))) eq)
    · exact h
    · exact False.elim ((ne_of_gt (Nat.mul_lt_mul_of_pos_left h (by positivity))) eq)
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy r r' with h|h|h
  · exact False.elim ((ne_of_gt (Nat.pow_lt_pow_right (by decide : 1<(3:ℕ)) h)) ee)
  · exact h
  · exact False.elim ((ne_of_lt (Nat.pow_lt_pow_right (by decide : 1<(3:ℕ)) h)) ee)

/-- A positive literal coefficient gives both the needed relative debt
bound and a physical dyadic lattice before any large-repeat inference. -/
theorem source_literal_bounds (m D h n k w : ℕ) (hm : 0 < m)
    (hd : D ≤ 48*m) (hn : 2 ≤ n) (hw : 0 < w) :
    let N := 576*m*2^(h+n)*3^k*w
    48*D ≤ N ∧ 0 < N ∧ (2:ℕ)^n ∣ N := by
  dsimp only
  have eh : (2:ℕ)^n≤2^(h+n) := Nat.pow_le_pow_right (by decide) (by omega)
  have en : (4:ℕ)≤2^n := by
    simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
  have h3 : 1≤(3:ℕ)^k := Nat.succ_le_of_lt (by positivity)
  have hW : 1≤w := by omega
  have hpow : 4≤(2:ℕ)^(h+n)*3^k*w := calc
    _ ≤ (2:ℕ)^(h+n) := en.trans eh
    _ ≤ 2^(h+n)*3^k := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2^(h+n)) h3
    _ ≤ 2^(h+n)*3^k*w := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2^(h+n)*3^k) hW
  have a := Nat.mul_le_mul_left (576*m) hpow
  have b := Nat.mul_le_mul_left 48 hd
  have hdvd : (2:ℕ)^n∣2^(h+n) := by
    refine ⟨2^h,?_⟩
    rw [pow_add,mul_comm]
  exact ⟨by nlinarith only [a,b],by positivity,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _) _⟩

#print axioms power_pair_injective
#print axioms source_literal_bounds
#print axioms normalized_price
#print axioms shared_centre
#print axioms literal_ratio
#print axioms discount_fraction
#print axioms ratio_order
#print axioms weak_cash
#print axioms debt_price_reduce
#print axioms lattice_gap
#print axioms augmented_order
#print axioms literal_order
#print axioms actual_debt_pair

end CollatzConjecture.WeightedCentreCanonicalPriceNow
