import Collatz.Community.Ledger.WeightedCentreFiniteCashDecoderNow

namespace CollatzConjecture.WeightedCentreLiteralPriceNow
open WeightedCentreParetoMenuNow
open WeightedCentreParetoSourceNow
open WeightedCentreParetoTransportNow (source_arm_ready source_price_ne)
open WeightedCentreCanonicalPriceNow (normalized_price slope order_iff augmented_order literal_order)
open WeightedCentreFiniteCashDecoderNow (actual_next leading_actual)
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
open PreparedDebtConstructiveNow (S actualWord actualWord_identity)
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem two_dvd (s t : ℕ) (h : s≤t) : (2:ℕ)^s∣2^t := by
  refine ⟨2^(t-s),?_⟩
  rw [←pow_add,show s+(t-s)=t by omega]

/-- Converse to recover_raw: an eligible raw exponent gives a unique
positive integral row-unit literal price with its full balance. -/
theorem make_literal (s h a r Z D : ℕ)
    (hz : 0<Z) (h2 : (2:ℕ)^h∣Z) (h3 : (3:ℕ)^r∣Z)
    (hs : s≤a+h) (hD : D<9*2^(a+h-s)) (hd : D%9=8) :
    ∃ c : ℕ, 0<c ∧ c%9=1 ∧ 2^s*3^r*(c+D)=9*2^a*Z := by
  obtain ⟨z,hz2⟩ := h2
  have cop : Nat.Coprime ((3:ℕ)^r) ((2:ℕ)^h) :=
    ((by decide : Nat.Coprime 3 2).pow_left r).pow_right h
  rw [hz2] at h3
  obtain ⟨v,hv⟩ := cop.dvd_of_dvd_mul_left h3
  have hraw : Z=2^h*3^r*v := by rw [hz2,hv];ring
  have vp : 0<v := by
    by_contra! bad
    rw [show v=0 by omega,mul_zero] at hraw
    omega
  let N := 9*2^(a+h-s)*v
  have hN : 9*2^(a+h-s)≤N := by
    dsimp only [N]
    simpa only [mul_one] using Nat.mul_le_mul_left (9*2^(a+h-s)) (by omega : 1≤v)
  let c := N-D
  have hc : c+D=N := by dsimp only [c];omega
  have hp : 0<c := by dsimp only [c];omega
  have h9 : N%9=0 := Nat.mod_eq_zero_of_dvd ⟨2^(a+h-s)*v,by dsimp only [N];ring⟩
  have hm := congrArg (fun n : ℕ=>n%9) hc
  rw [Nat.add_mod,hd,h9] at hm
  have hu : c%9=1 := by
    have hh := Nat.mod_lt c (by decide : 0<9)
    omega
  have e : (2:ℕ)^(a+h)=2^s*2^(a+h-s) := by
    rw [←pow_add,show s+(a+h-s)=a+h by omega]
  refine ⟨c,hp,hu,?_⟩
  rw [hc,hraw]
  calc
    _ = 9*((2:ℕ)^s*2^(a+h-s))*3^r*v := by dsimp only [N];ring
    _ = _ := by rw [←e,pow_add];ring

/-- The raw divisibility condition for the frozen arm is both necessary
and sufficient for its literal integral price. This is the missing
converse used by the constant-width and clipped-cylinder decoders. -/
theorem source_literal_iff (src : Choice) (hsrc : src∈allChoices) (upper : Bool)
    (x n a r : ℕ) (hxpos : 0<x) (hx : x%1024=120) (hn : 2≤n)
    (coord : (a:ℤ)=offset (routeAt src) (arm src upper) upper+H (arm src upper).b*n) :
    (3^r∣(routeAt src).rho*x+(routeAt src).C) ↔
      ∃ c : ℕ, 0<c ∧ c%9=1 ∧
        (routeAt src).rho*3^r*(c+debtAt (terminalId src upper))=
          9*2^a*((routeAt src).rho*x+(routeAt src).C) := by
  constructor
  · intro h3
    let M := routeAt src
    let t := arm src upper
    let i := terminalId src upper
    let h := twos M
    let s := denExp M
    obtain ⟨hrho,hh,he,hconst,hK,hm,dp,dmod,dbig,dmax⟩ := static_of_member src hsrc upper
    change M.rho=2^s at hrho
    change h≤10 at hh
    change (if upper then M.f else M.e)+(s:ℤ)≤h at he
    change (2:ℕ)^h∣M.rho*120+M.C at hconst
    change 1≤t.K at hK
    change multAt i=2^(t.K-1) at hm
    change 0<debtAt i at dp
    change debtAt i%9=8 at dmod
    change debtAt i≤48*multAt i at dbig
    have h10 : (2:ℕ)^h∣1024 := by
      change (2:ℕ)^h∣(2:ℕ)^10
      exact two_dvd h 10 hh
    have hx' : x=120+1024*(x/1024) := by
      have e := Nat.mod_add_div x 1024
      rw [hx] at e
      exact e.symm
    have h2 : (2:ℕ)^h∣M.rho*x+M.C := by
      rw [hx']
      have e : M.rho*(120+1024*(x/1024))+M.C=
          (M.rho*120+M.C)+M.rho*(1024*(x/1024)) := by ring
      rw [e]
      exact dvd_add hconst (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h10 _) _)
    change (a:ℤ)=(t.K:ℤ)+5-(if upper then M.f else M.e)+H t.b*n at coord
    have eh : t.K+5+n+s≤a+h := by
      by_cases hb : t.b=1 <;> simp [H,hb] at coord <;> omega
    have power : (2:ℕ)^(t.K+7)≤2^(a+h-s) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have mult : (2:ℕ)^(t.K+7)=256*multAt i := by
      rw [hm,show t.K+7=(t.K-1)+8 by omega,pow_add]
      ring
    have mp : 0 < multAt i := by rw [hm];positivity
    rw [mult] at power
    have hD : debtAt i<9*2^(a+h-s) := by omega
    have hrp : 0<M.rho := by rw [hrho];positivity
    have hz : 0<M.rho*x+M.C := by positivity
    obtain ⟨c,hc,hu,bal⟩ := make_literal s h a r (M.rho*x+M.C) (debtAt i)
      hz h2 h3 (by omega) hD dmod
    refine ⟨c,hc,hu,?_⟩
    change M.rho*3^r*(c+debtAt i)=9*2^a*(M.rho*x+M.C)
    rw [hrho]
    simpa only [hrho] using bal
  · rintro ⟨c,hc,hu,bal⟩
    exact (source_literal src hsrc upper x n a r c hx hn hc hu coord bal).1

/-- The exact parent headroom needed for the one-predecessor decoder,
from the physical counted contact; no late grade or regular word
hypothesis. Use the same centre normalization as normalized_price. -/
theorem seed_cash_headroom {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (i rho C : ℕ) (hrho : 0<rho) (hpow : 3^(q+2)≤2^J)
    (hB : 2^(J+5)≤f i) :
    let X := ((rho*P.x i+C : ℕ):ℚ)/rho
    let beta := (3:ℚ)^(q+2)/2^J
    0<X ∧ (f i:ℚ)≤(17/16)*beta*X ∧ beta*X-beta*(C:ℚ)/rho≤f i := by
  dsimp only
  obtain ⟨xp,hx,_⟩ := seed_headroom P i rho C hrho hpow hB
  obtain ⟨len,cnt,contact⟩ := actualWord_identity J (P.x i)
  have cc := word_carry (actualWord J (P.x i))
  rw [len,cnt,P.countX i] at cc
  rw [cnt,P.countX i,P.contactX i] at contact
  let S0 := S (actualWord J (P.x i))
  have hS : S0≤2^J*3^(q+2) := calc
    _ ≤ S0+2^J := Nat.le_add_right _ _
    _ ≤ _ := cc
  have eq : 2^J*f i=3^(q+2)*P.x i+S0 := contact.symm
  have er : (2:ℚ)^J*(f i:ℚ)=3^(q+2)*(P.x i:ℚ)+(S0:ℚ) := by exact_mod_cast eq
  have sr : (S0:ℚ)≤(2:ℚ)^J*3^(q+2) := by exact_mod_cast hS
  have sp : 0≤(S0:ℚ) := by positivity
  let beta := (3:ℚ)^(q+2)/2^J
  let X := ((rho*P.x i+C : ℕ):ℚ)/rho
  have br : beta*(2:ℚ)^J=3^(q+2) := by
    dsimp only [beta]
    exact div_mul_cancel₀ _ (by positivity)
  have bp : 0<beta := by dsimp only [beta];positivity
  have Xeq : X=(P.x i:ℚ)+(C:ℚ)/rho := by
    dsimp only [X]
    push_cast
    have hr : (rho:ℚ)≠0 := by positivity
    field_simp [hr]
  have xpr : 0<(P.x i:ℚ) := by exact_mod_cast xp
  have xr : (P.x i:ℚ)≤X := by
    rw [Xeq]
    have hh : 0≤(C:ℚ)/rho := by positivity
    linarith only [hh]
  have Xp : 0<X := xpr.trans_le xr
  have hx0 : (16:ℕ)*2^J≤P.x i := by
    rw [pow_add] at hx
    norm_num at hx
    simpa only [mul_comm] using hx
  have hx1 : 16*(2:ℚ)^J≤(P.x i:ℚ) := by exact_mod_cast hx0
  have top : (f i:ℚ)≤beta*((P.x i:ℚ)+2^J) := by
    have h : (2:ℚ)^J*(f i:ℚ)≤2^J*(beta*((P.x i:ℚ)+2^J)) := by
      calc
        _ = 3^(q+2)*(P.x i:ℚ)+(S0:ℚ) := er
        _ ≤ _ := by
          rw [show (2:ℚ)^J*(beta*((P.x i:ℚ)+2^J))=
            (beta*2^J)*((P.x i:ℚ)+2^J) by ring,br]
          nlinarith only [sr]
    by_contra! bad
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left bad (by positivity))
  have bot : beta*(P.x i:ℚ)≤(f i:ℚ) := by
    have h : (2:ℚ)^J*(beta*(P.x i:ℚ))≤2^J*(f i:ℚ) := by
      rw [show (2:ℚ)^J*(beta*(P.x i:ℚ))=(beta*2^J)*(P.x i:ℚ) by ring,br,er]
      linarith only [sp]
    by_contra! bad
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left bad (by positivity))
  have hsum : (P.x i:ℚ)+2^J≤(17/16)*X := by linarith only [hx1,xr]
  have hm := mul_le_mul_of_nonneg_left hsum bp.le
  change 0<X ∧ (f i:ℚ)≤(17/16)*beta*X ∧ beta*X-beta*(C:ℚ)/rho≤f i
  refine ⟨Xp,top.trans (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hm),?_⟩
  rw [Xeq]
  calc
    _ = beta*(P.x i:ℚ) := by ring
    _ ≤ _ := bot

/-- The actual paid literal arms order exactly by their leading slopes;
there is no equality case at the paid repeat floor. This connects the
four-schedule logic to the physical same-grade Pareto bridge. -/
theorem paid_order_iff (src : Choice) (hsrc : src∈allChoices)
    (x B P J dL dU n u a b r s cL cU : ℕ)
    (hx : 0<x) (hm : x%1024=120) (hJ : 20≤J) (hP : P≤12)
    (hdL : 101≤dL) (hdU : 101≤dU) (hn : 2≤n) (hu : 2≤u)
    (lp : 0<cL) (up : 0<cU) (lu : cL%9=1) (uu : cU%9=1)
    (al : (a:ℤ)=offset (routeAt src) (lowerAt src) false+H (lowerAt src).b*n)
    (au : (b:ℤ)=offset (routeAt src) (upperAt src) true+H (upperAt src).b*u)
    (rl : (r:ℤ)=trits (routeAt src) (lowerAt src) false+K (lowerAt src).b*n)
    (ru : (s:ℤ)=trits (routeAt src) (upperAt src) true+K (upperAt src).b*u)
    (head : (B:ℚ)≤(3/2)*((3:ℚ)^P/2^J)*
      ((((routeAt src).rho*x+(routeAt src).C : ℕ):ℚ)/(routeAt src).rho))
    (balL : (routeAt src).rho*3^r*(cL+debtAt src.lower)=9*2^a*((routeAt src).rho*x+(routeAt src).C))
    (balU : (routeAt src).rho*3^s*(cU+debtAt src.upper)=9*2^b*((routeAt src).rho*x+(routeAt src).C))
    (cashL : 2^dL*cL<B) (cashU : 2^dU*cU<B) :
    cU<cL ↔ 2^b*3^r<2^a*3^s := by
  have hp : 0<(routeAt src).rho := by
    rw [(static_of_member src hsrc false).1]
    positivity
  have hZ : 0<(routeAt src).rho*x+(routeAt src).C := by positivity
  obtain ⟨_,Lrel,Llat,Lmax⟩ := source_literal src hsrc false x n a r cL hm hn lp lu al balL
  obtain ⟨_,Urel,Ulat,Umax⟩ := source_literal src hsrc true x u b s cU hm hu up uu au balU
  obtain ⟨_,hr,_,latticeL⟩ := source_arm_ready src hsrc false a r n dL P J
    (routeAt src).rho (routeAt src).C x B cL hJ hP hdL hp hx lp head al rl Lrel Llat balL cashL
  obtain ⟨_,_,_,latticeU⟩ := source_arm_ready src hsrc true b s u dU P J
    (routeAt src).rho (routeAt src).C x B cU hJ hP hdU hp hx up head au ru Urel Ulat balU cashU
  have hne := source_price_ne src hsrc (routeAt src).rho ((routeAt src).rho*x+(routeAt src).C)
    cL cU a b r s n u hZ hp hr al au rl ru balL balU
  have order := order_iff (routeAt src).rho ((routeAt src).rho*x+(routeAt src).C) 0
    r s a b (cL+debtAt src.lower) (cU+debtAt src.upper)
    hp hZ (by simpa using balL) (by simpa using balU)
  change debtAt src.lower<2^37 at Lmax
  change debtAt src.upper<2^37 at Umax
  constructor
  · intro h
    exact order.1 (augmented_order (2^162) cL cU _ _ (by positivity)
      latticeL latticeU (Umax.trans_le (Nat.pow_le_pow_right (by decide) (by decide))) hne h)
  · intro h
    exact literal_order (2^162) cL cU _ _ (by positivity) latticeL latticeU (Lmax.trans_le (Nat.pow_le_pow_right (by decide) (by decide))) (order.2 h)


/-- The supplied row-unit literal price is exactly its rational affine
price: actual cash is the same strict inequality after clearing
denominators. This uses the canonical balance, not a slope proxy. -/
theorem literal_cash_iff (rho Z a r D c B d : ℕ) (hp : 0<rho)
    (bal : rho*3^r*(c+D)=9*2^a*Z) :
    2^d*c<B ↔ (2:ℚ)^d*(9*slope a r*((Z:ℚ)/rho)-(D:ℚ))<B := by
  have e := normalized_price rho Z a r (c+D) hp bal
  push_cast at e
  have price : (c:ℚ)=9*slope a r*((Z:ℚ)/rho)-(D:ℚ) := by linarith only [e]
  rw [←price]
  constructor <;> intro h <;> exact_mod_cast h

/-- A physical seed and a prescribed source index are paid literally
iff the actual raw integer is divisible and its exact rational price
pays cash. The existential positive integer donor has been eliminated,
not approximated. -/
theorem paid_raw_iff (src : Choice) (hsrc : src∈allChoices) (upper : Bool)
    (x B d n a r : ℕ) (hx : 0<x) (hm : x%1024=120) (hn : 2≤n)
    (coord : (a:ℤ)=offset (routeAt src) (arm src upper) upper+H (arm src upper).b*n) :
    (∃ c : ℕ, 0<c ∧ c%9=1 ∧
      (routeAt src).rho*3^r*(c+debtAt (terminalId src upper))=
        9*2^a*((routeAt src).rho*x+(routeAt src).C) ∧ 2^d*c<B) ↔
    (3^r∣(routeAt src).rho*x+(routeAt src).C) ∧
      (2:ℚ)^d*(9*slope a r*(((((routeAt src).rho*x+(routeAt src).C : ℕ):ℚ))/(routeAt src).rho)
        -(debtAt (terminalId src upper):ℚ))<B := by
  have hp : 0<(routeAt src).rho := by
    rw [(static_of_member src hsrc upper).1]
    positivity
  constructor
  · rintro ⟨c,hc,hu,bal,cash⟩
    exact ⟨(source_literal_iff src hsrc upper x n a r hx hm hn coord).2 ⟨c,hc,hu,bal⟩,
      (literal_cash_iff _ _ _ _ _ c B d hp bal).1 cash⟩
  · rintro ⟨raw,cash⟩
    obtain ⟨c,hc,hu,bal⟩ := (source_literal_iff src hsrc upper x n a r hx hm hn coord).1 raw
    exact ⟨c,hc,hu,bal,(literal_cash_iff _ _ _ _ _ c B d hp bal).2 cash⟩

/-- Exact prescribed-pair equivalence, with the actual cost on each
arm and integer-power strict order. Combine with the retained menu's
existential reduction and four_pair_iff for the full clipped decoder. -/
theorem paid_pair_iff (src : Choice) (hsrc : src∈allChoices)
    (x B P J dL dU n u a b r s : ℕ)
    (hx : 0<x) (hm : x%1024=120) (hJ : 20≤J) (hP : P≤12)
    (hdL : 101≤dL) (hdU : 101≤dU) (hn : 2≤n) (hu : 2≤u)
    (al : (a:ℤ)=offset (routeAt src) (lowerAt src) false+H (lowerAt src).b*n)
    (au : (b:ℤ)=offset (routeAt src) (upperAt src) true+H (upperAt src).b*u)
    (rl : (r:ℤ)=trits (routeAt src) (lowerAt src) false+K (lowerAt src).b*n)
    (ru : (s:ℤ)=trits (routeAt src) (upperAt src) true+K (upperAt src).b*u)
    (head : (B:ℚ)≤(3/2)*((3:ℚ)^P/2^J)*
      ((((routeAt src).rho*x+(routeAt src).C : ℕ):ℚ)/(routeAt src).rho)) :
    let M := routeAt src
    let X := ((M.rho*x+M.C : ℕ):ℚ)/M.rho
    (∃ cL cU : ℕ, 0<cL ∧ 0<cU ∧ cL%9=1 ∧ cU%9=1 ∧
      M.rho*3^r*(cL+debtAt src.lower)=9*2^a*(M.rho*x+M.C) ∧
      M.rho*3^s*(cU+debtAt src.upper)=9*2^b*(M.rho*x+M.C) ∧
      2^dL*cL<B ∧ 2^dU*cU<B ∧ cU<cL) ↔
    (3^r∣M.rho*x+M.C) ∧ (3^s∣M.rho*x+M.C) ∧
      (2:ℚ)^dL*(9*slope a r*X-(debtAt src.lower:ℚ))<B ∧
      (2:ℚ)^dU*(9*slope b s*X-(debtAt src.upper:ℚ))<B ∧
      2^b*3^r<2^a*3^s := by
  dsimp only
  constructor
  · rintro ⟨cL,cU,lp,up,lu,uu,bl,bu,cl,cu,ord⟩
    obtain ⟨rawL,cashL⟩ := (paid_raw_iff src hsrc false x B dL n a r hx hm hn al).1
      ⟨cL,lp,lu,bl,cl⟩
    obtain ⟨rawU,cashU⟩ := (paid_raw_iff src hsrc true x B dU u b s hx hm hu au).1
      ⟨cU,up,uu,bu,cu⟩
    exact ⟨rawL,rawU,cashL,cashU,
      (paid_order_iff src hsrc x B P J dL dU n u a b r s cL cU hx hm hJ hP
        hdL hdU hn hu lp up lu uu al au rl ru head bl bu cl cu).1 ord⟩
  · rintro ⟨rawL,rawU,cashL,cashU,ord⟩
    obtain ⟨cL,lp,lu,bl,cl⟩ := (paid_raw_iff src hsrc false x B dL n a r hx hm hn al).2
      ⟨rawL,cashL⟩
    obtain ⟨cU,up,uu,bu,cu⟩ := (paid_raw_iff src hsrc true x B dU u b s hx hm hu au).2
      ⟨rawU,cashU⟩
    exact ⟨cL,cU,lp,up,lu,uu,bl,bu,cl,cu,
      (paid_order_iff src hsrc x B P J dL dU n u a b r s cL cU hx hm hJ hP
        hdL hdU hn hu lp up lu uu al au rl ru head bl bu cl cu).2 ord⟩

#print axioms make_literal
#print axioms source_literal_iff
#print axioms seed_cash_headroom
#print axioms paid_order_iff
#print axioms paid_pair_iff
end CollatzConjecture.WeightedCentreLiteralPriceNow
