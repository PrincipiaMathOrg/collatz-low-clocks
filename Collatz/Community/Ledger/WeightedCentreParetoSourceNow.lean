import Collatz.Community.Ledger.WeightedCentreParetoTransportNow

namespace CollatzConjecture.WeightedCentreParetoSourceNow
open Function
open WeightedCentreParetoMenuNow
open WeightedCentreParetoPhysicalNow (Pair code route aL aU rL rU coordinates metadata physical_debt)
open WeightedCentreParetoTransportNow (LiteralTarget replace_actual_paid parent_headroom)
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
open WeightedCentreWholeFastRawCashNow (Receipt)
open PreparedDebtConstructiveNow (S actualWord actualWord_identity)
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def twos (M : Route) : ℕ :=
  if M.C=8 then 7 else if M.C=4 then 2 else if M.C=10 then 1 else 0
def denExp (M : Route) : ℕ :=
  if M.rho=4 then 2 else if M.rho=2 then 1 else 0
def terminalId (c : Choice) (upper : Bool) : ℕ :=
  if upper then c.upper else c.lower
def arm (c : Choice) (upper : Bool) : Terminal :=
  if upper then upperAt c else lowerAt c

/-- The exact source-side facts, independent of every repeat and actual
grade. In contrast to the physical target maps, this check needs only
the already frozen metadata of the discarded source maps. -/
abbrev static (c : Choice) (upper : Bool) : Prop :=
  let M := routeAt c
  let t := arm c upper
  let i := terminalId c upper
  M.rho=2^(denExp M) ∧ twos M ≤ 10 ∧
    (if upper then M.f else M.e)+(denExp M:ℤ) ≤ twos M ∧
    (2:ℕ)^(twos M)∣M.rho*120+M.C ∧
    1 ≤ t.K ∧ multAt i=2^(t.K-1) ∧
    0<debtAt i ∧ debtAt i%9=8 ∧ debtAt i ≤ 48*multAt i ∧ debtAt i<2^37

theorem static_of_member (c : Choice) (hc : c∈allChoices) (upper : Bool) :
    static c upper := by
  have h : allChoices.all (fun c=>decide (static c false ∧ static c true))=true := by
    decide +kernel
  have H := of_decide_eq_true ((List.all_eq_true.mp h) c hc)
  cases upper
  · exact H.1
  · exact H.2

private theorem two_dvd (a b : ℕ) (hab : a ≤ b) : (2:ℕ)^a∣2^b := by
  refine ⟨2^(b-a),?_⟩
  rw [←pow_add,show a+(b-a)=b by omega]

/-- Clearing the two known powers of 2 and the mandatory factor 9
recovers the exact positive quotient, including the raw valuation.
No premise about a prescribed trajectory is required here. -/
theorem recover_raw (s h a r N Z : ℕ) (hZ : 2^h∣Z) (h9 : 9∣N)
    (hs : s ≤ a+h) (hN : 0<N)
    (balance : 2^s*3^r*N=9*2^a*Z) :
    ∃ v : ℕ, 0<v ∧ Z=2^h*3^r*v ∧ N=9*2^(a+h-s)*v := by
  obtain ⟨z,hz⟩ := hZ
  obtain ⟨w,hw⟩ := h9
  have e9 : 9*((2:ℕ)^s*3^r*w)=9*(2^(a+h)*z) := calc
    _ = 2^s*3^r*N := by rw [hw]; ring
    _ = 9*2^a*Z := balance
    _ = _ := by rw [hz,pow_add]; ring
  have e := Nat.eq_of_mul_eq_mul_left (by decide : 0<9) e9
  have hd : (3:ℕ)^r∣2^(a+h)*z := ⟨2^s*w,by rw [←e];ring⟩
  have cp : Nat.Coprime ((3:ℕ)^r) ((2:ℕ)^(a+h)) :=
    ((by decide : Nat.Coprime 3 2).pow_left r).pow_right (a+h)
  obtain ⟨v,hv⟩ := cp.dvd_of_dvd_mul_left hd
  have ep : (2:ℕ)^(a+h)=2^s*2^(a+h-s) := by
    rw [←pow_add,show s+(a+h-s)=a+h by omega]
  have ew : ((2:ℕ)^s*3^r)*w=((2:ℕ)^s*3^r)*(2^(a+h-s)*v) := calc
    _ = 2^(a+h)*z := e
    _ = _ := by rw [ep,hv]; ring
  have eqw := Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^s*3^r) ew
  have hN' : N=9*2^(a+h-s)*v := by rw [hw,eqw]; ring
  have vp : 0<v := by
    by_contra! bad
    rw [show v=0 by omega,mul_zero] at hN'
    omega
  exact ⟨v,vp,by rw [hz,hv];ring,hN'⟩

/-- Canonical exact source price plus row unit and the actual dyadic
seed residue force every raw/divisibility/debt premise previously
requested by the transport theorem. -/
theorem source_literal (src : Choice) (hsrc : src∈allChoices) (upper : Bool)
    (x n a r c : ℕ) (hx : x%1024=120) (hn : 2 ≤ n)
    (hc : 0<c) (unit : c%9=1)
    (coord : (a:ℤ)=offset (routeAt src) (arm src upper) upper+H (arm src upper).b*n)
    (bal : (routeAt src).rho*3^r*(c+debtAt (terminalId src upper))=
      9*2^a*((routeAt src).rho*x+(routeAt src).C)) :
    3^r∣(routeAt src).rho*x+(routeAt src).C ∧
    48*debtAt (terminalId src upper) ≤ c+debtAt (terminalId src upper) ∧
    (2:ℕ)^n∣c+debtAt (terminalId src upper) ∧
    debtAt (terminalId src upper)<2^37 := by
  let M := routeAt src
  let t := arm src upper
  let i := terminalId src upper
  let h := twos M
  let s := denExp M
  obtain ⟨hrho,hh,he,hconst,hK,hm,dp,dmod,dbig,dmax⟩ := static_of_member src hsrc upper
  change M.rho=2^s at hrho
  change h ≤ 10 at hh
  change (if upper then M.f else M.e)+(s:ℤ) ≤ h at he
  change (2:ℕ)^h∣M.rho*120+M.C at hconst
  change 1 ≤ t.K at hK
  change multAt i=2^(t.K-1) at hm
  change 0<debtAt i at dp
  change debtAt i%9=8 at dmod
  change debtAt i ≤ 48*multAt i at dbig
  change debtAt i<2^37 at dmax
  have h10 : (2:ℕ)^h∣1024 := by
    change (2:ℕ)^h∣(2:ℕ)^10
    exact two_dvd h 10 hh
  have hx' : x=120+1024*(x/1024) := by
    have e := Nat.mod_add_div x 1024
    rw [hx] at e
    exact e.symm
  have hd : (2:ℕ)^h∣M.rho*x+M.C := by
    rw [hx']
    have e : M.rho*(120+1024*(x/1024))+M.C=
        (M.rho*120+M.C)+M.rho*(1024*(x/1024)) := by ring
    rw [e]
    exact dvd_add hconst (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h10 _) _)
  have h9 : 9∣c+debtAt i := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,unit,dmod]
  change (a:ℤ)=(t.K:ℤ)+5-(if upper then M.f else M.e)+H t.b*n at coord
  have eh : t.K+5+n+s ≤ a+h := by
    by_cases hb : t.b=1 <;> simp [H,hb] at coord <;> omega
  have b : 2^s*3^r*(c+debtAt i)=9*2^a*(M.rho*x+M.C) := by
    rw [←hrho]
    exact bal
  obtain ⟨v,vp,raw,price⟩ := recover_raw s h a r (c+debtAt i) (M.rho*x+M.C)
    hd h9 (by omega) (by omega) b
  have R : (3:ℕ)^r∣M.rho*x+M.C := by
    rw [raw]
    exact ⟨2^h*v,by ring⟩
  have lat : (2:ℕ)^n∣c+debtAt i := by
    rw [price]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (two_dvd n (a+h-s) (by omega)) 9) v
  have power : (2:ℕ)^(t.K+7) ≤ 2^(a+h-s) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have mult : (2:ℕ)^(t.K+7)=256*multAt i := by
    rw [hm,show t.K+7=(t.K-1)+8 by omega,pow_add]
    ring
  have hmin : 9*2^(t.K+7) ≤ c+debtAt i := calc
    _ ≤ 9*2^(a+h-s) := Nat.mul_le_mul_left _ power
    _ ≤ _ := by
      rw [price]
      simpa only [mul_one] using Nat.mul_le_mul_left (9*2^(a+h-s)) (by omega : 1 ≤ v)
  rw [mult] at hmin
  have rel : 48*debtAt i ≤ c+debtAt i := calc
    _ ≤ 48*(48*multAt i) := Nat.mul_le_mul_left _ dbig
    _ = 9*(256*multAt i) := by ring
    _ ≤ _ := hmin
  exact ⟨R,rel,lat,dmax⟩

/-- An explicit uniform bound on the actual seed carry. -/
theorem word_carry (w : List Bool) : S w+2^w.length ≤ 2^w.length*3^w.count true := by
  induction w with
  | nil => simp [S,triplingShortcutWordConstant]
  | cons b w ih =>
    cases b
    · change 2*S w+2^(w.length+1) ≤ 2^(w.length+1)*3^w.count true
      rw [pow_succ]
      nlinarith only [ih]
    · rw [show (true::w).count true=w.count true+1 by simp,List.length_cons]
      change 3^w.count true+2*S w+2^(w.length+1) ≤ 2^(w.length+1)*3^(w.count true+1)
      rw [pow_succ,pow_succ]
      have hp : 1 ≤ (2:ℕ)^w.length := by
        have hp : 0<(2:ℕ)^w.length := by positivity
        omega
      have h := Nat.mul_le_mul_right (3^w.count true) hp
      nlinarith only [ih,h]

/-- Count and contact fields of the actual phase provide parent
headroom; the only size hypothesis is satisfied on the original
nine pure seed phases. -/
theorem seed_headroom {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (i rho C : ℕ) (hp : 0<rho) (hpow : 3^(q+2) ≤ 2^J)
    (hB : 2^(J+5) ≤ f i) :
    0<P.x i ∧ 2^(J+4) ≤ P.x i ∧
    (f i:ℚ) ≤ (3/2)*((3:ℚ)^(q+2)/2^J)*(((rho*P.x i+C : ℕ):ℚ)/rho) := by
  obtain ⟨len,cnt,contact⟩ := actualWord_identity J (P.x i)
  have cc := word_carry (actualWord J (P.x i))
  rw [len,cnt,P.countX i] at cc
  rw [cnt,P.countX i,P.contactX i] at contact
  let S0 := S (actualWord J (P.x i))
  have hS : S0 ≤ 2^J*3^(q+2) := calc
    _ ≤ S0+2^J := Nat.le_add_right _ _
    _ ≤ _ := cc
  have eq : 2^J*f i=3^(q+2)*P.x i+S0 := contact.symm
  have hb : f i ≤ P.x i+2^J := by
    have hmul : (2:ℕ)^J*f i ≤ 2^J*(P.x i+2^J) := calc
      _ = 3^(q+2)*P.x i+S0 := eq
      _ ≤ 2^J*P.x i+2^J*2^J :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hpow) (hS.trans (Nat.mul_le_mul_left _ hpow))
      _ = _ := by ring
    by_contra! bad
    exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left bad (by positivity))
  have h5 : (2:ℕ)^(J+5)=32*2^J := by rw [pow_add];ring
  have h4 : (2:ℕ)^(J+4)=16*2^J := by rw [pow_add];ring
  have h1 : (2:ℕ)^(J+1)=2*2^J := by rw [pow_add];ring
  rw [h5] at hB
  have hxx : 2^(J+1) ≤ P.x i := by rw [h1];omega
  have hxpos : 0<P.x i := (show 0<(2:ℕ)^(J+1) by positivity).trans_le hxx
  have hbound : 2^(J+4) ≤ P.x i := by rw [h4];omega
  refine ⟨hxpos,hbound,?_⟩
  exact parent_headroom rho C (P.x i) (f i) (q+2) J S0 hp hxx hS eq

/-- A source is represented by just its frozen ray, positive exact-row
(unit) augmented price, and actual cash/order/cap tests. All raw
valuation and literal lattice hypotheses have been eliminated. -/
def MenuPaid (x B J dL dU capL capU : ℕ) : Prop :=
  ∃ src∈allChoices, ∃ n u aL0 aU0 rL0 rU0 cL cU : ℕ,
    2 ≤ n ∧ 2 ≤ u ∧ 0<cL ∧ 0<cU ∧ cL%9=1 ∧ cU%9=1 ∧
    (aL0:ℤ)=offset (routeAt src) (lowerAt src) false+H (lowerAt src).b*n ∧
    (aU0:ℤ)=offset (routeAt src) (upperAt src) true+H (upperAt src).b*u ∧
    (rL0:ℤ)=trits (routeAt src) (lowerAt src) false+K (lowerAt src).b*n ∧
    (rU0:ℤ)=trits (routeAt src) (upperAt src) true+K (upperAt src).b*u ∧
    J+aL0 ≤ capL ∧ J+aU0 ≤ capU ∧
    (routeAt src).rho*3^rL0*(cL+debtAt src.lower)=9*2^aL0*((routeAt src).rho*x+(routeAt src).C) ∧
    (routeAt src).rho*3^rU0*(cU+debtAt src.upper)=9*2^aU0*((routeAt src).rho*x+(routeAt src).C) ∧
    cU<cL ∧ 2^dL*cL<B ∧ 2^dU*cU<B

/-- No physical construction of the discarded source maps is needed:
the finite exact algebraic test already implies an actual retained
receipt at the same supplied grade. -/
theorem menu_to_physical {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i,P.y i=P.x i+3) (hmod : ∀ i,P.x i%1024=120)
    (hg : ∀ i,g i=9*f i-1)
    (idx dL dU capL capU : ℕ) (hJ : 20 ≤ J) (hq : q+2 ≤ 12)
    (hdL : 101 ≤ dL) (hdU : 101 ≤ dU) (hpow : 3^(q+2) ≤ 2^J)
    (hB : 2^(J+5) ≤ f idx)
    (paid : MenuPaid (P.x idx) (f idx) J dL dU capL capU) :
    ∃ s : Pair, ∃ n u : ℕ, J+aL s n ≤ capL ∧ J+aU s u ≤ capU ∧
      LiteralTarget s (P.x idx) (f idx) J n u dL dU ∧
      Receipt true (f idx) (J+aL s n) (J+aU s u) dL dU := by
  obtain ⟨src,hsrc,n,u,a,b,r,t,cL,cU,hn,hu,lp,up,lu,uu,al,au,rl,ru,
    capl,capu,balL,balU,ord,cashL,cashU⟩ := paid
  have hp : 0<(routeAt src).rho := by
    have h := (static_of_member src hsrc false).1
    rw [h]
    positivity
  obtain ⟨xp,_,head⟩ := seed_headroom P idx (routeAt src).rho (routeAt src).C hp hpow hB
  obtain ⟨rdiv,Lrel,Llat,Lmax⟩ := source_literal src hsrc false (P.x idx)
    n a r cL (hmod idx) hn lp lu al balL
  obtain ⟨tdiv,Urel,Ulat,Umax⟩ := source_literal src hsrc true (P.x idx)
    u b t cU (hmod idx) hu up uu au balU
  let R := max r t
  have hraw : 3^R∣(routeAt src).rho*P.x idx+(routeAt src).C := by
    dsimp only [R]
    rcases le_total r t with h|h
    · simpa only [max_eq_right h] using tdiv
    · simpa only [max_eq_left h] using rdiv
  obtain ⟨s,n',u',_,_,cl,cu,_,rec,lit⟩ := replace_actual_paid P hDiff hmod hg
    src hsrc n u a b r t R dL dU capL capU idx cL cU hJ hq hdL hdU xp lp up head
    al au rl ru (le_max_left _ _) (le_max_right _ _) capl capu hraw balL balU
    Lmax Umax Lrel Urel Llat Ulat ord cashL cashU
  exact ⟨s,n',u',cl,cu,lit,rec⟩

/-- Conversely the actual retained literal witness is in the
arithmetic menu. This is membership, not a general-helper converse. -/
theorem retained_to_menu (s : Pair) (x B J n u dL dU capL capU : ℕ)
    (cl : J+aL s n ≤ capL) (cu : J+aU s u ≤ capU)
    (lit : LiteralTarget s x B J n u dL dU) :
    MenuPaid x B J dL dU capL capU := by
  obtain ⟨hn,hu,cL,cU,lp,up,_,_,lu,uu,_,_,bl,bu,ord,cashL,cashU,_,_⟩ := lit
  have hs : code s∈allChoices := by cases s <;> decide +kernel
  obtain ⟨al,au,rl,ru⟩ := coordinates s n u (by omega) (by omega)
  obtain ⟨den,cen,_⟩ := metadata s
  obtain ⟨dL',dU',_,_,_,_⟩ := physical_debt s
  rw [←den,←cen,dL'] at bl
  rw [←den,←cen,dU'] at bu
  exact ⟨code s,hs,n,u,aL s n,aU s u,rL s n,rU s u,cL,cU,
    by omega,by omega,lp,up,lu,uu,al,au,rl,ru,cl,cu,bl,bu,ord,cashL,cashU⟩

theorem exact_menu_iff {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i,P.y i=P.x i+3) (hmod : ∀ i,P.x i%1024=120)
    (hg : ∀ i,g i=9*f i-1)
    (idx dL dU capL capU : ℕ) (hJ : 20 ≤ J) (hq : q+2 ≤ 12)
    (hdL : 101 ≤ dL) (hdU : 101 ≤ dU) (hpow : 3^(q+2) ≤ 2^J)
    (hB : 2^(J+5) ≤ f idx) :
    MenuPaid (P.x idx) (f idx) J dL dU capL capU ↔
    ∃ s : Pair, ∃ n u : ℕ, J+aL s n ≤ capL ∧ J+aU s u ≤ capU ∧
      LiteralTarget s (P.x idx) (f idx) J n u dL dU ∧
      Receipt true (f idx) (J+aL s n) (J+aU s u) dL dU := by
  constructor
  · exact menu_to_physical P hDiff hmod hg idx dL dU capL capU hJ hq hdL hdU hpow hB
  · rintro ⟨s,n,u,cl,cu,lit,_⟩
    exact retained_to_menu s _ _ _ n u dL dU capL capU cl cu lit

#print axioms static_of_member
#print axioms recover_raw
#print axioms source_literal
#print axioms word_carry
#print axioms seed_headroom
#print axioms exact_menu_iff
end CollatzConjecture.WeightedCentreParetoSourceNow
