import Collatz.Community.Ledger.WeightedCentreClippedGradeNow

namespace CollatzConjecture.WeightedCentreRayEligibilityNow
open WeightedCentreParetoMenuNow
open WeightedCentreParetoSourceNow (arm terminalId static_of_member source_literal)
open WeightedCentreParetoTransportNow (source_bounds)
open WeightedCentreCanonicalPriceNow (slope normalized_price)
open WeightedCentreLiteralPriceNow (source_literal_iff paid_pair_iff seed_cash_headroom)
open WeightedCentreFiniteCashDecoderNow (actual_next leading_actual)
open WeightedCentreClippedGradeNow (four_pair_iff)
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

/-- A literal ray, with the repeats below two held constant. This extension
makes monotonicity valid on all natural indices without creating new
valid physical choices below two. -/
def hStep (c : Choice) (upper : Bool) : ℕ := if (arm c upper).b=1 then 1 else 3
def kStep (c : Choice) (upper : Bool) : ℕ := if (arm c upper).b=1 then 1 else 2
def aBase (c : Choice) (upper : Bool) : ℕ :=
  (offset (routeAt c) (arm c upper) upper+H (arm c upper).b*2).toNat
def rBase (c : Choice) (upper : Bool) : ℕ :=
  (trits (routeAt c) (arm c upper) upper+K (arm c upper).b*2).toNat

def aRay (c : Choice) (upper : Bool) (n : ℕ) : ℕ :=
  aBase c upper+hStep c upper*(n-2)
def rRay (c : Choice) (upper : Bool) (n : ℕ) : ℕ :=
  rBase c upper+kStep c upper*(n-2)
def lam (c : Choice) (upper : Bool) (n : ℕ) : ℚ :=
  9*WeightedCentreCanonicalPriceNow.slope (aRay c upper n) (rRay c upper n)
def centreX (c : Choice) (x : ℕ) : ℚ :=
  (((routeAt c).rho*x+(routeAt c).C : ℕ):ℚ)/(routeAt c).rho
def beta (P J : ℕ) : ℚ := (3:ℚ)^P/2^J
def D (c : Choice) (upper : Bool) : ℚ := debtAt (terminalId c upper)
def Lead (c : Choice) (upper : Bool) (P J d n : ℕ) : Prop :=
  (2:ℚ)^d*lam c upper n<beta P J
def Pay (c : Choice) (upper : Bool) (x B d n : ℕ) : Prop :=
  (2:ℚ)^d*(lam c upper n*centreX c x-D c upper)<B
def Order (c : Choice) (n u : ℕ) : Prop := lam c true u<lam c false n
def Eligible (c : Choice) (upper : Bool) (x J cap n : ℕ) : Prop :=
  3^(rRay c upper n)∣(routeAt c).rho*x+(routeAt c).C ∧ J+aRay c upper n≤cap

private theorem input_bounds (c : Choice) (hc : c∈allChoices) (upper : Bool) :
    6≤offset (routeAt c) (arm c upper) upper ∧
    (-1:ℤ)≤trits (routeAt c) (arm c upper) upper ∧
    (routeAt c).C≤13 := by
  obtain ⟨al,au,_,_⟩ := source_bounds c hc
  have e : allChoices.all (fun c=>decide
      ((-1:ℤ)≤trits (routeAt c) (lowerAt c) false ∧
       (-1:ℤ)≤trits (routeAt c) (upperAt c) true ∧ (routeAt c).C≤13))=true := by
    decide +kernel
  obtain ⟨rl,ru,hC⟩ := of_decide_eq_true ((List.all_eq_true.mp e) c hc)
  cases upper
  · exact ⟨al,rl,hC⟩
  · exact ⟨au,ru,hC⟩

theorem ray_coordinates (c : Choice) (hc : c∈allChoices) (upper : Bool)
    (n : ℕ) (hn : 2≤n) :
    (aRay c upper n:ℤ)=offset (routeAt c) (arm c upper) upper+H (arm c upper).b*n ∧
    (rRay c upper n:ℤ)=trits (routeAt c) (arm c upper) upper+K (arm c upper).b*n := by
  obtain ⟨al,rl,_⟩ := input_bounds c hc upper
  have hcast : (↑(n-2):ℤ)=(n:ℤ)-2 := by omega
  by_cases b : (arm c upper).b=1
  · simp only [aRay,rRay,aBase,rBase,hStep,kStep,H,K,b,if_true,Nat.cast_add,
      Nat.cast_mul,Nat.cast_one,Int.toNat_of_nonneg (by omega :
        0≤offset (routeAt c) (arm c upper) upper+1*2),
      Int.toNat_of_nonneg (by omega :
        0≤trits (routeAt c) (arm c upper) upper+1*2),hcast]
    constructor <;> ring
  · simp only [aRay,rRay,aBase,rBase,hStep,kStep,H,K,b,if_false,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg (by omega :
        0≤offset (routeAt c) (arm c upper) upper+3*2),
      Int.toNat_of_nonneg (by omega :
        0≤trits (routeAt c) (arm c upper) upper+2*2),hcast]
    constructor <;> ring

theorem clock_ge_repeat (c : Choice) (hc : c∈allChoices) (upper : Bool)
    (n : ℕ) (hn : 2≤n) : n≤aRay c upper n := by
  have e := (ray_coordinates c hc upper n hn).1
  have al := (input_bounds c hc upper).1
  by_cases b : (arm c upper).b=1 <;> simp only [H,b,if_true,if_false] at e <;> omega

theorem clock_mono (c : Choice) (upper : Bool) : Monotone (aRay c upper) := by
  intro n m h
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.sub_le_sub_right h 2)) _

theorem raw_mono (c : Choice) (upper : Bool) : Monotone (rRay c upper) := by
  intro n m h
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.sub_le_sub_right h 2)) _

theorem lam_pos (c : Choice) (upper : Bool) (n : ℕ) : 0<lam c upper n := by
  unfold lam WeightedCentreCanonicalPriceNow.slope
  positivity

theorem next_coordinates (c : Choice) (upper : Bool) (n : ℕ) (hn : 2≤n) :
    aRay c upper (n+1)=aRay c upper n+hStep c upper ∧
    rRay c upper (n+1)=rRay c upper n+kStep c upper := by
  have e : n+1-2=(n-2)+1 := by omega
  simp only [aRay,rRay,e,Nat.mul_add,Nat.mul_one,Nat.add_assoc,and_self]

theorem lam_next (c : Choice) (upper : Bool) (n : ℕ) (hn : 2≤n) :
    lam c upper (n+1) =
      (if (arm c upper).b=1 then (2/3:ℚ) else 8/9)*lam c upper n := by
  obtain ⟨ea,er⟩ := next_coordinates c upper n hn
  unfold lam WeightedCentreCanonicalPriceNow.slope
  rw [ea,er]
  simp only [pow_add]
  by_cases b : (arm c upper).b=1 <;> simp only [hStep,kStep,b,if_true,if_false]
  · norm_num <;> ring
  · norm_num <;> ring

theorem lam_contract (c : Choice) (upper : Bool) (n : ℕ) (hn : 2≤n) :
    lam c upper (n+1)≤(8/9:ℚ)*lam c upper n := by
  rw [lam_next c upper n hn]
  by_cases b : (arm c upper).b=1
  · simp only [b,if_true]
    exact mul_le_mul_of_nonneg_right (by norm_num) (lam_pos c upper n).le
  · simp [b]

theorem lam_antitone (c : Choice) (upper : Bool) : Antitone (lam c upper) := by
  intro n m hnm
  have step : ∀ j : ℕ, lam c upper (j+1)≤lam c upper j := by
    intro j
    by_cases hj : 2≤j
    · exact (lam_contract c upper j hj).trans
        (by nlinarith only [lam_pos c upper j])
    · have e1 : j-2=0 := by omega
      have e2 : j+1-2=0 := by omega
      simp [lam,aRay,rRay,e1,e2]
  have e : ∀ k : ℕ, lam c upper (n+k)≤lam c upper n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simpa only [Nat.add_succ] using (step (n+k)).trans ih
  simpa only [Nat.add_sub_of_le hnm] using e (m-n)

-- A constructive elementary decay bound; no logarithmic rounding oracle.
theorem lam_linear_bound (c : Choice) (upper : Bool) (j : ℕ) :
    ((8:ℚ)+j)*lam c upper (2+j)≤8*lam c upper 2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h := lam_contract c upper (2+j) (by omega)
    have w := mul_le_mul_of_nonneg_left h
      (by positivity : (0:ℚ)≤8+(j:ℚ)+1)
    have z : (8+(j:ℚ)+1)*(8/9:ℚ)≤8+j := by
      have h0 : (0:ℚ)≤j := by positivity
      linarith
    have z' := mul_le_mul_of_nonneg_right z (lam_pos c upper (2+j)).le
    push_cast
    rw [Nat.add_succ]
    have result : (8+(j:ℚ)+1)*lam c upper (2+j+1)≤8*lam c upper 2 := by
      nlinarith only [w,z',ih]
    simpa only [Nat.succ_eq_add_one, add_assoc] using result

theorem small_lam (c : Choice) (upper : Bool) (z : ℚ) (hz : 0<z) :
    ∃ n : ℕ, 2≤n ∧ lam c upper n<z := by
  obtain ⟨j,hj⟩ := exists_nat_gt (8*lam c upper 2/z)
  refine ⟨2+j,by omega,?_⟩
  have h := (div_lt_iff₀ hz).1 hj
  have e : 8*lam c upper 2<(8+(j:ℚ))*z := by nlinarith only [h,hz]
  have t := (lam_linear_bound c upper j).trans_lt e
  by_contra! hn
  have hz' := mul_le_mul_of_nonneg_left hn (by positivity : (0:ℚ)≤8+(j:ℚ))
  exact (not_lt_of_ge hz') t

theorem lead_exists (c : Choice) (upper : Bool) (P J d : ℕ) :
    ∃ n : ℕ, 2≤n ∧ Lead c upper P J d n := by
  have hb : 0<beta P J := by unfold beta; positivity
  obtain ⟨n,hn,hsmall⟩ := small_lam c upper (beta P J/(2:ℚ)^d) (by positivity)
  refine ⟨n,hn,?_⟩
  unfold Lead
  have h := (lt_div_iff₀ (by positivity : (0:ℚ)<2^d)).1 hsmall
  simpa only [mul_comm] using h

noncomputable def leastLead (c : Choice) (upper : Bool) (P J d : ℕ) : ℕ :=
  by classical exact Nat.find (lead_exists c upper P J d)

theorem least_lead_spec (c : Choice) (upper : Bool) (P J d : ℕ) :
    let m := leastLead c upper P J d
    2≤ m ∧ Lead c upper P J d m ∧
    ∀ n, 2≤n→Lead c upper P J d n→m≤n := by
  classical
  exact ⟨(Nat.find_spec (lead_exists c upper P J d)).1,
    (Nat.find_spec (lead_exists c upper P J d)).2,
    fun n hn h=>Nat.find_min' (lead_exists c upper P J d) ⟨hn,h⟩⟩

theorem order_exists (c : Choice) (n : ℕ) : ∃ u : ℕ, 2≤u ∧ Order c n u :=
  small_lam c true (lam c false n) (lam_pos c false n)

noncomputable def leastOrder (c : Choice) (n : ℕ) : ℕ :=
  by classical exact Nat.find (order_exists c n)

theorem least_order_spec (c : Choice) (n : ℕ) :
    2≤leastOrder c n ∧ Order c n (leastOrder c n) ∧
    ∀ u, 2≤u→Order c n u→leastOrder c n≤u := by
  classical
  exact ⟨(Nat.find_spec (order_exists c n)).1,(Nat.find_spec (order_exists c n)).2,
    fun u hu h=>Nat.find_min' (order_exists c n) ⟨hu,h⟩⟩

theorem least_order_mono (c : Choice) : Monotone (leastOrder c) := by
  intro a b hab
  obtain ⟨ub,hb,_⟩ := least_order_spec c b
  exact (least_order_spec c a).2.2 _ ub
    (hb.trans_le (lam_antitone c false hab))

theorem eligible_down (c : Choice) (upper : Bool) (x J cap : ℕ)
    {n m : ℕ} (h : n≤ m) (e : Eligible c upper x J cap m) :
    Eligible c upper x J cap n := by
  obtain ⟨raw,clock⟩ := e
  have hr := raw_mono c upper h
  have hd : (3:ℕ)^(rRay c upper n)∣3^(rRay c upper m) := by
    refine ⟨3^(rRay c upper m-rRay c upper n),?_⟩
    rw [←pow_add,show rRay c upper n+(rRay c upper m-rRay c upper n)=rRay c upper m by omega]
  exact ⟨hd.trans raw,(Nat.add_le_add_left (clock_mono c upper h) J).trans clock⟩

/-- Actual raw divisibility and a clock cap form exactly an initial
interval of repeat indices. The cap alone gives a finite first failure. -/
theorem eligible_interval (c : Choice) (hc : c∈allChoices) (upper : Bool)
    (x J cap : ℕ) :
    ∃ N : ℕ, ∀ n, 2≤n→(Eligible c upper x J cap n ↔ n≤N) := by
  classical
  have fail : ∃ n, 2≤n ∧ ¬Eligible c upper x J cap n := by
    refine ⟨cap+2,by omega,?_⟩
    intro e
    have h := clock_ge_repeat c hc upper (cap+2) (by omega)
    have h' := e.2
    omega
  let k := Nat.find fail
  have hk : 2≤k ∧ ¬Eligible c upper x J cap k := Nat.find_spec fail
  refine ⟨k-1,?_⟩
  intro n hn
  constructor
  · intro e
    by_contra! bad
    have hkn : k≤n := by omega
    exact hk.2 (eligible_down c upper x J cap hkn e)
  · intro bound
    by_contra! bad
    have hkn : k≤n := Nat.find_min' fail ⟨hn,bad⟩
    omega

theorem slope_debt_lattice (c : Choice) (hc : c∈allChoices)
    (upper : Bool) (x n : ℕ) (hx : 0<x) (hm : x%1024=120) (hn : 2≤n)
    (raw : 3^(rRay c upper n)∣(routeAt c).rho*x+(routeAt c).C) :
    48*D c upper≤lam c upper n*centreX c x := by
  have hp : 0<(routeAt c).rho := by
    rw [(static_of_member c hc upper).1]
    positivity
  have coord := (ray_coordinates c hc upper n hn).1
  obtain ⟨p,pp,pu,bal⟩ := (source_literal_iff c hc upper x n
    (aRay c upper n) (rRay c upper n) hx hm hn coord).1 raw
  have h := (source_literal c hc upper x n (aRay c upper n)
    (rRay c upper n) p hm hn pp pu coord bal).2.1
  have hq : 48*(debtAt (terminalId c upper):ℚ)≤(p:ℚ)+debtAt (terminalId c upper) := by
    exact_mod_cast h
  have bal' := normalized_price (routeAt c).rho ((routeAt c).rho*x+(routeAt c).C)
    (aRay c upper n) (rRay c upper n) (p+debtAt (terminalId c upper)) hp bal
  push_cast at bal'
  change 48*(debtAt (terminalId c upper):ℚ)≤
    9*WeightedCentreCanonicalPriceNow.slope (aRay c upper n) (rRay c upper n)*centreX c x
  unfold centreX
  simp only [Nat.cast_add,Nat.cast_mul]
  linarith only [hq,bal']

/-- Actual pointwise four schedules with no abstract cash, order or
interval hypotheses. All three are derived from the actual counted
seed, frozen literal prices and the geometric rays. -/
theorem four_actual {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (c : Choice) (hc : c∈allChoices) (v dL dU capL capU : ℕ)
    (hm : P.x v%1024=120) (hpow : 3^(q+2)≤2^J)
    (hB : 2^(J+5)≤f v) (hdL : 101≤dL) (hdU : 101≤dU) :
    let mL := leastLead c false (q+2) J dL
    let mU := leastLead c true (q+2) J dU
    let o := leastOrder c
    (∃ n u, 2≤n ∧ 2≤u ∧ Eligible c false (P.x v) J capL n ∧
      Eligible c true (P.x v) J capU u ∧
      Pay c false (P.x v) (f v) dL n ∧ Pay c true (P.x v) (f v) dU u ∧ Order c n u) ↔
    ∃ n p, (n=mL-1 ∨ n=mL) ∧ (p=mU-1 ∨ p=mU) ∧
      2≤n ∧ 2≤p ∧ Eligible c false (P.x v) J capL n ∧
      Eligible c true (P.x v) J capU (max p (o n)) ∧
      Pay c false (P.x v) (f v) dL n ∧ Pay c true (P.x v) (f v) dU (max p (o n)) ∧
      Order c n (max p (o n)) := by
  dsimp only
  let x := P.x v
  let B := f v
  have xp : 0<x := by dsimp only [x]; omega
  have hp : 0<(routeAt c).rho := by
    rw [(static_of_member c hc false).1]
    positivity
  obtain ⟨Xpos,head,lowerhead⟩ := seed_cash_headroom P v (routeAt c).rho
    (routeAt c).C hp hpow hB
  change 0<centreX c x at Xpos
  change (B:ℚ)≤(17/16)*beta (q+2) J*centreX c x at head
  change beta (q+2) J*centreX c x-beta (q+2) J*((routeAt c).C:ℚ)/(routeAt c).rho≤B at lowerhead
  have bpos : 0<beta (q+2) J := by unfold beta; positivity
  have ble : beta (q+2) J≤1 := by
    unfold beta
    rw [div_le_iff₀ (by positivity : (0:ℚ)<2^J),one_mul]
    exact_mod_cast hpow
  have cred (upper : Bool) (d : ℕ) (hd : 101≤d) :
      beta (q+2) J*((routeAt c).C:ℚ)/(routeAt c).rho≤(2:ℚ)^d*D c upper := by
    have hC := (input_bounds c hc upper).2.2
    have hCd : (((routeAt c).C:ℕ):ℚ)/(routeAt c).rho≤13 := by
      rw [div_le_iff₀ (by exact_mod_cast hp : (0:ℚ)<(routeAt c).rho)]
      have hp' : (1:ℚ)≤(routeAt c).rho := by exact_mod_cast (show 1≤(routeAt c).rho by omega)
      have hC' : ((routeAt c).C:ℚ)≤13 := by exact_mod_cast hC
      linarith
    have h0 : (0:ℚ)≤((routeAt c).C:ℚ)/(routeAt c).rho := by positivity
    have h1 := mul_le_mul_of_nonneg_right ble h0
    have h2 : 13≤(2:ℚ)^d := by
      have h := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤d by omega)
      have hh : (16:ℕ)≤2^d := by simpa using h
      exact le_trans (by norm_num : (13:ℚ)≤16) (by exact_mod_cast hh)
    have dp := (static_of_member c hc upper).2.2.2.2.2.2.1
    have de : (1:ℚ)≤D c upper := by unfold D; exact_mod_cast (show 1≤debtAt (terminalId c upper) by omega)
    have he := mul_le_mul_of_nonneg_left de (by positivity : (0:ℚ)≤2^d)
    rw [mul_one] at he
    rw [mul_div_assoc]
    linarith only [h1,hCd,h2,he]
  have suff (upper : Bool) (d n : ℕ) (hd : 101≤d)
      (hd0 : Lead c upper (q+2) J d n) : Pay c upper x B d n :=
    leading_actual (centreX c x) (beta (q+2) J) B (D c upper) (2^d)
      (lam c upper n) (beta (q+2) J*((routeAt c).C:ℚ)/(routeAt c).rho)
      Xpos lowerhead (cred upper d hd) hd0
  have need (upper : Bool) (d cap n : ℕ) (hn : 2≤n)
      (e : Eligible c upper x J cap n) (pay : Pay c upper x B d n) :
      Lead c upper (q+2) J d (n+1) :=
    actual_next (centreX c x) (beta (q+2) J) B (D c upper) (2^d)
      (lam c upper n) (lam c upper (n+1)) Xpos bpos (by positivity) head
      (slope_debt_lattice c hc upper x n xp hm hn e.1) pay (lam_contract c upper n hn)
  obtain ⟨NL,el⟩ := eligible_interval c hc false x J capL
  obtain ⟨NU,eu⟩ := eligible_interval c hc true x J capU
  obtain ⟨hmL,hl,ml⟩ := least_lead_spec c false (q+2) J dL
  obtain ⟨hmU,hu,mu⟩ := least_lead_spec c true (q+2) J dU
  have pair := four_pair_iff (Lead c false (q+2) J dL) (Lead c true (q+2) J dU)
      (Pay c false x B dL) (Pay c true x B dU) (Order c)
      (leastLead c false (q+2) J dL) (leastLead c true (q+2) J dU)
      NL NU (leastOrder c) hmL hmU hl hu ml mu
      (fun n _ _ e=>suff false dL n hdL e) (fun n _ _ e=>suff true dU n hdU e)
      (fun n hn hnN e=>need false dL capL n hn ((el n hn).2 hnN) e)
      (fun n hn hnN e=>need true dU capU n hn ((eu n hn).2 hnN) e)
      (fun a b _ hab _ e=>by
        have h := mul_le_mul_of_nonneg_right (lam_antitone c true hab) Xpos.le
        have h' := mul_le_mul_of_nonneg_left
          (sub_le_sub_right h (D c true)) (by positivity : (0:ℚ)≤2^dU)
        exact h'.trans_lt e)
      (fun a b u hab h=>h.trans_le (lam_antitone c false hab))
      (fun n a b hab h=>(lam_antitone c true hab).trans_lt h)
      (fun n u hu h=>(least_order_spec c n).2.2 u hu h)
      (fun n=>(least_order_spec c n).2.1)
  constructor
  · rintro ⟨n,u,hn,hu,eL,eU,pL,pU,ord⟩
    obtain ⟨a,p,hmA,hmP,ha,hAL,hp0,hPU,payL,payU,order⟩ := pair.1
      ⟨n,u,hn,(el n hn).1 eL,hu,(eu u hu).1 eU,pL,pU,ord⟩
    exact ⟨a,p,hmA,hmP,ha,hp0,(el a ha).2 hAL,
      (eu _ (hp0.trans (le_max_left _ _))).2 hPU,payL,payU,order⟩
  · rintro ⟨a,p,hmA,hmP,ha,hp0,eL,eU,pL,pU,ord⟩
    have hU : 2≤ max p (leastOrder c a) := hp0.trans (le_max_left _ _)
    obtain ⟨n,u,hn,hNL,hu,hNU,payL,payU,order⟩ := pair.2
      ⟨a,p,hmA,hmP,ha,(el a ha).1 eL,hp0,(eu _ hU).1 eU,pL,pU,ord⟩
    exact ⟨n,u,hn,hu,(el n hn).2 hNL,(eu u hu).2 hNU,payL,payU,order⟩

/-- The positivity of both rational slopes allows the literal strict-order
coordinate to be tested by integer products, exactly. -/
theorem order_coordinates (c : Choice) (n u : ℕ) :
    Order c n u ↔
      2^(aRay c true u)*3^(rRay c false n)<(2:ℕ)^(aRay c false n)*3^(rRay c true u) := by
  unfold Order lam WeightedCentreCanonicalPriceNow.slope
  have h9 (a b : ℚ) : 9*a<9*b ↔ a<b := by
    constructor
    · intro h
      by_contra! h'
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℚ)≤9))) h
    · intro h
      exact mul_lt_mul_of_pos_left h (by norm_num)
  rw [h9]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

open WeightedCentreParetoPhysicalNow (Pair code aL aU rL rU coordinates metadata physical_debt)
open WeightedCentreParetoTransportNow (LiteralTarget)

/-- The literal pair test at fixed ray indices, with exact natural
donor prices. The existential prices are eliminated by paid_pair_iff;
the geometric decoder therefore operates on the actual arithmetic
source, not on an inflated or unconnected leading-price predicate. -/
def AtPair (c : Choice) (x B J dL dU capL capU n u : ℕ) : Prop :=
  2≤n ∧ 2≤u ∧ J+aRay c false n≤capL ∧ J+aRay c true u≤capU ∧
  ∃ cL cU : ℕ, 0<cL ∧ 0<cU ∧ cL%9=1 ∧ cU%9=1 ∧
    (routeAt c).rho*3^(rRay c false n)*(cL+debtAt c.lower)=
      9*2^(aRay c false n)*((routeAt c).rho*x+(routeAt c).C) ∧
    (routeAt c).rho*3^(rRay c true u)*(cU+debtAt c.upper)=
      9*2^(aRay c true u)*((routeAt c).rho*x+(routeAt c).C) ∧
    2^dL*cL<B ∧ 2^dU*cU<B ∧ cU<cL

theorem at_pair_iff (c : Choice) (hc : c∈allChoices)
    (x B P J dL dU capL capU n u : ℕ)
    (hx : 0<x) (hm : x%1024=120) (hJ : 20≤J) (hP : P≤12)
    (hdL : 101≤dL) (hdU : 101≤dU)
    (head : (B:ℚ)≤(3/2)*beta P J*centreX c x) :
    AtPair c x B J dL dU capL capU n u ↔
    2≤n ∧ 2≤u ∧ Eligible c false x J capL n ∧ Eligible c true x J capU u ∧
      Pay c false x B dL n ∧ Pay c true x B dU u ∧ Order c n u := by
  have eq (hn : 2≤n) (hu : 2≤u) :=
    paid_pair_iff c hc x B P J dL dU n u (aRay c false n) (aRay c true u)
      (rRay c false n) (rRay c true u) hx hm hJ hP hdL hdU hn hu
      (ray_coordinates c hc false n hn).1 (ray_coordinates c hc true u hu).1
      (ray_coordinates c hc false n hn).2 (ray_coordinates c hc true u hu).2 head
  constructor
  · rintro ⟨hn,hu,cl,cu,prices⟩
    obtain ⟨rL,rU,pL,pU,ord⟩ := (eq hn hu).1 prices
    exact ⟨hn,hu,⟨rL,cl⟩,⟨rU,cu⟩,pL,pU,(order_coordinates c n u).2 ord⟩
  · rintro ⟨hn,hu,⟨rawL,cl⟩,⟨rawU,cu⟩,pL,pU,ord⟩
    exact ⟨hn,hu,cl,cu,(eq hn hu).2 ⟨rawL,rawU,pL,pU,(order_coordinates c n u).1 ord⟩⟩

theorem at_pair_menu (c : Choice) (hc : c∈allChoices)
    (x B J dL dU capL capU n u : ℕ) :
    AtPair c x B J dL dU capL capU n u →
      WeightedCentreParetoSourceNow.MenuPaid x B J dL dU capL capU := by
  rintro ⟨hn,hu,cl,cu,cL,cU,lp,up,lu,uu,bL,bU,pL,pU,ord⟩
  obtain ⟨aa,rr⟩ := ray_coordinates c hc false n hn
  obtain ⟨bb,ss⟩ := ray_coordinates c hc true u hu
  exact ⟨c,hc,n,u,aRay c false n,aRay c true u,rRay c false n,rRay c true u,cL,cU,
    hn,hu,lp,up,lu,uu,aa,bb,rr,ss,cl,cu,bL,bU,ord,pL,pU⟩

theorem retained_at_pair (s : Pair) (x B J dL dU capL capU n u : ℕ)
    (cl : J+aL s n≤capL) (cu : J+aU s u≤capU)
    (lit : LiteralTarget s x B J n u dL dU) :
    AtPair (code s) x B J dL dU capL capU n u := by
  have hc : code s∈allChoices := by cases s <;> decide +kernel
  obtain ⟨hn,hu,cL,cU,lp,up,_,_,lu,uu,_,_,bL,bU,ord,pL,pU,_,_⟩ := lit
  obtain ⟨al,au,rl,ru⟩ := coordinates s n u (by omega) (by omega)
  obtain ⟨aa,rr⟩ := ray_coordinates (code s) hc false n (by omega)
  obtain ⟨bb,ss⟩ := ray_coordinates (code s) hc true u (by omega)
  have aeq : aRay (code s) false n=aL s n := by
    simp [arm] at aa
    omega
  have beq : aRay (code s) true u=aU s u := by
    simp [arm] at bb
    omega
  have req : rRay (code s) false n=rL s n := by
    simp [arm] at rr
    omega
  have seq : rRay (code s) true u=rU s u := by
    simp [arm] at ss
    omega
  obtain ⟨den,cen,_⟩ := metadata s
  obtain ⟨d1,d2,_,_,_,_⟩ := physical_debt s
  unfold AtPair
  rw [aeq,beq,req,seq,den,cen,←d1,←d2]
  exact ⟨by omega,by omega,cl,cu,cL,cU,lp,up,lu,uu,bL,bU,pL,pU,ord⟩

/-- Full 431-to-four-times-14 pointwise arithmetic equivalence on a
physical seed. The source theorem also gives the actual physical
same-grade donor pair for every successful test. -/
theorem menu_four {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i,P.y i=P.x i+3) (hmod : ∀ i,P.x i%1024=120)
    (hg : ∀ i,g i=9*f i-1) (v dL dU capL capU : ℕ)
    (hJ : 20≤J) (hq : q+2≤12) (hdL : 101≤dL) (hdU : 101≤dU)
    (hpow : 3^(q+2)≤2^J) (hB : 2^(J+5)≤f v) :
    WeightedCentreParetoSourceNow.MenuPaid (P.x v) (f v) J dL dU capL capU ↔
    ∃ s : Pair, let c := code s
      ∃ n p : ℕ, (n=leastLead c false (q+2) J dL-1 ∨ n=leastLead c false (q+2) J dL) ∧
        (p=leastLead c true (q+2) J dU-1 ∨ p=leastLead c true (q+2) J dU) ∧
        2≤n ∧ 2≤p ∧ Eligible c false (P.x v) J capL n ∧
        Eligible c true (P.x v) J capU (max p (leastOrder c n)) ∧
        Pay c false (P.x v) (f v) dL n ∧ Pay c true (P.x v) (f v) dU (max p (leastOrder c n)) ∧
        Order c n (max p (leastOrder c n)) := by
  have hc (s : Pair) : code s∈allChoices := by cases s <;> decide +kernel
  have xp : 0<P.x v := by have h := hmod v;omega
  have head (s : Pair) : (f v:ℚ)≤(3/2)*beta (q+2) J*centreX (code s) (P.x v) := by
    have hp : 0<(routeAt (code s)).rho := by
      rw [(static_of_member (code s) (hc s) false).1]
      positivity
    obtain ⟨_,_,h⟩ := WeightedCentreParetoSourceNow.seed_headroom P v
      (routeAt (code s)).rho (routeAt (code s)).C hp hpow hB
    exact h
  constructor
  · intro paid
    obtain ⟨s,n,u,cl,cu,lit,_⟩ :=
      WeightedCentreParetoSourceNow.menu_to_physical P hDiff hmod hg v dL dU capL capU
        hJ hq hdL hdU hpow hB paid
    have atp := retained_at_pair s (P.x v) (f v) J dL dU capL capU n u cl cu lit
    have e := (at_pair_iff (code s) (hc s) (P.x v) (f v) (q+2) J dL dU capL capU n u
      xp (hmod v) hJ hq hdL hdU (head s)).1 atp
    exact ⟨s,(four_actual P (code s) (hc s) v dL dU capL capU (hmod v) hpow hB hdL hdU).1 ⟨n,u,e⟩⟩
  · rintro ⟨s,n,p,h1,h2,hn,hp,eL,eU,pL,pU,ord⟩
    let u := max p (leastOrder (code s) n)
    have hu : 2≤u := hp.trans (le_max_left _ _)
    have e := (at_pair_iff (code s) (hc s) (P.x v) (f v) (q+2) J dL dU capL capU n u
      xp (hmod v) hJ hq hdL hdU (head s)).2 ⟨hn,hu,eL,eU,pL,pU,ord⟩
    exact at_pair_menu (code s) (hc s) (P.x v) (f v) J dL dU capL capU n u e

#print axioms ray_coordinates
#print axioms lam_contract
#print axioms least_lead_spec
#print axioms least_order_mono
#print axioms eligible_interval
#print axioms four_actual
#print axioms menu_four
end CollatzConjecture.WeightedCentreRayEligibilityNow
