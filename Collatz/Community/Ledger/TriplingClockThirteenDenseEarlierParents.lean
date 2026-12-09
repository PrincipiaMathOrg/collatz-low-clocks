import Collatz.Community.Ledger.TriplingClockThirteenGateDiscount
import Collatz.Community.Ledger.TriplingClockThirteenDiscountPullback
import Collatz.Community.Ledger.TriplingClockThirteenEarlierGateWord

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace CollatzConjecture.TriplingClockThirteenEarlierGateSelector
open Function TriplingClockThirteenEarlierGateWord

theorem oddHit (s p : ℕ) (hs : Odd s) (a b : ℕ) :
    ∃ j k : ℕ, a+s*j=b+2^p*k := by
  induction p generalizing a b with
  | zero =>
    obtain ⟨z,hz⟩ := hs
    refine ⟨b,a+2*z*b,?_⟩
    rw [hz]; ring
  | succ p ih =>
    have hp : ∃ t : ℕ, (a+s*t)%2=b%2 := by
      have hs2 := Nat.odd_iff.mp hs
      by_cases hab : a%2=b%2
      · exact ⟨0,by simpa using hab⟩
      · exact ⟨1,by simp only [Nat.mul_one]; omega⟩
    obtain ⟨t,ht⟩ := hp
    obtain ⟨j,k,hjk⟩ := ih ((a+s*t)/2) (b/2)
    refine ⟨t+2*j,k,?_⟩
    calc
      a+s*(t+2*j) = (a+s*t)+2*(s*j) := by ring
      _ = ((a+s*t)%2+2*((a+s*t)/2))+2*(s*j) :=
        congrArg (fun v : ℕ => v+2*(s*j)) (Nat.mod_add_div (a+s*t) 2).symm
      _ = (a+s*t)%2+2*((a+s*t)/2+s*j) := by ring
      _ = b%2+2*(b/2+2^p*k) := by rw [ht,hjk]
      _ = (b%2+2*(b/2))+2^(p+1)*k := by rw [pow_succ]; ring
      _ = b+2^(p+1)*k := by rw [Nat.mod_add_div]

private theorem halvePower (e q : ℕ) : shortcutStep^[e] (2^e*q) = q :=
  shortcutFork_halvings e q

private theorem steeringPrefix (a s h e p b : ℕ) (hs : Odd s) :
    ∃ j0 r0 : ℕ, ∀ k : ℕ,
      shortcutStep^[h+e] (a+s*(j0+2^(h+e+p)*k)) =
        b+2^p*(r0+3^h*s*k) := by
  have ho : Odd (3^h : ℕ) := by
    exact (by decide : Odd (3:ℕ)).pow
  obtain ⟨v,l,hv0⟩ := oddHit (3^h) (e+p) ho 0 (1+2^e*b)
  have hv : 3^h*v = 1+2^e*b+2^(e+p)*l := by simpa only [Nat.zero_add] using hv0
  obtain ⟨j0,n,hj⟩ := oddHit s (h+e+p) hs (a+1) (2^h*v)
  refine ⟨j0,l+3^h*n,?_⟩
  intro k
  let x := a+s*(j0+2^(h+e+p)*k)
  let w := v+2^(e+p)*(n+s*k)
  let z := b+2^p*((l+3^h*n)+3^h*s*k)
  have hx : x+1=2^h*w := by
    calc
      x+1 = ((a+1)+s*j0)+2^(h+e+p)*(s*k) := by dsimp [x]; ring
      _ = 2^h*w := by rw [hj]; dsimp [w]; simp only [pow_add]; ring
  have hz : 3^h*w=1+2^e*z := by
    dsimp [w,z]
    rw [Nat.mul_add,hv]
    simp only [pow_add]; ring
  have hw : 0<w := by
    by_contra! hn
    have hzero : w=0 := by omega
    rw [hzero,Nat.mul_zero] at hx
    omega
  have hFirst : shortcutStep^[h] x = 2^e*z := by
    rw [show x=2^h*w-1 by omega, adaptive_odd_shift h w hw, hz]; omega
  change shortcutStep^[h+e] x = z
  calc
    _ = shortcutStep^[e] (shortcutStep^[h] x) := by
      rw [Nat.add_comm h e,iterate_add_apply]
    _ = z := by rw [hFirst,halvePower]

def targetSeed : Bool → ℕ
  | false => 230951267109699580
  | true => 2866390147235707879420

def targetStride : Bool → ℕ
  | false => 657366253849018368
  | true => 10770288703062316941312

private def bits : Bool → ℕ | false => 37 | true => 51
private def head : Bool → ℕ | false => 123509752969 | true => 1439696127345801
private def offset : Bool → ℕ | false => 1965 | true => 1398
private def terminalInput (deep : Bool) : ℕ := 247352410111+2^38*head deep

private theorem terminal (deep : Bool) (k : ℕ) :
    shortcutStep^[38] (terminalInput deep+2^(38+bits deep)*k) =
      targetSeed deep+targetStride deep*(offset deep+2187*k) := by
  have he : terminalInput deep + 2^(38+bits deep)*k =
      247352410111+2^38*(head deep+2^(bits deep)*k) := by
    dsimp [terminalInput]; rw [pow_add]; ring
  rw [he]
  cases deep with
  | false => exact depthTwentyFourTarget k
  | true => exact depthThirtyEightTarget k

private theorem stride_eq (deep : Bool) :
    targetStride deep*2187=2^(bits deep)*3^21 := by cases deep <;> decide

theorem select (deep : Bool) (a s h e : ℕ) (hs : Odd s) :
    ∃ j0 step out0 outS : ℕ, 0<step ∧ (∃ p : ℕ, step = 2^p) ∧
      (∀ k : ℕ, shortcutStep^[h+e+38] (a+s*(j0+step*k)) = out0+outS*k) ∧
      (∀ k : ℕ, ∃ w : ℕ, out0+outS*k = targetSeed deep+targetStride deep*w) ∧
      2^(h+e+38)*outS = 3^(h+21)*s*step := by
  obtain ⟨j0,r0,H⟩ := steeringPrefix a s h e (38+bits deep) (terminalInput deep) hs
  let step : ℕ := 2^(h+e+(38+bits deep))
  let out0 := targetSeed deep+targetStride deep*(offset deep+2187*r0)
  let outS := (targetStride deep*2187)*(3^h*s)
  refine ⟨j0,step,out0,outS,by dsimp [step]; positivity,⟨h+e+(38+bits deep),rfl⟩,?_,?_,?_⟩
  · intro k
    let x := a+s*(j0+step*k)
    have initial : shortcutStep^[h+e] x =
        terminalInput deep+2^(38+bits deep)*(r0+3^h*s*k) := H k
    change shortcutStep^[h+e+38] x=out0+outS*k
    calc
      _ = shortcutStep^[38] (shortcutStep^[h+e] x) := by
            rw [Nat.add_comm (h+e) 38,iterate_add_apply]
      _ = out0+outS*k := by
            rw [initial,terminal]; dsimp [out0,outS]; ring
  · intro k
    refine ⟨offset deep+2187*(r0+3^h*s*k),?_⟩
    dsimp [out0,outS]; ring
  · dsimp [step,outS]
    rw [stride_eq deep]
    simp only [pow_add]; ring

end CollatzConjecture.TriplingClockThirteenEarlierGateSelector


namespace CollatzConjecture.TriplingClockThirteenDenseEarlierParents
open Function TriplingClockThirteenEarlierGateSelector

def gate (deep : Bool) (k : ℕ) : ℕ := targetSeed deep + targetStride deep*k
def parent (c : ℕ) : ℕ := 2*c+8

private abbrev Agree (P : ℕ → Prop) (x : ℕ) : Prop := P x ↔ P (9*x-1)

private theorem parent24 (k : ℕ) : parent (gate false k) =
    461902534219399168 + 1314732507698036736*k := by
  change 2*(230951267109699580+657366253849018368*k)+8 = _
  ring

private theorem parent38 (k : ℕ) : parent (gate true k) =
    5732780294471415758848 + 21540577406124633882624*k := by
  change 2*(2866390147235707879420+10770288703062316941312*k)+8 = _
  ring

private theorem earlierParentPrice {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (k : ℕ) :
    let b := parent (gate deep k)
    0 < b ∧ b%9=1 ∧ W b ≤ b := by
  dsimp only
  cases deep with
  | false =>
    rw [parent24]
    refine ⟨by omega, by omega, ?_⟩
    exact TriplingAffineRoute.light_sound hw
      (c:=(461902534219399168,1314732507698036736)) (by decide) k
  | true =>
    rw [parent38]
    refine ⟨by omega, by omega, ?_⟩
    exact TriplingAffineRoute.light_sound hw
      (c:=(5732780294471415758848,21540577406124633882624)) (by decide) k

theorem earlierTransfer {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (k : ℕ)
    (below : TriplingAgreementBelowWith W P (parent (gate deep k))) :
    (P (9*gate deep k-1) ↔ P 1) ∧
    (Agree P (parent (gate deep k)) ↔ Agree P (gate deep k)) := by
  cases deep
  · exact TriplingClockThirteenChargedGate.triplingClockThirteenChargedGateTwentyFour
      hp hw k (parent (gate false k)) (gate false k) below (parent24 k) rfl
  · exact TriplingClockThirteenChargedGate.triplingClockThirteenChargedGateThirtyEight
      hp hw k (parent (gate true k)) (gate true k) below (parent38 k) rfl

private theorem payEarlier {P : ℕ → Prop} {W : ℕ → ℕ} {C : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (k : ℕ) (below : TriplingAgreementBelowWith W P (parent C))
    (hlt : gate deep k < C) : P (gate deep k) ↔ P 1 := by
  let b := parent (gate deep k)
  obtain ⟨bp,b9,bw⟩ := earlierParentPrice hw deep k
  have small : b < parent C := by dsimp [b,parent]; omega
  have hless : W b < W (parent C) :=
    bw.trans_lt (small.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have bought : Agree P b := below b bp b9 hless
  have lower : TriplingAgreementBelowWith W P b :=
    fun x hx hx9 hxw => below x hx hx9 (hxw.trans hless)
  obtain ⟨upper, eqv⟩ := earlierTransfer hp hw deep k lower
  exact (eqv.mp bought).trans upper

theorem labelIterate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hp _)

theorem sourceCylinderRelease (x S : ℕ) (hS : 0 < S) :
    ∃ L q s : ℕ, S = 2 ^ L * q ∧ Odd q ∧
      s = shortcutSlope L x * q ∧ Odd s ∧ 0 < s ∧
      ∀ j : ℕ, shortcutStep^[L] (x + S * j) = shortcutStep^[L] x + s * j := by
  obtain ⟨L, q, hq, ho⟩ := adaptive_exists_odd_part S hS
  have hs : Odd (shortcutSlope L x * q) := by
    rw [shortcutSlope_eq_three_pow]
    have hp : Odd ((3 : ℕ) ^ shortcutOddCount L x) := by
      exact (by decide : Odd (3:ℕ)).pow
    exact hp.mul ho
  have hpos : 0 < shortcutSlope L x * q := by
    obtain ⟨v,hv⟩ := hs
    omega
  refine ⟨L, q, _, hq, ho, rfl, hs, hpos, ?_⟩
  intro j
  simpa only [hq, Nat.mul_assoc] using shortcutIterate_add_pow L x (q * j)

private theorem reset_succ_le_two_pow (n : ℕ) : n + 1 ≤ (2:ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem reset_dyadic_bracket {A D : ℕ} (hd : 0 < D) (ha : D < A) :
    ∃ e : ℕ, D * 2^e < A ∧ A ≤ 2 * (D * 2^e) := by
  have hex : ∃ n : ℕ, A ≤ 2 * (D * 2^n) := by
    refine ⟨A, ?_⟩
    have hu := reset_succ_le_two_pow A
    have hv := Nat.mul_le_mul_right (2^A) (show 1 ≤ D by omega)
    simp only [one_mul] at hv
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hh : Nat.find hex with
  | zero => simpa using ha
  | succ j =>
    have hj : j < Nat.find hex := by rw [hh]; omega
    have hn : ¬ A ≤ 2 * (D * 2^j) := Nat.find_min hex hj
    calc
      D * 2^(j+1) = 2 * (D * 2^j) := by rw [pow_succ]; ring
      _ < A := by omega

theorem reset_nat_balance (cs us hmin : ℕ) (hc : 0 < cs) (hu : 0 < us) :
    ∃ h e : ℕ, hmin ≤ h ∧
      cs * 2^38 * 2^h * 2^e < 3 * (us * 3^21 * 3^h) ∧
      3 * (us * 3^21 * 3^h) ≤ 2 * (cs * 2^38 * 2^h * 2^e) := by
  let k := hmin + cs * 2^38
  let h := 2*k
  have hk : cs * 2^38 < 2^k := by
    have hh := reset_succ_le_two_pow k
    dsimp [k] at hh ⊢
    omega
  have hg : (2:ℕ)^k * 2^h ≤ 3^h := by
    change (2:ℕ)^k * 2^(2*k) ≤ 3^(2*k)
    calc
      2^k * 2^(2*k) = (2 * 2^2)^k := by rw [pow_mul, mul_pow]
      _ ≤ 3^(2*k) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide) k
  have hp : 1 ≤ 3*(us*3^21) := by
    have hp' : 0 < 3*(us*3^21) := by positivity
    omega
  have hh : cs*2^38*2^h < 3*(us*3^21*3^h) := calc
    cs*2^38*2^h < 2^k*2^h := Nat.mul_lt_mul_of_pos_right hk (by positivity)
    _ ≤ 3^h := hg
    _ = 1*3^h := by simp
    _ ≤ (3*(us*3^21))*3^h := Nat.mul_le_mul_right _ hp
    _ = _ := by ring
  obtain ⟨e, he, hf⟩ := reset_dyadic_bracket (by positivity : 0 < cs*2^38*2^h) hh
  exact ⟨h, e, by dsimp [h,k]; omega, he, hf⟩

private theorem reset_affine_eventually (c0 s a0 t : ℕ) (hl : s < 3*t) (hu : 3*t ≤ 2*s) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → c0+s*j < 3*(a0+t*j) ∧ a0+t*j < c0+s*j := by
  refine ⟨c0+a0+1, ?_⟩
  intro j hj
  have h1 := Nat.mul_le_mul_right j (show s+1 ≤ 3*t by omega)
  have h2 := Nat.mul_le_mul_right j (show t+1 ≤ s by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1 h2
  constructor
  · calc
      c0+s*j < 3*a0+(3*t)*j := by omega
      _ = 3*(a0+t*j) := by ring
  · omega

theorem denseOrbit (src dst : Bool) (a m minClock : ℕ) (hm : 0 < m) :
    ∃ L r step : ℕ, minClock ≤ L ∧ 0 < step ∧ (∃ p : ℕ, step = 2^p) ∧ ∀ k : ℕ, ∃ j' : ℕ,
      shortcutStep^[L] (gate src (a+m*(r+step*k))) = gate dst j' ∧
      gate src (a+m*(r+step*k)) < 3*gate dst j' ∧
      gate dst j' < gate src (a+m*(r+step*k)) := by
  let C := gate src a
  let D := targetStride src * m
  have hspos : 0 < targetStride src := by cases src <;> decide
  have hD : 0 < D := Nat.mul_pos hspos hm
  have hspace (v : ℕ) : gate src (a+m*v) = C+D*v := by
    dsimp [C,D,gate]
    ring
  obtain ⟨R, q, s, _, _, _, hsOdd, hsPos, hrelease⟩ := sourceCylinderRelease C D hD
  obtain ⟨h, e, hmin, hlow, hhigh⟩ := reset_nat_balance D s minClock hD hsPos
  obtain ⟨j0, step, out0, outS, hstep, hdyadic, hmove, htarget, hslope⟩ :=
    TriplingClockThirteenEarlierGateSelector.select dst (shortcutStep^[R] C) s h e hsOdd
  let F : ℕ := 2^(h+e+38)
  have hF : 0 < F := by dsimp [F]; positivity
  have htwo : F = 2^38*2^h*2^e := by
    dsimp [F]
    rw [pow_add, pow_add]
    ring
  have hthree : (3:ℕ)^(h+21) = 3^21*3^h := by rw [pow_add]; ring
  have hsync : F*outS = 3^(h+21)*s*step := hslope
  have hL : F*(D*step) < F*(3*outS) := calc
    F*(D*step) = (D*2^38*2^h*2^e)*step := by rw [htwo]; ring
    _ < (3*(s*3^21*3^h))*step := Nat.mul_lt_mul_of_pos_right hlow hstep
    _ = 3*(3^(h+21)*s*step) := by rw [hthree]; ring
    _ = F*(3*outS) := by rw [← hsync]; ring
  have hU : F*(3*outS) ≤ F*(2*(D*step)) := calc
    F*(3*outS) = 3*(F*outS) := by ring
    _ = (3*(s*3^21*3^h))*step := by rw [hsync,hthree]; ring
    _ ≤ (2*(D*2^38*2^h*2^e))*step := Nat.mul_le_mul_right step hhigh
    _ = F*(2*(D*step)) := by rw [htwo]; ring
  have hlo : D*step < 3*outS := Nat.lt_of_mul_lt_mul_left hL
  have hhi : 3*outS ≤ 2*(D*step) := Nat.le_of_mul_le_mul_left hU hF
  obtain ⟨J, hJ⟩ := reset_affine_eventually (C+D*j0) (D*step) out0 outS hlo hhi
  have hsource (v : ℕ) : gate src (a+m*(j0+step*v)) = C+D*j0+(D*step)*v := by
    rw [hspace]
    ring
  refine ⟨(h+e+38)+R, j0+step*J, step, by omega, hstep, hdyadic, ?_⟩
  intro k
  have hidx : j0+step*J+step*k = j0+step*(J+k) := by ring
  obtain ⟨w, hw⟩ := htarget (J+k)
  have hout : out0+outS*(J+k) = gate dst w := hw
  obtain ⟨hleft, hright⟩ := hJ (J+k) (by omega)
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hidx, Function.iterate_add_apply, hspace, hrelease, hmove, hout]
  · rw [hidx, hsource, ← hout]
    exact hleft
  · rw [hidx, hsource, ← hout]
    exact hright

/-- In each prescribed cofactor progression on either deep source, an infinite
    subprogression reaches an earlier parent on the chosen destination family.
    The ordinary clock can be chosen arbitrarily long. The comparison at every
    selected source uses the original strict induction budget. -/
theorem denseEarlierParentAgreement (src dst : Bool) (a m minClock : ℕ) (hm : 0 < m) :
    ∃ L r step : ℕ, minClock ≤ L ∧ 0 < step ∧ (∃ p : ℕ, step = 2^p) ∧ ∀ k : ℕ, ∃ j' : ℕ,
      let c := gate src (a+m*(r+step*k))
      let c' := gate dst j'
      shortcutStep^[L] c = c' ∧ c < 3*c' ∧ c' < c ∧
      ∀ (P : ℕ → Prop) (W : ℕ → ℕ), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingRaisedWeightCompatible W → TriplingAgreementBelowWith W P (parent c) →
        (P (parent c) ↔ P (9*parent c-1)) := by
  obtain ⟨L,r,step,hL,hs,hdyadic,rows⟩ := denseOrbit src dst a m minClock hm
  refine ⟨L,r,step,hL,hs,hdyadic,?_⟩
  intro k
  obtain ⟨j',hit,lo,hi⟩ := rows k
  refine ⟨j', hit, lo, hi, ?_⟩
  intro P W hp hw below
  have dest := payEarlier hp hw dst j' below hi
  have labels := labelIterate hp L (gate src (a+m*(r+step*k)))
  rw [hit] at labels
  obtain ⟨high,bridge⟩ := earlierTransfer hp hw src (a+m*(r+step*k)) below
  exact bridge.mpr ((labels.trans dest).trans high.symm)

#print axioms denseOrbit
#print axioms denseEarlierParentAgreement
private theorem gateQuarterSteps (deep : Bool) (j : ℕ) :
    shortcutStep^[2] (gate deep j) = gate deep j / 4 := by
  let c := gate deep j
  have h₄ : c % 4 = 0 := by
    cases deep <;> dsimp [c, gate, targetSeed, targetStride] <;> omega
  have hc : (2:ℕ)^2 * (c/4) = c := by norm_num <;> omega
  exact (congrArg (shortcutStep^[2]) hc).symm.trans (shortcutFork_halvings 2 (c/4))

/-- The ordinary orbit starting two halvings later, at C/4, reaches the
    selected smaller gate and, two more halvings later, its own site C'/4. -/
theorem denseEarlierOrdinaryParentAgreement (src dst : Bool) (a m minClock : ℕ)
    (hm : 0 < m) :
    ∃ t r step : ℕ, minClock ≤ t ∧ 0 < step ∧ (∃ p : ℕ, step = 2^p) ∧ ∀ k : ℕ, ∃ j' : ℕ,
      let c := gate src (a+m*(r+step*k))
      let c' := gate dst j'
      shortcutStep^[t] (c/4) = c' ∧ shortcutStep^[t+2] (c/4) = c'/4 ∧
      c < 3*c' ∧ c' < c ∧ ∀ (P : ℕ → Prop) (W : ℕ → ℕ),
        (∀ n, P n ↔ P (shortcutStep n)) → TriplingRaisedWeightCompatible W →
        TriplingAgreementBelowWith W P (parent c) → (P (parent c) ↔ P (9*parent c-1)) := by
  obtain ⟨L,r,step,hL,hstep,hdyadic,H⟩ := denseEarlierParentAgreement src dst a m (minClock+2) hm
  refine ⟨L-2,r,step,by omega,hstep,hdyadic,?_⟩
  intro k
  obtain ⟨j',hh,hup,hdn,hpar⟩ := H k
  let c := gate src (a+m*(r+step*k))
  let c' := gate dst j'
  have hlen : L-2+2=L := by omega
  have hfirst : shortcutStep^[2] c = c/4 := gateQuarterSteps src _
  have hlast : shortcutStep^[2] c' = c'/4 := gateQuarterSteps dst _
  have hhit : shortcutStep^[L-2] (c/4) = c' := calc
    _ = shortcutStep^[L-2] (shortcutStep^[2] c) := by rw [hfirst]
    _ = shortcutStep^[(L-2)+2] c := by rw [Function.iterate_add_apply]
    _ = c' := by rw [hlen]; exact hh
  have hsite : shortcutStep^[(L-2)+2] (c/4) = c'/4 := calc
    _ = shortcutStep^[2] (shortcutStep^[L-2] (c/4)) := by
      rw [Nat.add_comm (L-2) 2, Function.iterate_add_apply]
    _ = c'/4 := by rw [hhit, hlast]
  exact ⟨j',hhit,hsite,hup,hdn,hpar⟩

#print axioms denseEarlierOrdinaryParentAgreement

private def avoidClock (src : Bool) : ℕ := if src then 51 else 37

private theorem avoidStride (src : Bool) :
    targetStride src = 2^(avoidClock src) * 4782969 := by cases src <;> decide

private theorem avoidReplay (src : Bool) (t j : ℕ) (ht : t ≤ avoidClock src) :
    shortcutStep^[t] (gate src j) = shortcutStep^[t] (targetSeed src) +
      4782969 * (shortcutSlope t (targetSeed src) * 2^(avoidClock src-t)*j) := by
  have hpow : (2:ℕ)^(avoidClock src) = 2^t * 2^(avoidClock src-t) := by
    rw [← pow_add, show t+(avoidClock src-t) = avoidClock src by omega]
  have hgate : gate src j = targetSeed src + 2^t * (2^(avoidClock src-t)*4782969*j) := by
    unfold gate
    rw [avoidStride src,hpow]
    ring
  rw [hgate,shortcutIterate_add_pow]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem avoidPrefix (src : Bool) : ∀ i : Fin (avoidClock src),
    (shortcutStep^[i.val+1] (targetSeed src)) % 4782969 ≠ 1 := by
  cases src <;> decide +kernel

private theorem avoidGateMod (dst : Bool) (v : ℕ) : gate dst v % 4782969 = 1 := by
  have hs : targetSeed dst % 4782969 = 1 := by cases dst <;> decide
  have he : gate dst v = targetSeed dst + 4782969 * (2^(avoidClock dst)*v) := by
    unfold gate
    rw [avoidStride dst]
    ring
  rw [he, Nat.add_mul_mod_self_left]
  exact hs

private theorem avoidGateEven (dst : Bool) (v : ℕ) : Even (gate dst v) := by
  have h0 : Even (targetSeed dst) := by cases dst <;> decide
  have h1 : Even (targetStride dst) := by cases dst <;> decide
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := h1
  exact ⟨a+b*v, by unfold gate; rw [ha,hb]; ring⟩

/-- An entire cofactor progression avoids both deep gates for any specified
    finite number of positive ordinary iterations. -/
theorem finiteOrdinaryAvoid (src : Bool) (K : ℕ) :
    ∃ r step : ℕ, 0 < step ∧ ∀ k t : ℕ, 1 ≤ t → t ≤ K → ∀ dst : Bool, ∀ v : ℕ,
      shortcutStep^[t] (gate src (r+step*k)) ≠ gate dst v := by
  let L := avoidClock src
  let y := shortcutStep^[L] (targetSeed src)
  let s := shortcutSlope L (targetSeed src)*4782969
  have hs : Odd s := by
    change Odd (shortcutSlope (avoidClock src) (targetSeed src)*4782969)
    cases src <;> decide +kernel
  have hrel (j : ℕ) : shortcutStep^[L] (gate src j) = y+s*j := by
    have H := avoidReplay src L j (show L ≤ avoidClock src by exact le_rfl)
    change shortcutStep^[L] (gate src j) = y + 4782969*(shortcutSlope L (targetSeed src)*2^(L-L)*j) at H
    rw [H]
    dsimp only [s]
    rw [Nat.sub_self, pow_zero]
    ring
  obtain ⟨r,b,hr⟩ := TriplingClockThirteenEarlierGateSelector.oddHit s (K+1) hs (y+1) 0
  have hrr : y+1+s*r = 2^(K+1)*b := by simpa only [Nat.zero_add] using hr
  refine ⟨r, 2^(K+1), by positivity, ?_⟩
  intro k t ht1 htK dst v
  by_cases ht : t ≤ L
  · let i : Fin (avoidClock src) := ⟨t-1, by change t-1 < L; omega⟩
    have hmod := avoidPrefix src i
    have hi : i.val+1 = t := by change t-1+1=t; omega
    rw [hi] at hmod
    intro hit
    have he := congrArg (fun z : ℕ => z % 4782969) hit
    change (shortcutStep^[t] (gate src (r+2^(K+1)*k))) % 4782969 = gate dst v % 4782969 at he
    rw [avoidReplay src t _ ht, Nat.add_mul_mod_self_left, avoidGateMod dst v] at he
    exact hmod he
  · have hd : 2^(K+1) ∣ y+s*(r+2^(K+1)*k)+1 := by
      refine ⟨b+s*k, ?_⟩
      calc
        y+s*(r+2^(K+1)*k)+1 = (y+1+s*r)+2^(K+1)*(s*k) := by ring
        _ = _ := by rw [hrr]; ring
    have hall := allOddShortcutPrefix_of_dvd_add_one hd
    have hodd := hall (t-L) (by omega)
    intro hit
    have heven := avoidGateEven dst v
    rw [← hit] at heven
    have hsplit : t = (t-L)+L := by omega
    rw [hsplit, Function.iterate_add_apply, hrel] at heven
    exact hodd heven

/-- For any search limit, infinitely many successful sources avoid both gates
    throughout that search and subsequently reach a strictly smaller gate. -/
theorem arbitrarilyLateDescent (src dst : Bool) (K : ℕ) :
    ∃ L base stride : ℕ, K < L ∧ 0 < stride ∧ ∀ k : ℕ,
      let c := gate src (base+stride*k)
      (∀ t : ℕ, 1 ≤ t → t ≤ K → ∀ d : Bool, ∀ v : ℕ, shortcutStep^[t] c ≠ gate d v) ∧
      ∃ w : ℕ, shortcutStep^[L] c = gate dst w ∧ c < 3*gate dst w ∧ gate dst w < c ∧
        ∀ (P : ℕ → Prop) (W : ℕ → ℕ), (∀ n, P n ↔ P (shortcutStep n)) →
          TriplingRaisedWeightCompatible W → TriplingAgreementBelowWith W P (parent c) →
          (P (parent c) ↔ P (9*parent c-1)) := by
  obtain ⟨a,m,hm,avoid⟩ := finiteOrdinaryAvoid src K
  obtain ⟨L,r,step,hl,hs,_,hit⟩ := denseEarlierParentAgreement src dst a m (K+1) hm
  refine ⟨L,a+m*r,m*step,by omega,Nat.mul_pos hm hs,?_⟩
  intro k
  have eqn : a+m*r+(m*step)*k = a+m*(r+step*k) := by ring
  dsimp only
  rw [eqn]
  exact ⟨avoid (r+step*k), hit k⟩

#print axioms finiteOrdinaryAvoid
#print axioms arbitrarilyLateDescent

end CollatzConjecture.TriplingClockThirteenDenseEarlierParents

namespace CollatzConjecture.TriplingClockThirteenDenseDiscountedParents
open Function
open TriplingClockThirteenGateDiscount (discounted testRank rank_le originalPrices)
private abbrev eg := TriplingClockThirteenGateDiscount.gate
private abbrev ep := TriplingClockThirteenGateDiscount.parent
private abbrev dp := TriplingDiscountPullback.parent
private abbrev InE (x : ℕ) : Prop := discounted x = true

private theorem row_iff (x : ℕ) : InE x ↔ ∃ (d : Bool) (j : ℕ), x = eg d j := by
  change decide (x%8=4 ∧ (x%657366253849018368=230951267109699580 ∨
    x%10770288703062316941312=2866390147235707879420)) = true ↔ _
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, h | h⟩
    · refine ⟨false,x/657366253849018368,?_⟩
      change x = 230951267109699580 + 657366253849018368*(x/657366253849018368)
      simpa only [h] using (Nat.mod_add_div x 657366253849018368).symm
    · refine ⟨true,x/10770288703062316941312,?_⟩
      change x = 2866390147235707879420 + 10770288703062316941312*(x/10770288703062316941312)
      simpa only [h] using (Nat.mod_add_div x 10770288703062316941312).symm
  · rintro ⟨d,j,rfl⟩
    cases d
    · let c := 230951267109699580 + 657366253849018368*j
      change c%8=4 ∧ (c%657366253849018368=230951267109699580 ∨
        c%10770288703062316941312=2866390147235707879420)
      dsimp [c]
      exact ⟨by omega, Or.inl (by omega)⟩
    · let c := 2866390147235707879420 + 10770288703062316941312*j
      change c%8=4 ∧ (c%657366253849018368=230951267109699580 ∨
        c%10770288703062316941312=2866390147235707879420)
      dsimp [c]
      exact ⟨by omega, Or.inr (by omega)⟩

private theorem sameParent (d : Bool) (j : ℕ) : dp (eg d j) = ep d j := by
  cases d <;> norm_num [dp,eg,ep,TriplingDiscountPullback.parent,
    TriplingClockThirteenGateDiscount.gate,TriplingClockThirteenGateDiscount.parent] <;> omega

private theorem onPrice (W : ℕ → ℕ) (hw : TriplingRaisedWeightCompatible W)
    (x : ℕ) (hx : InE x) : testRank W x + 1 = dp x := by
  obtain ⟨d,j,rfl⟩ := (row_iff x).mp hx
  have hpos : 0 < eg d j := by
    cases d <;> norm_num [eg,TriplingClockThirteenGateDiscount.gate]
  have hwg : W (eg d j) = 1048576 * eg d j := (originalPrices hw d j).2.1
  have hsmall : 2*eg d j+7 ≤ W (eg d j) := by rw [hwg]; omega
  have he : discounted (eg d j) = true := hx
  have hr : testRank W (eg d j) = 2*eg d j+7 := by simp [testRank,he,min_eq_right hsmall]
  rw [hr]
  unfold dp TriplingDiscountPullback.parent
  omega

private theorem offPrice (W : ℕ → ℕ) (_ : TriplingRaisedWeightCompatible W)
    (x : ℕ) (hx : ¬InE x) : testRank W x = W x := by
  have hf : discounted x = false := by cases h : discounted x <;> simp_all [InE]
  simp [testRank,hf]

private theorem sourceLight (W : ℕ → ℕ) (hw : TriplingRaisedWeightCompatible W)
    (x : ℕ) (hx : InE x) : W (dp x) = dp x := by
  obtain ⟨d,j,rfl⟩ := (row_iff x).mp hx
  rw [sameParent]
  exact (originalPrices hw d j).1

private theorem sourceAdmitted (x : ℕ) (hx : InE x) : dp x % 9 = 1 := by
  obtain ⟨d,j,rfl⟩ := (row_iff x).mp hx
  rw [sameParent]
  cases d <;> norm_num [ep,TriplingClockThirteenGateDiscount.parent] <;> omega

private theorem sourceBridge {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) (hw : TriplingRaisedWeightCompatible W) (x : ℕ) (hx : InE x)
    (below : TriplingAgreementBelowWith W P (dp x)) :
    TriplingDiscountPullback.Gate P (dp x) ↔ TriplingDiscountPullback.Gate P x := by
  obtain ⟨d,j,rfl⟩ := (row_iff x).mp hx
  rw [sameParent] at below ⊢
  cases d
  · exact (TriplingClockThirteenChargedGate.triplingClockThirteenChargedGateTwentyFour
      hp hw j (ep false j) (eg false j) below rfl rfl).2
  · exact (TriplingClockThirteenChargedGate.triplingClockThirteenChargedGateThirtyEight
      hp hw j (ep true j) (eg true j) below rfl rfl).2

theorem revisedGate_of_original {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (d : Bool) (j : ℕ)
    (old : ∀ W : ℕ → ℕ, TriplingRaisedWeightCompatible W →
      TriplingAgreementBelowWith W P (dp (eg d j)) → TriplingDiscountPullback.Gate P (dp (eg d j))) :
    ∀ W : ℕ → ℕ, TriplingRaisedWeightCompatible W →
      TriplingAgreementBelowWith (testRank W) P (eg d j) → TriplingDiscountPullback.Gate P (eg d j) := by
  have he : InE (eg d j) := (row_iff _).mpr ⟨d,j,rfl⟩
  exact (TriplingDiscountPullback.localStep_iff (P:=P) InE testRank onPrice offPrice
    (fun W _ t => rank_le W t) sourceLight sourceAdmitted (sourceBridge hp) (eg d j) he).mp old

open TriplingClockThirteenDenseEarlierParents

private theorem gate_eq_discountGate (d : Bool) (j : ℕ) : gate d j = eg d j := by
  cases d <;> rfl

private theorem parent_eq_discountParent (c : ℕ) : parent c = dp c := rfl

/-- Once the orbit reaches the smaller gate, its associated parent is strictly
    cheaper in the original rank. Both its comparison and its own strict
    induction hypothesis follow from the original source budget. -/
theorem earlierParentAvailable {P : ℕ → Prop} {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (C : ℕ) (d : Bool) (j : ℕ) (hlt : gate d j < C)
    (below : TriplingAgreementBelowWith W P (parent C)) :
    let B' := parent (gate d j)
    W B' < W (parent C) ∧ (P B' ↔ P (9*B'-1)) ∧ TriplingAgreementBelowWith W P B' := by
  let B' := parent (gate d j)
  have eligible : InE (eg d j) := (row_iff _).mpr ⟨d,j,rfl⟩
  have light : W B' = B' := by
    change W (parent (gate d j)) = parent (gate d j)
    rw [gate_eq_discountGate, parent_eq_discountParent]
    exact sourceLight W hw _ eligible
  have adm : B' % 9 = 1 := by
    change parent (gate d j) % 9 = 1
    rw [gate_eq_discountGate, parent_eq_discountParent]
    exact sourceAdmitted _ eligible
  have pos : 0 < B' := by dsimp [B',parent]; omega
  have cheap : B' < parent C := by dsimp [B',parent]; omega
  have cost : W B' < W (parent C) := by
    rw [light]
    exact cheap.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))
  exact ⟨cost, below B' pos adm cost, fun x hp ha hx => below x hp ha (hx.trans cost)⟩

/-- The same hitting progression also buys agreement at the source gate
    under its discounted strict induction budget. -/
theorem denseEarlierRevisedGateAgreement (src dst : Bool) (a m minClock : ℕ) (hm : 0 < m) :
    ∃ L r step : ℕ, minClock ≤ L ∧ 0 < step ∧ (∃ p : ℕ, step = 2^p) ∧ ∀ k : ℕ, ∃ j' : ℕ,
      let c := gate src (a+m*(r+step*k))
      let c' := gate dst j'
      shortcutStep^[L] c = c' ∧ c < 3*c' ∧ c' < c ∧
      ∀ (P : ℕ → Prop) (W : ℕ → ℕ), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingRaisedWeightCompatible W → TriplingAgreementBelowWith (testRank W) P c →
        (P c ↔ P (9*c-1)) := by
  obtain ⟨L,r,step,hL,hs,hdyadic,rows⟩ := denseEarlierParentAgreement src dst a m minClock hm
  refine ⟨L,r,step,hL,hs,hdyadic,?_⟩
  intro k
  obtain ⟨j',hit,band,early,old⟩ := rows k
  refine ⟨j',hit,band,early,?_⟩
  intro P W hp hw below
  let u := a+m*(r+step*k)
  have old' : ∀ W' : ℕ → ℕ, TriplingRaisedWeightCompatible W' →
      TriplingAgreementBelowWith W' P (dp (eg src u)) →
      TriplingDiscountPullback.Gate P (dp (eg src u)) := by
    intro W' hw' hold
    have ho := old P W' hp hw'
    change TriplingAgreementBelowWith W' P (parent (gate src u)) →
      (P (parent (gate src u)) ↔ P (9*parent (gate src u)-1)) at ho
    rw [gate_eq_discountGate,parent_eq_discountParent] at ho
    exact ho hold
  change (P (gate src u) ↔ P (9*gate src u-1))
  change TriplingAgreementBelowWith (testRank W) P (gate src u) at below
  rw [gate_eq_discountGate] at below ⊢
  exact revisedGate_of_original hp src u old' W hw below

#print axioms earlierParentAvailable
#print axioms denseEarlierRevisedGateAgreement
end CollatzConjecture.TriplingClockThirteenDenseDiscountedParents

namespace CollatzConjecture.TriplingClockThirteenEarlierEGates
open TriplingClockThirteenChargedGate

private def base : Bool → EarlySignedAffine
  | false => ⟨461902534219399168, 1314732507698036736⟩
  | true => ⟨5732780294471415758848, 21540577406124633882624⟩

private def gate : Bool → EarlySignedAffine
  | false => ⟨230951267109699580, 657366253849018368⟩
  | true => ⟨2866390147235707879420, 10770288703062316941312⟩

private def liftRay (x : EarlySignedAffine) (u v : ℕ) : EarlySignedAffine :=
  ⟨x.seed+x.stride*u, x.stride*v⟩

private theorem lift_value (x : EarlySignedAffine) (u v k : ℕ) :
    (liftRay x u v).value k = x.value (u+v*k) := by
  simp only [liftRay, EarlySignedAffine.value, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private def Agree (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9*b-1)

private theorem chargedAt {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (u v k : ℕ)
    (below : TriplingAgreementBelowWith W P ((liftRay (base deep) u v).value k)) :
    (P (9*(liftRay (gate deep) u v).value k-1) ↔ P 1) ∧
    (Agree P ((liftRay (base deep) u v).value k) ↔
      Agree P ((liftRay (gate deep) u v).value k)) := by
  simp only [lift_value, Agree] at below ⊢
  cases deep with
  | false =>
    exact triplingClockThirteenChargedGateTwentyFour hp hw (u+v*k)
      ((base false).value (u+v*k)) ((gate false).value (u+v*k)) below rfl rfl
  | true =>
    exact triplingClockThirteenChargedGateThirtyEight hp hw (u+v*k)
      ((base true).value (u+v*k)) ((gate true).value (u+v*k)) below rfl rfl

private structure Row where
  src : Bool
  dst : Bool
  srcSeed : ℕ
  bits : ℕ
  dstSeed : ℕ
  dstStep : ℕ
  clock : ℕ

private def row (i : Fin 4) : Row := match i.val with
  | 0 => ⟨false,false,205109045352655300441911,79,81200113647450760055712,239299329230617529590083,79⟩
  | 1 => ⟨false,true,191573882568792536330123063,93,4629010709525257449246,239299329230617529590083,79⟩
  | 2 => ⟨true,false,101365762294549508014457179,87,749757321306845060472056490852,1144561273430837494885949696427,101⟩
  | _ => ⟨true,true,174272186954339988461942980955,101,78675147626690035414136206659,1144561273430837494885949696427,101⟩

private def srcB (r : Row) := liftRay (base r.src) r.srcSeed (2^r.bits)
private def srcC (r : Row) := liftRay (gate r.src) r.srcSeed (2^r.bits)
private def dstB (r : Row) := liftRay (base r.dst) r.dstSeed r.dstStep
private def dstC (r : Row) := liftRay (gate r.dst) r.dstSeed r.dstStep

private def Good (r : Row) : Prop :=
  0 < (dstB r).seed ∧ (dstB r).seed % 9 = 1 ∧ (dstB r).stride % 9 = 0 ∧
  (dstB r).seed < (srcB r).seed ∧ (dstB r).stride ≤ (srcB r).stride ∧
  TriplingAffineRoute.light ((dstB r).seed,(dstB r).stride) = true ∧
  earlySignedCheck (srcB r) (dstC r) 0 (r.clock,0) (srcC r) [] = true

private instance (r : Row) : Decidable (Good r) := by unfold Good; infer_instance
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem allRows : ∀ i : Fin 4, Good (row i) := by decide +kernel

private theorem transfer {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (r : Row) (checked : Good r) (k : ℕ)
    (below : TriplingAgreementBelowWith W P ((srcB r).value k)) :
    Agree P ((srcB r).value k) := by
  obtain ⟨hpos,hres,hdiv,hseed,hstride,hlight,hjoin⟩ := checked
  have less : (dstB r).value k < (srcB r).value k :=
    Nat.add_lt_add_of_lt_of_le hseed (Nat.mul_le_mul_right k hstride)
  have cheap : W ((dstB r).value k) ≤ (dstB r).value k :=
    TriplingAffineRoute.light_sound hw (c:=((dstB r).seed,(dstB r).stride)) hlight k
  have ranked : W ((dstB r).value k) < W ((srcB r).value k) :=
    cheap.trans_lt (less.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have pos : 0 < (dstB r).value k := hpos.trans_le (Nat.le_add_right _ _)
  have adm : (dstB r).value k % 9 = 1 := by
    change ((dstB r).seed + (dstB r).stride*k) % 9 = 1
    rw [Nat.add_mod, Nat.mul_mod, hres, hdiv]; simp
  have earlier : TriplingAgreementBelowWith W P ((dstB r).value k) := by
    intro a ha ha9 hcost
    exact below a ha ha9 (hcost.trans ranked)
  have parentAgree : Agree P ((dstB r).value k) := below _ pos adm ranked
  obtain ⟨highDst, bridgeDst⟩ := chargedAt hp hw r.dst r.dstSeed r.dstStep k earlier
  obtain ⟨highSrc, bridgeSrc⟩ := chargedAt hp hw r.src r.srcSeed (2^r.bits) k below
  have cg : Agree P ((dstC r).value k) := bridgeDst.mp parentAgree
  have link : P ((srcC r).value k) ↔ P ((dstC r).value k) :=
    earlySignedCheck_sound hp hw hjoin k le_rfl below
  have low : P ((srcC r).value k) ↔ P 1 := link.trans (cg.trans highDst)
  exact bridgeSrc.mpr (low.trans highSrc.symm)

def sourceParent (i : Fin 4) (k : ℕ) : ℕ :=
  (base (row i).src).value ((row i).srcSeed + 2^(row i).bits*k)

/-- Four original-budget returns through strictly earlier parents on the two gate rays. -/
theorem clockThirteenEarlierEGateAgreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i : Fin 4) (k : ℕ) (below : TriplingAgreementBelowWith W P (sourceParent i k)) :
    P (sourceParent i k) ↔ P (9*sourceParent i k-1) := by
  have form : (srcB (row i)).value k = sourceParent i k :=
    lift_value (base (row i).src) (row i).srcSeed (2^(row i).bits) k
  rw [← form] at below ⊢
  exact transfer hp hw (row i) (allRows i) k below

#print axioms clockThirteenEarlierEGateAgreement
end CollatzConjecture.TriplingClockThirteenEarlierEGates
