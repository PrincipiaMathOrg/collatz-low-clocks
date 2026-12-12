import Collatz.Community.Ledger.Row224HeightTenDonorCriterion
import Collatz.Community.Ledger.ExactGateIndependentCover
import Collatz.Community.Ledger.IndependentTypedFrontier

namespace CollatzConjecture.Row224SignedCycleDonor

open Function TriplingNineStackedThree EvenCoverActualParent
open private sourcePrice from Collatz.Community.Ledger.Row224Height10SingleGate
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

set_option exponentiation.threshold 1024
set_option maxRecDepth 20000

def period : ℕ := 9*2^123
def base : ℕ := 8*2^123-782316
def donorBase : ℕ := 24*2^121-582284

def parent (q : ℕ) : ℕ := base+period*q
def donor (q : ℕ) : ℕ := donorBase+(27*2^121)*q

def Hit (b : ℕ) : Prop := b%period=base

instance (b : ℕ) : Decidable (Hit b) := by unfold Hit; infer_instance

private theorem affineMeet {a b i j s t : ℕ}
    (meet : shortcutStep^[i] a=shortcutStep^[j] b)
    (slope : shortcutSlope i a*s=shortcutSlope j b*t) (q : ℕ) :
    shortcutStep^[i] (a+2^i*(s*q))=shortcutStep^[j] (b+2^j*(t*q)) := by
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow,meet,←Nat.mul_assoc,
    ←Nat.mul_assoc,slope]

theorem contacts (q : ℕ) :
    shortcutStep^[31] (parent q)=shortcutStep^[29] (donor q) ∧
    shortcutStep^[123] (9*parent q-1)=shortcutStep^[121] (9*donor q-1) := by
  have loB : parent q=base+2^31*((9*2^92)*q) := by unfold parent period; ring
  have loC : donor q=donorBase+2^29*((27*2^92)*q) := by unfold donor; ring
  have hiB : 9*parent q-1=(9*base-1)+2^123*(81*q) := by
    unfold parent period
    rw [Nat.mul_add,show 9*(9*2^123*q)=2^123*(81*q) by ring]
    have pos : 1≤9*base := by decide +kernel
    omega
  have hiC : 9*donor q-1=(9*donorBase-1)+2^121*(243*q) := by
    unfold donor
    rw [Nat.mul_add,show 9*(27*2^121*q)=2^121*(243*q) by ring]
    have pos : 1≤9*donorBase := by decide +kernel
    omega
  constructor
  · rw [loB,loC]
    exact affineMeet (by decide +kernel) (by decide +kernel) q
  · rw [hiB,hiC]
    exact affineMeet (by decide +kernel) (by decide +kernel) q

private theorem donor_form (q : ℕ) :
    donor q=244+288*(221537999297485978817301176713388740+
      249230249209671726169463823802564608*q) := by
  unfold donor donorBase
  norm_num [Nat.reducePow]
  omega

theorem donor_price (q : ℕ) : W (donor q)=81000*donor q := by
  let k := 221537999297485978817301176713388740+249230249209671726169463823802564608*q
  have low : ¬2^19∣56+72*k := by
    intro h
    obtain ⟨r,hr⟩:=h
    dsimp only [k] at hr
    omega
  have no39 : ¬2^39∣56+72*k := fun h => low ((by decide : (2:ℕ)^19∣2^39).trans h)
  have phase : k%12≠9 := by dsimp only [k]; omega
  rw [donor_form]
  change ThreeLow224RankWindow.W 1 (244+288*k)=81000*(244+288*k)
  rw [scaled224 1 k no39, low224 k low, residueRank_224, ite_eq_right phase]
  ring

private theorem price (q : ℕ) : W (donor q)<W (parent q) := by
  let t₀ := (base-69652)/73728
  have form : parent q=Row224Height10SingleGate.B (t₀+2^110*q) := by
    have hbase : base=69652+73728*t₀ := by decide +kernel
    unfold parent Row224Height10SingleGate.B
    rw [hbase]
    dsimp only [period]
    ring
  have floor : 81000*parent q≤W (parent q) := by rw [form]; exact sourcePrice _
  rw [donor_price]
  apply lt_of_lt_of_le _ floor
  unfold parent donor base donorBase period
  norm_num [Nat.reducePow]
  omega

/-- Pay the caller using one low row-224 donor on the entire residue class. -/
theorem pay {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (hit : Hit b) (below : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9*b-1) := by
  let q := b/period
  have form : b=parent q := by
    change b%period=base at hit
    simpa only [parent,q,hit] using (Nat.mod_add_div b period).symm
  rw [form] at below ⊢
  have along (j x : ℕ) : P x ↔ P (shortcutStep^[j] x) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  obtain ⟨lo,hi⟩ := contacts q
  have cpos : 0<donor q := by unfold donor donorBase; norm_num [Nat.reducePow]
  have cunit : donor q%9=1 := by rw [donor_form]; omega
  have bridge : P (donor q) ↔ P (9*donor q-1) := below _ cpos cunit (price q)
  have lc := along 29 (donor q)
  have up := along 123 (9*parent q-1)
  rw [←lo] at lc
  rw [hi] at up
  exact ((along 31 (parent q)).trans lc.symm).trans
    (bridge.trans ((along 121 (9*donor q-1)).trans up.symm))

theorem next_survivor_hit : Hit Row224HeightTenNextSurvivor.parent := by
  decide +kernel

#print axioms pay
#print axioms next_survivor_hit

end CollatzConjecture.Row224SignedCycleDonor

namespace CollatzConjecture.Row224HeightTenNextCofinal

open Function

set_option exponentiation.threshold 20000
set_option maxRecDepth 15000

def exponent (s : ℕ) := 810+13122*s
def parent (s : ℕ) := 2^(exponent s)-782316

private theorem full (s : ℕ) : parent s + 782316 = 2^(exponent s) := by
  apply Nat.sub_add_cancel
  exact (by decide : 782316 ≤ (2:ℕ)^810).trans
    (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega))


abbrev period : ℕ := 2^123*3^9

private theorem power_phase (s : ℕ) : (2:ℕ)^(exponent s)%period=2^810%period := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [show exponent (s+1)=exponent s+13122 by unfold exponent; omega,
      pow_add,Nat.mul_mod,ih]
    decide +kernel

/-- The cofinal parents preserve both the full ternary residue and all low
binary digits needed by the checked return menu. -/
theorem parent_congr (s : ℕ) : parent s ≡ parent 0 [MOD period] := by
  apply Nat.ModEq.add_right_cancel' 782316
  rw [full s,full 0]
  exact power_phase s

theorem cofinal (M : ℕ) : ∃ s, M<parent s := by
  refine ⟨M+782317, ?_⟩
  have h := Nat.lt_two_pow_self (n:=exponent (M+782317))
  have eqn := full (M+782317)
  unfold exponent at *
  omega

private def seed := (2:ℕ)^172-782316
private abbrev T := shortcutStep

private theorem lifts (s j : ℕ) (hj : j≤172) :
    ∃ m, parent s = seed+2^j*m ∧
      T^[j] (parent s)=T^[j] seed+shortcutSlope j seed*m ∧
      T^[j] (9*parent s-1)=T^[j] (9*seed-1)+9*shortcutSlope j (9*seed-1)*m := by
  let v := 2^(exponent s-172)-1
  have pos := Nat.two_pow_pos (exponent s-172)
  have e : 172+(exponent s-172)=exponent s := by unfold exponent; omega
  have form : parent s=seed+2^172*v := by
    have power : (2:ℕ)^172*(v+1)=2^(exponent s) := by
      rw [show v+1=2^(exponent s-172) by dsimp [v]; omega, ← pow_add, e]
    rw [Nat.mul_add, Nat.mul_one] at power
    have h := full s
    unfold seed
    omega
  let m := 2^(172-j)*v
  have f : parent s = seed+2^j*m := by
    dsimp only [m]; rw [←Nat.mul_assoc, ←pow_add, Nat.add_sub_of_le hj, form]
  refine ⟨m,f,?_,?_⟩
  · rw [f,shortcutIterate_add_pow]
  · have u : 9*parent s-1=(9*seed-1)+2^j*(9*m) := by
      rw [f, Nat.mul_add, show 9*(2^j*m)=2^j*(9*m) by ring]
      have p : 0<9*seed := by decide
      omega
    rw [u, shortcutIterate_add_pow]
    ring

private def prefixCheck (j : ℕ) : Bool :=
  let x := T^[j] seed
  let y := T^[j] (9*seed-1)
  let l := shortcutSlope j seed
  let r := 9*shortcutSlope j (9*seed-1)
  decide (2<y ∧ seed≤2^64*y ∧ 2^j≤2^64*r ∧
    ((x<y ∧ l≤r) ∨ (y<x ∧ r≤l)))

private theorem prefix_ok : (List.range 173).all prefixCheck = true := by decide +kernel

private theorem early (s j : ℕ) (hj : j≤172) :
    let b := parent s
    let y := T^[j] (9*b-1)
    2<y ∧ b≤2^64*y ∧ T^[j] b ≠ y := by
  obtain ⟨m,f,lo,hi⟩ := lifts s j hj
  obtain ⟨pos,base,slope,order⟩ := of_decide_eq_true
    (List.all_eq_true.mp prefix_ok j (List.mem_range.mpr (by omega)))
  dsimp only
  rw [lo,hi]
  refine ⟨by omega,?_,?_⟩
  · rw [f,Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add base (Nat.mul_le_mul_right m slope)
  · rcases order with ⟨x,h⟩ | ⟨x,h⟩
    · exact (Nat.add_lt_add_of_lt_of_le x (Nat.mul_le_mul_right m h)).ne
    · exact (Nat.add_lt_add_of_lt_of_le x (Nat.mul_le_mul_right m h)).ne'

private def centre (r : ℕ) : ℕ :=
  [61,91,136,68,34,17,25,37,55,82,41][r]?.getD 0

private def blockCheck (r : ℕ) : Bool :=
  let c := centre r
  decide (2 < c ∧ c < 243 ∧
    T^[11] (2048-c) = 2187-c ∧ shortcutSlope 11 (2048-c) = 2187 ∧
    T^[161+r] seed + 1 = 2^(172-(161+r))*shortcutSlope (161+r) seed ∧
    T^[161+r] (9*seed-1) + c =
      2^(172-(161+r))*(9*shortcutSlope (161+r) (9*seed-1)) ∧
    243 ∣ shortcutSlope (161+r) seed ∧
    243 ∣ 9*shortcutSlope (161+r) (9*seed-1))

private theorem checked : (List.range 11).all blockCheck = true := by decide +kernel

private theorem shiftBlock (c m a : ℕ) (hc : c < 243) (hm : 0 < m)
    (eq : T^[11] (2048-c) = a-c) (sl : shortcutSlope 11 (2048-c)=a)
    (ca : c≤a) : T^[11] (2048*m-c)=a*m-c := by
  have f : 2048*m-c = (2048-c)+2^11*(m-1) := by
    norm_num
    omega
  rw [f, shortcutIterate_add_pow, eq, sl]
  have q : a*m=a*(m-1)+a := by
    conv_lhs => rw [show m=m-1+1 by omega, Nat.mul_add, Nat.mul_one]
  omega

private theorem clockForm (s r n : ℕ) (hr : r<11)
    (fit : 161+r+11*n ≤ exponent s) :
    let j := 161+r+11*n
    ∃ L U : ℕ, 0<L ∧ 0<U ∧ 243∣L ∧ 243∣U ∧
      T^[j] (parent s) = 2^(exponent s-j)*L-1 ∧
      T^[j] (9*parent s-1) = 2^(exponent s-j)*U-centre r ∧
      T^[161+r] (9*parent s-1) ≤ T^[j] (9*parent s-1) := by
  obtain ⟨cpos,clim,bstep,bsl,lbase,ubase,lmod,umod⟩ := of_decide_eq_true
    (List.all_eq_true.mp checked r (List.mem_range.mpr hr))
  induction n with
  | zero =>
    dsimp only [Nat.mul_zero,Nat.add_zero]
    obtain ⟨m,f,lo,hi⟩ := lifts s (161+r) (by omega)
    let L := shortcutSlope (161+r) seed
    let U := 9*shortcutSlope (161+r) (9*seed-1)
    have lp : 0<L := by
      change 0 < shortcutSlope (161+r) seed
      have p : 0<T^[161+r] seed+1 := by omega
      rw [lbase] at p
      exact Nat.pos_of_mul_pos_left p
    have up : 0<U := by
      change 0 < 9*shortcutSlope (161+r) (9*seed-1)
      have p : 0<T^[161+r] (9*seed-1)+centre r := by omega
      rw [ubase] at p
      exact Nat.pos_of_mul_pos_left p
    have powEq : 2^(exponent s-(161+r)) = 2^(172-(161+r))+m := by
      have fullS := full s
      have he : (161+r)+(exponent s-(161+r))=exponent s := by omega
      have pe : (2:ℕ)^(161+r)*2^(exponent s-(161+r))=2^(exponent s) := by
        rw [←pow_add,he]
      rw [f, show seed+2^(161+r)*m+782316 =
          2^(161+r)*(2^(172-(161+r))+m) by
        rw [Nat.mul_add, ←pow_add, Nat.add_sub_of_le (by omega : 161+r≤172)]
        unfold seed
        have h : 782316≤(2:ℕ)^172 := by decide
        omega,
        ←pe] at fullS
      exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) fullS).symm
    refine ⟨L,U,lp,up,lmod,umod,?_,?_,le_rfl⟩
    · rw [lo,powEq,Nat.add_mul]
      change T^[161+r] seed + L*m = 2^(172-(161+r))*L + m*L - 1
      rw [Nat.mul_comm L m]
      change T^[161+r] seed+1=2^(172-(161+r))*L at lbase
      omega
    · rw [hi,powEq,Nat.add_mul]
      change T^[161+r] (9*seed-1) + U*m = 2^(172-(161+r))*U + m*U - centre r
      rw [Nat.mul_comm U m]
      change T^[161+r] (9*seed-1)+centre r=2^(172-(161+r))*U at ubase
      omega
  | succ n ih =>
    let j := 161+r+11*n
    have jump : 161+r+11*(n+1)=11+j := by dsimp [j]; omega
    have room : 11+j ≤ exponent s := by omega
    obtain ⟨L,U,lp,up,lmod,umod,l,u,grow⟩ := ih (by omega)
    change T^[j] (parent s) = 2^(exponent s-j)*L-1 at l
    change T^[j] (9*parent s-1) = 2^(exponent s-j)*U-centre r at u
    let p := 2^(exponent s-(11+j))
    have hp : 0<p := Nat.two_pow_pos _
    have powEq : 2^(exponent s-j)=2048*p := by
      change 2^(exponent s-j)=2^11*2^(exponent s-(11+j))
      rw [←pow_add, show 11+(exponent s-(11+j))=exponent s-j by omega]
    have ll : T^[11+j] (parent s) = 177147*(p*L)-1 := by
      rw [iterate_add_apply,l,powEq,Nat.mul_assoc]
      exact shiftBlock 1 (p*L) 177147 (by decide) (Nat.mul_pos hp lp)
        (by decide +kernel) (by decide +kernel) (by decide)
    have uu : T^[11+j] (9*parent s-1) = 2187*(p*U)-centre r := by
      rw [iterate_add_apply,u,powEq,Nat.mul_assoc]
      exact shiftBlock (centre r) (p*U) 2187 clim (Nat.mul_pos hp up)
        bstep bsl (by omega)
    dsimp only
    rw [jump]
    refine ⟨177147*L,2187*U,by omega,by omega,?_,?_,?_,?_,?_⟩
    · exact dvd_mul_of_dvd_right lmod _
    · exact dvd_mul_of_dvd_right umod _
    · rw [ll]; change 177147*(p*L)-1=p*(177147*L)-1; ring_nf
    · rw [uu]; change 2187*(p*U)-centre r=p*(2187*U)-centre r; ring_nf
    · refine grow.trans ?_
      rw [u,uu,powEq,Nat.mul_assoc]
      exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by decide)) _

theorem bounds (s j : ℕ) (hj : j ≤ max 768 (parent s).log2) :
    let b := parent s
    let y := shortcutStep^[j] (9*b-1)
    2<y ∧ b≤2^64*y ∧ shortcutStep^[j] b ≠ y := by
  by_cases small : j≤172
  · exact early s j small
  have pos : 0<parent s := by
    have bal := full s
    have size : (2:ℕ)^810 ≤ 2^(exponent s) :=
      Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)
    have init : 782316 < (2:ℕ)^810 := by decide +kernel
    omega
  have log : (parent s).log2<exponent s := (Nat.log2_lt pos.ne').mpr (by have h:=full s; omega)
  have cap : j ≤ exponent s := hj.trans (max_le (by unfold exponent; omega) log.le)
  let r := (j-161)%11
  let n := (j-161)/11
  have hr : r<11 := Nat.mod_lt _ (by decide)
  have jf : j=161+r+11*n := by
    have h := Nat.mod_add_div (j-161) 11
    dsimp [r,n]
    omega
  obtain ⟨L,U,lp,up,lmod,umod,l,u,grow⟩ := clockForm s r n hr (by omega)
  rw [←jf] at l u grow
  obtain ⟨yp,old,_⟩ := early s (161+r) (by omega)
  obtain ⟨cpos,clim,_,_,_,_,_,_⟩ := of_decide_eq_true
    (List.all_eq_true.mp checked r (List.mem_range.mpr hr))
  refine ⟨yp.trans_le grow,old.trans (Nat.mul_le_mul_left _ grow),fun eq => ?_⟩

  rw [l,u] at eq
  obtain ⟨a,ha⟩ := lmod
  obtain ⟨b,hb⟩ := umod
  rw [ha,hb,show 2^(exponent s-j)*(243*a)=243*(2^(exponent s-j)*a) by ring,
    show 2^(exponent s-j)*(243*b)=243*(2^(exponent s-j)*b) by ring] at eq
  have ax : 0<2^(exponent s-j)*a := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have bx : 0<2^(exponent s-j)*b := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  omega

theorem signed_donor_phase (s : ℕ) :
    parent s % (9*2^123)=8*2^123-782316 :=
  Eq.trans ((parent_congr s).of_dvd (by decide +kernel : (9*2^123:ℕ)∣period))
    (by decide +kernel)

theorem affine_donor_phase (s : ℕ) :
    ∃ t, parent s=69652+73728*t ∧ t%(27*2^15)=735448 := by
  let t:=parent s/73728
  let t₀:=parent 0/73728
  have raw : parent s%73728=69652 :=
    Eq.trans ((parent_congr s).of_dvd (by decide +kernel : (73728:ℕ)∣period))
      (by decide +kernel)
  have bs : parent s=69652+73728*t := by
    simpa only [t,raw] using (Nat.mod_add_div (parent s) 73728).symm
  have b₀ : parent 0=69652+73728*t₀ := by decide +kernel
  have congr := (parent_congr s).of_dvd
    (by decide +kernel : (73728*(27*2^15):ℕ)∣period)
  rw [bs,b₀] at congr
  have hs := Nat.ModEq.mul_left_cancel' (by decide : (73728:ℕ)≠0)
    (Nat.ModEq.add_left_cancel' 69652 congr)
  exact ⟨t,bs,Eq.trans hs (by decide +kernel)⟩

#print axioms signed_donor_phase
#print axioms affine_donor_phase
#print axioms bounds
end CollatzConjecture.Row224HeightTenNextCofinal

namespace CollatzConjecture.Row224HeightTenNextCofinal

open Function TriplingNineStackedThree EvenCoverActualParent
open ExactEvenGateCriterion (accepts)
open ExactEvenGatePrice (rate last)
open Row224LowerTwoRun (Test)
open Row224HeightTenExactResidual (SingleGate
  not_exact_of_floor)
open Row224HeightTenCriterion (Extra)
open Row224HeightTenNextSurvivor (coordinates phases)
local notation "priorParent" => Row224HeightTenNextSurvivor.parent
local notation "priorIndex" => Row224HeightTenNextSurvivor.index
local notation "priorParameter" => Row224HeightTenNextSurvivor.parameter
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

set_option exponentiation.threshold 1024
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

/-- Every member of the signed family survives the four-route criterion
at every dyadic depth. -/
theorem progression_gain (s : ℕ) :
    ∃ k t, Row224HeightTenNextCofinal.parent s=244+288*k ∧
      k=241+256*t ∧ t%27=22 ∧
      2^10 ∣ 56+72*k ∧ ¬2^11 ∣ 56+72*k ∧ ¬2^19 ∣ 56+72*k ∧
      accepts (244+288*k)=false ∧ SeparateWalletCriterion.passes (244+288*k)=false ∧
      ¬Test (244+288*k) ∧ SingleGate k=false ∧ (∀ d, ¬Extra d k) ∧
      ¬Row224HeightTenSurvivorDonor.Selected k := by
  let B := Row224HeightTenNextCofinal.parent s
  have base : Row224HeightTenNextCofinal.parent 0=priorParent := by decide +kernel
  have all : B ≡ priorParent [MOD 2^123*3^9] := by
    simpa only [base,B,Row224HeightTenNextCofinal.period]
      using Row224HeightTenNextCofinal.parent_congr s
  obtain ⟨b₀, t₀, _⟩ := coordinates
  have t₀mod := phases.1
  have raw : B%73728=69652 :=
    Eq.trans (all.of_dvd (by decide : (73728:ℕ)∣2^123*3^9))
      (by decide +kernel : priorParent%73728=69652)
  let t := B/73728
  have bform : B=69652+73728*t := by
    simpa only [t,raw] using (Nat.mod_add_div B 73728).symm
  let k := 241+256*t
  have form : B=244+288*k := by dsimp [k]; omega
  have tc := all.of_dvd (by decide : (73728*2187:ℕ)∣2^123*3^9)
  rw [bform,t₀] at tc
  have teq : t%2187=priorParameter%2187 :=
    Nat.ModEq.mul_left_cancel' (by decide : (73728:ℕ)≠0)
      (Nat.ModEq.add_left_cancel' 69652 tc)
  have tres : t%2187=1075 := teq.trans t₀mod
  have t27 : t%27=22 := by omega
  have t9 : t%9=4 := by omega
  have kc := all.of_dvd (by decide : (288*67108864:ℕ)∣2^123*3^9)
  rw [form,b₀] at kc
  have kphase : k ≡ priorIndex [MOD 67108864] :=
    Nat.ModEq.mul_left_cancel' (by decide : (288:ℕ)≠0) (Nat.ModEq.add_left_cancel' 244 kc)
  have k₁ : k%1048576≠426481 := by
    have h := kphase.of_dvd (by decide : (1048576:ℕ)∣67108864)
    exact fun e => (by decide +kernel : priorIndex%1048576≠426481) (Eq.trans h.symm e)
  have k₂ : k%16777216≠15733489 := by
    have h := kphase.of_dvd (by decide : (16777216:ℕ)∣67108864)
    exact fun e => (by decide +kernel : priorIndex%16777216≠15733489) (Eq.trans h.symm e)
  have newDonor : ¬Row224HeightTenSurvivorDonor.Selected k := by
    intro selected
    exact (by decide +kernel : priorIndex%67108864≠7456497)
      (Eq.trans kphase.symm selected)
  have k₃ : k%2304≠497 := by dsimp [k]; omega
  have phase12 : k%12=5 := by dsimp [k]; omega
  have calcHeight : 56+72*k=2^10*(17+18*t) := by dsimp [k]; omega
  have height : 2^10∣56+72*k := ⟨_,calcHeight⟩
  have exactHeight : ¬2^11∣56+72*k := by rw [calcHeight]; omega
  have lo : ¬2^19∣56+72*k := fun h => exactHeight ((by decide : (2:ℕ)^11∣2^19).trans h)
  have no39 : ¬2^39∣56+72*k := fun h => lo ((by decide : (2:ℕ)^19∣2^39).trans h)
  have rankForm : W B=81000*B := by
    rw [form]
    change ThreeLow224RankWindow.W 1 (244+288*k)=_
    rw [scaled224 1 k no39,low224 k lo,residueRank_224,
      ite_eq_right (by omega : k%12≠9),Nat.mul_one,←Nat.mul_assoc]
  have nc : ∀ j ≤ max 768 B.log2, EvenCoverParentDensity.contact B j=false := by
    intro j hj
    obtain ⟨above, _, different⟩ := Row224HeightTenNextCofinal.bounds s j hj
    unfold EvenCoverParentDensity.contact
    rw [decide_eq_false_iff_not]
    exact fun h => h.elim different (fun h => h.elim
      (fun e => (Nat.not_lt_of_ge e.2.le) above)
      (fun e => (Nat.not_lt_of_ge (e.2.le.trans (by decide))) above))
  have floor : ∀ j ≤ max 768 B.log2, W B≤rate*last (shortcutStep^[j] (9*B-1)) := by
    intro j hj
    let y := shortcutStep^[j] (9*B-1)
    obtain ⟨above, bound, _⟩ := Row224HeightTenNextCofinal.bounds s j hj
    change 2<y at above
    have endpoint : y≤last y := by unfold last; omega
    rw [rankForm]
    calc
      81000*B ≤ 81000*(2^64*y) := Nat.mul_le_mul_left _ bound
      _ = (81000*2^64)*y := by rw [Nat.mul_assoc]
      _ ≤ rate*y := Nat.mul_le_mul_right _ (by decide +kernel)
      _ ≤ rate*last y := Nat.mul_le_mul_left _ endpoint
  have bot : Bottom B := by rw [form]; exact Or.inl (by omega)
  obtain ⟨miss,sepMiss⟩ := not_exact_of_floor bot nc floor
  have rejectDonor : ¬Test B := by
    intro hit
    have bad := Row224InverseTerminal.test_phase hit.1
    have phase := all.of_dvd (by decide : (729:ℕ)∣2^123*3^9)
    exact (by decide +kernel : priorParent%729≠514) (Eq.trans phase.symm bad)
  have noSingle : SingleGate k=false := by
    cases h : SingleGate k
    · rfl
    · exfalso
      unfold SingleGate at h
      split at h
      · obtain ⟨p, _, yes⟩ := List.any_eq_true.mp h
        have addr := of_decide_eq_true yes
        have ratio : (k-241)/256=t := by dsimp [k]; omega
        rw [ratio] at addr
        have red := Nat.mod_mod_of_dvd t (dvd_mul_right 9 (2^p.1))
        rw [addr,t9] at red
        omega
      · exact Bool.noConfusion h
  have noTernary : ¬Row224HeightTenTernaryWallet.SelectedIndex k := by
    rintro ⟨_, selected⟩
    have ratio : k/256=t := by dsimp [k]; omega
    rw [ratio,← Row224HeightTenTernaryWallet.selected_period t,tres] at selected
    exact (by decide +kernel : ¬Row224HeightTenTernaryWallet.Selected 1075) selected
  have noExtra (d : ℕ) : ¬Extra d k := by
    rintro (ternary | returns | dyadic)
    · exact noTernary ternary
    · exact returns.elim k₁ k₂
    · exact k₃ dyadic.1
  rw [form] at miss sepMiss rejectDonor
  exact ⟨k,t,form,rfl,t27,height,exactHeight,lo,miss,sepMiss,rejectDonor,noSingle,noExtra,newDonor⟩

end CollatzConjecture.Row224HeightTenNextCofinal

namespace CollatzConjecture.Row224LearnedIndependentCriterion
open Function Finset TriplingNineStackedThree
open EvenCoverActualParent (W)
open ExactEvenGateCriterion (accepts)
open MixedThreeHelperRank (R Discount Bundle)
open Row224LowerTwoRun (Test)
open Row224HeightTenExactResidual (SingleGate)
open Row224HeightTenCriterion (Extra)
open Row224HeightTenSurvivorDonor (Selected)
open IndependentParentFrontier (Q)
open private Paid314 dom helper_row from Collatz.Community.Ledger.MixedHeightThreeRank

def MeetAt (cutoff B : ℕ) : Prop :=
  ∃ i ≤ cutoff, ∃ j ≤ cutoff, shortcutStep^[i] B = shortcutStep^[j] (9*B-1)

theorem meet_paid {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {cutoff B : ℕ} (meet : MeetAt cutoff B) : Q P B := by
  have along (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  obtain ⟨i, _, j, _, equal⟩ := meet
  refine (along i B).trans ?_
  rw [equal]
  exact (along j (9*B-1)).symm

def Known (d k : ℕ) : Prop :=
  Test (244+288*k) ∨ SingleGate k=true ∨ Extra d k ∨ Selected k

theorem known_paid {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {d k : ℕ} (live : ¬2^19 ∣ 56+72*k) (hit : Known d k) (below : TriplingAgreementBelowWith W P (244+288*k)) :
    Q P (244+288*k) := by
  rcases hit with old | single | extra | fourth
  · exact Row224LowerTwoRun.pay_test live old hp below
  · exact Row224HeightTenExactResidual.single_gate_pay hp single below
  · rcases extra with ternary | recurrent | dyadic
    · exact Row224HeightTenTernaryWallet.callback_index hp k ternary below
    · exact Row224HeightTenRecurrence.callback_W1 hp k recurrent below
    · exact Row224Height10Adjacent.dyadic_paid hp d k dyadic below
  · exact Row224HeightTenSurvivorDonor.callback_index hp k fourth below

abbrev frontier := IndependentParentFrontier.frontier SingleBottomPrice.frontier

def Obligation (P : ℕ → Prop) (B : ℕ) : Prop :=
  (Discount B → Q P B) ∧ (¬Discount B → ∀ x ∈ frontier B, Q P x)

def Row224Open (depth cutoff : ℕ) (hit : ℕ → Prop) (k : ℕ) : Prop :=
  let B := 244+288*k
  (¬2^19 ∣ 56+72*k) ∧ ¬accepts B ∧ ¬HeightThreeTernaryTrade.Bought B ∧
    ¬Bundle B ∧ ¬Known depth k ∧ ¬MeetAt cutoff B ∧ ¬hit B

def Remaining (depth cutoff : ℕ) (hit : ℕ → Prop) (P : ℕ → Prop) : Prop :=
  (∀ k, Row224Open depth cutoff hit k →
    TriplingAgreementBelowWith R P (244+288*k) → Obligation P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith R P (91+144*i) → Obligation P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith R P (82+288*h) → Obligation P (82+288*h))

private theorem unchanged224 (k : ℕ) : ¬Discount (244+288*k) := by
  rintro ⟨⟨t,i,_,splitGate⟩,_⟩
  have flags := helper_row _ _ (dom t i).1 (dom t i).2
  rcases splitGate with h | h | h
  · have h' := flags.1
    rw [←h] at h'
    omega
  · have h' := flags.2.1
    rw [←h] at h'
    omega
  · have h' := flags.2.2
    rw [←h] at h'
    omega

theorem criterion (depth cutoff : ℕ) (hit : ℕ → Prop) {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (pay : ∀ k, hit (244+288*k) → TriplingAgreementBelowWith W P (244+288*k) →
      Q P (244+288*k)) :
    (∀ n, 0<n → n%9=1 → Q P n) ↔ Remaining depth cutoff hit P := by
  let receipts := IndependentTypedFrontier.receipts
  constructor
  · intro all
    have each {B : ℕ} (bot : Bottom B) (pos : 0 < B) (unit : B%9=1)
        (below : TriplingAgreementBelowWith R P B) : Obligation P B :=
      ⟨fun _ => all B pos unit, fun unchanged =>
        (IndependentParentFrontier.criterion receipts hp).mp all B bot
          (MixedThreeHelperRank.below_at_unchanged unchanged below)⟩
    exact ⟨fun _ _ => each (Or.inl (by omega)) (by omega) (by omega),
      fun _ _ _ => each (Or.inr (Or.inl (by omega))) (by omega) (by omega),
      fun _ _ _ => each (Or.inr (Or.inr (by omega))) (by omega) (by omega)⟩
  rintro ⟨p224,p303,p314⟩
  apply (MixedThreeHelperRank.criterion hp).mpr
  have discharge {B : ℕ} (bot : Bottom B)
      (next : ¬accepts B → TriplingAgreementBelowWith R P B → Obligation P B)
      (below : TriplingAgreementBelowWith R P B) : Q P B := by
    by_cases yes : accepts B=true
    · exact ExactGateTypedCriterion.paid hp bot yes below
    have rest := next yes below
    by_cases disc : Discount B
    · exact rest.1 disc
    exact IndependentParentFrontier.bottom receipts hp bot
      (MixedThreeHelperRank.below_at_unchanged disc below) (rest.2 disc)
  refine ⟨?_, fun i h _ => discharge (Or.inr (Or.inl (by omega))) (p303 i h),
    fun h g _ => discharge (Or.inr (Or.inr (by omega))) (p314 h g)⟩
  intro k h _ tb mix below
  have wallet := MixedThreeHelperRank.below_at_unchanged (unchanged224 k) below
  by_cases learned : hit (244+288*k)
  · exact pay k learned wallet
  by_cases known : Known depth k
  · exact known_paid hp h known wallet
  by_cases meet : MeetAt cutoff (244+288*k)
  · exact meet_paid hp meet
  exact discharge (Or.inl (by omega))
    (fun no => p224 k ⟨h,no,tb,mix,known,meet,learned⟩) below

theorem collatz_iff_remaining (depth cutoff : ℕ) (hit : ℕ → Prop)
    (pay : ∀ k, hit (244+288*k) → TriplingAgreementBelowWith W ReachesOne (244+288*k) →
      Q ReachesOne (244+288*k)) :
    (∀ n, 0<n → ReachesOne n) ↔ Remaining depth cutoff hit ReachesOne := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  constructor
  · intro global
    apply (criterion depth cutoff hit inv pay).mp
    intro n pos _
    exact iff_of_true (global n pos) (global (9*n-1) (by omega))
  · intro remaining n pos
    have agree := (criterion depth cutoff hit inv pay).mpr remaining
    exact TriplingNineStackedThree.collatz_of
      (fun b hb unit _ _ _ => agree b hb unit) n pos

theorem row224Open_antitone {depth cutoff : ℕ} {hit₁ hit₂ : ℕ → Prop}
    (extend : ∀ B, hit₁ B → hit₂ B) {k : ℕ} :
    Row224Open depth cutoff hit₂ k → Row224Open depth cutoff hit₁ k := by
  rintro ⟨a,b,c,d,e,f,g⟩
  exact ⟨a,b,c,d,e,f,fun marked => g (extend _ marked)⟩

/-- The learned predicate removes exactly its hits from the prior root guards. -/
theorem row224Open_iff {depth cutoff : ℕ} {hit : ℕ → Prop} {k : ℕ} :
    Row224Open depth cutoff hit k ↔
      Row224Open depth cutoff (fun _ => False) k ∧ ¬hit (244+288*k) := by
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩
    exact ⟨⟨a,b,c,d,e,f,id⟩,g⟩
  · rintro ⟨⟨a,b,c,d,e,f,_⟩,g⟩
    exact ⟨a,b,c,d,e,f,g⟩

theorem removed_of_open_hit {depth cutoff : ℕ} {hit : ℕ → Prop} {k : ℕ}
    (old : Row224Open depth cutoff (fun _ => False) k) (learned : hit (244+288*k)) :
    Row224Open depth cutoff (fun _ => False) k ∧ ¬Row224Open depth cutoff hit k :=
  ⟨old,fun now => (row224Open_iff.mp now).2 learned⟩

#print axioms criterion
#print axioms collatz_iff_remaining
end CollatzConjecture.Row224LearnedIndependentCriterion
