import Collatz.Community.Ledger.WalletFloorOriginal
import Collatz.Community.Ledger.WalletGlobalFloorCore
namespace CollatzConjecture.WalletEveryShellCore
open WalletGlobalFloorFamily (B U buyer)
open WalletLadderWords (up)
open WalletPortPumpWords (run run_path)
open WalletPositiveFareFloor (Path)
open WalletPortWordAssembly (append odd_run)
open WalletChartSignedReplay (shifted)
open WalletChartNaturalPorts (forward)
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

def D (m w:ℕ):ℕ:=2^(76+m)*w-123993294
def K:ℕ:=WalletGlobalFloorThresholds.numerator .marked
theorem physical (m w:ℕ) (pw:0<w):0<D m w ∧ D m w+123993294=2^(76+m)*w:=by
  have lt:123993294<2^(76+m)*w:=by
    calc
      _<2^76:=by decide +kernel
      _≤2^(76+m):=by gcongr;omega
      _≤_:=Nat.le_mul_of_pos_right _ pw
  exact ⟨Nat.sub_pos_of_lt lt,Nat.sub_add_cancel lt.le⟩

private theorem first {j h:ℕ} {a:ℤ} (eq:run j a=(0,h)) (v:ℤ) (m:ℕ):
    Path (j+m) (h+m) (a+2^(j+m)*v) (3^(h+m)*v):=by
  have base:=run_path j a;rw [eq] at base
  have lift:=shifted base (2^m*v)
  have add:=odd_run m (3^h*v)
  simp only [zero_add] at lift
  rw [show 3^h*(2^m*v)=2^m*(3^h*v) by ring] at lift
  convert append lift add using 1 <;> ring

private theorem middleLo (X Z:ℤ) (eq:X+43=128*Z):Path 7 1 X (3*Z):=by
  have base:=run_path 7 85
  rw [show run 7 85=(3,1) by decide +kernel] at base
  have h:=shifted base (Z-1)
  convert h using 1 <;> norm_num <;> omega

private theorem middleHi (X Z:ℤ) (eq:27*X+43=128*Z):Path 7 5 X (9*Z):=by
  have ex:128∣X-79:=by omega
  obtain ⟨b,hb⟩:=ex
  have base:=run_path 7 79
  rw [show run 7 79=(153,5) by decide +kernel] at base
  have h:=shifted base b
  convert h using 1 <;> norm_num <;> omega

theorem paths {t m w u h:ℕ} (pw:0<w) (reg:U h=3^t*u)
    (address:3^(34+m)*w+43=2^(7+t)*u):
    shortcutStep^[93+m+t] (D m w)=shortcutStep^[5] (B h) ∧
    shortcutStep^[93+m+t] (up (D m w))=shortcutStep^[5] (up (B h)):=by
  have dx:(D m w:ℤ)+123993294=2^(76+m)*(w:ℤ):=by exact_mod_cast (physical m w pw).2
  have uc:(U h:ℤ)=3^t*(u:ℤ):=by exact_mod_cast reg
  have adr:(3:ℤ)^(34+m)*w+43=2^(7+t)*(u:ℤ):=by exact_mod_cast address
  let Z:ℤ:=2^t*(u:ℤ)
  have l:=first (j:=76) (h:=34) (a:=1-123993294) (by decide +kernel) (v:=(w:ℤ)) m
  have r:=first (j:=76) (h:=29) (a:=-9*123993294) (by decide +kernel) (v:=9*(w:ℤ)) m
  have mid: (3:ℤ)^(34+m)*w+43=128*Z:=by dsimp [Z];linear_combination adr
  have mhi:27*((3:ℤ)^(29+m)*(9*w))+43=128*Z:=by
    convert mid using 1;ring
  have L:=append l (middleLo _ Z mid)
  have H:=append r (middleHi _ Z mhi)
  have low:=odd_run t (3*(u:ℤ))
  have high:=odd_run t (9*(u:ℤ))
  rw [show 2^t*(3*(u:ℤ))=3*Z by dsimp [Z];ring] at low
  rw [show 2^t*(9*(u:ℤ))=9*Z by dsimp [Z];ring] at high
  have L2:=append L low
  have H2:=append H high
  have lp:=run_path 10 873;rw [show run 10 873=(72,4) by decide +kernel] at lp
  have hp:=run_path 10 2619;rw [show run 10 2619=(624,5) by decide +kernel] at hp
  have dl:=shifted lp (3*(h:ℤ))
  have dh:=shifted hp (9*(h:ℤ))
  have lin:(U h:ℤ)=291+1024*(h:ℤ):=by unfold U;push_cast;ring
  rw [show 873+2^10*(3*(h:ℤ))=3^t*(3*u) by linear_combination 3*uc-3*lin] at dl
  rw [show 2619+2^10*(9*(h:ℤ))=3^t*(9*u) by linear_combination 9*uc-9*lin] at dh
  have lf:=append L2 dl
  have hf:=append H2 dh
  have dp:0<D m w:=(physical _ _ pw).1
  rw [show (1-(123993294:ℤ))+2^(76+m)*w=(D m w:ℤ)+1 by omega] at lf
  rw [show (-9*(123993294:ℤ))+2^(76+m)*(9*w)=(up (D m w):ℤ)+1 by
    unfold up;rw [Nat.cast_sub (by omega:1≤9*D m w)];push_cast;linear_combination -9*dx] at hf
  have a:=forward lf;have b:=forward hf
  rw [show 76+m+7+t+10=93+m+t by omega] at a b
  change (72:ℤ)+81*(3*h)=(shortcutStep^[93+m+t] (D m w):ℕ)+1 at a
  change (624:ℤ)+243*(9*h)=(shortcutStep^[93+m+t] (up (D m w)):ℕ)+1 at b
  obtain ⟨bl,bh⟩:=buyer h
  rw [bl,bh]; constructor <;> omega

theorem ratio {t m w u h:ℕ} (pw:0<w) (reg:U h=3^t*u)
    (address:3^(34+m)*w+43=2^(7+t)*u):
    3^(36+(m+t))*D m w<2^(88+(m+t))*B h:=by
  have fee:9*U h<32*B h:=by unfold U B;omega
  calc
    _=9*3^t*(3^(34+m)*D m w):=by ring
    _≤9*3^t*(3^(34+m)*(D m w+123993294)):=by gcongr;omega
    _=9*3^t*2^(76+m)*(3^(34+m)*w):=by rw [(physical _ _ pw).2];ring
    _<9*3^t*2^(76+m)*(2^(7+t)*u):=Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _=2^(83+(m+t))*(9*U h):=by rw [reg];ring
    _<2^(83+(m+t))*(32*B h):=Nat.mul_lt_mul_of_pos_left fee (by positivity)
    _=_:=by ring

theorem cheaper {t m w u h:ℕ} (pw:0<w) (reg:U h=3^t*u)
    (address:3^(34+m)*w+43=2^(7+t)*u) (enoughDigits : 616 ≤ m+t):K*D m w<B h:=by
  obtain ⟨e,he⟩:=Nat.exists_eq_add_of_le enoughDigits
  have base:K*2^(88+616)≤3^(36+616):=by decide +kernel
  have lim:K*2^(88+(m+t))≤3^(36+(m+t)):=by
    rw [he,←Nat.add_assoc,←Nat.add_assoc,pow_add (2:ℕ) (88+616),pow_add (3:ℕ) (36+616),←Nat.mul_assoc]
    exact Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide) _)
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(36+(m+t)))
  calc
    _=K*(3^(36+(m+t))*D m w):=by ring
    _<K*(2^(88+(m+t))*B h):=Nat.mul_lt_mul_of_pos_left (ratio pw reg address) (by decide)
    _=(K*2^(88+(m+t)))*B h:=by ring
    _≤_:=Nat.mul_le_mul_right _ lim
#print axioms paths
#print axioms ratio
#print axioms cheaper
end CollatzConjecture.WalletEveryShellCore

namespace CollatzConjecture.WalletEveryShellClass
open WalletGlobalFloorFamily (B U)
open WalletEveryShellCore (D)
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
def a:ℕ:=9249245365042
def S:ℕ:=15045919506432
private theorem affine {c m:ℕ} (cop:c.Coprime m) (a b:ℕ) (pos:0<c*m):∃x,a+c*x≡b [MOD m]:=by
  obtain ⟨z,hc,hm⟩:=Nat.chineseRemainder cop a b
  let y:=z+(c*m)*a
  have hy:a≤y:=(Nat.le_mul_of_pos_left _ pos).trans (Nat.le_add_left _ _)
  have both:z≡y [MOD c*m]:=(Nat.modEq_iff_exists_eq_add (Nat.le_add_right _ _)).mpr ⟨a,rfl⟩
  have aa:a≡y [MOD c]:=hc.symm.trans (both.of_dvd (dvd_mul_right _ _))
  obtain ⟨x,hx⟩:=(Nat.modEq_iff_exists_eq_add hy).mp aa
  exact ⟨x,hx ▸ (both.of_dvd (dvd_mul_left _ _)).symm.trans hm⟩
private theorem cop (b s:ℕ):(2^b).Coprime (3^s):=((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
private theorem takeDigits {X b c M r:ℕ} (pc:0<c) (pos:b<X)
    (hit:X ≡ b+c*r [MOD c*M]):∃w,0<w ∧ X=b+c*w ∧ w≡r [MOD M]:=by
  have raw: X≡b [MOD c]:=by
    apply (hit.of_dvd (dvd_mul_right _ _)).trans
    exact ((Nat.modEq_iff_exists_eq_add (Nat.le_add_right b _)).mpr ⟨r,rfl⟩).symm
  obtain ⟨w,hw⟩:=(Nat.modEq_iff_exists_eq_add pos.le).mp raw.symm
  have more:0<w:=by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp only [Nat.mul_zero,Nat.add_zero] at hw
    omega
  rw [hw] at hit
  exact ⟨w,more,hw,Nat.ModEq.mul_left_cancel' pc.ne' (Nat.ModEq.add_left_cancel' b hit)⟩
theorem member {m w:ℕ} (pw:0<w) (fee:2^(76+m)*w≡a+123993294 [MOD 3^15]):
    ∃n,D m w=a+S*n:=by
  have dy: D m w+123993294≡ a+123993294 [MOD 2^20]:=by
    apply Eq.trans _ (show (a+123993294)%2^20=0 by decide +kernel).symm
    rw [(WalletEveryShellCore.physical _ _ pw).2]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega:20≤76+m)) _)
  have both:D m w+123993294≡ a+123993294 [MOD S]:=by
    rw [show S=2^20*3^15 by decide +kernel]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (cop 20 15)).mp ⟨dy,by simpa only [(WalletEveryShellCore.physical _ _ pw).2] using fee⟩
  have rem:D m w%S=a:=Eq.trans (Nat.ModEq.add_right_cancel' 123993294 both) (show a%S=a by decide +kernel)
  exact ⟨D m w/S,by rw [←rem,Nat.mod_add_div]⟩

/-- One complete class at every exact valuation, with the modulus given explicitly. -/
theorem progression (t m:ℕ):∃r<3^(49+m+t),∀ h,r≡h [MOD 3^(49+m+t)] →
    ∃w u,0<w ∧ ¬3∣u ∧ U h=3^t*u ∧ 3^(34+m)*w+43=2^(7+t)*u ∧ ∃n,D m w=a+S*n:=by
  obtain ⟨w0,fw⟩:=affine (cop (76+m) 15) 0 (a+123993294) (by positivity)
  simp only [zero_add] at fw
  obtain ⟨u0,fu⟩:=affine (cop (7+t) (49+m)) 0 (43+3^(34+m)*w0) (by positivity)
  simp only [zero_add] at fu
  obtain ⟨h0,fh⟩:=affine (cop 10 (49+m+t)) 291 (3^t*u0) (by positivity)
  refine ⟨h0%3^(49+m+t),Nat.mod_lt _ (by positivity),?_⟩
  intro h hr
  have hh:h≡h0 [MOD 3^(49+m+t)]:=hr.symm.trans (Nat.mod_modEq _ _)
  have raw:U h≡ 0+3^t*u0 [MOD 3^t*3^(49+m)]:=by
    rw [←pow_add,show t+(49+m)=49+m+t by omega,zero_add]
    exact ((Nat.ModEq.refl 291).add (hh.mul_left (2^10))).trans fh
  obtain ⟨u,hu,ure,ur⟩:=takeDigits (by positivity) (show 0<U h by unfold U;omega) raw
  simp only [zero_add] at ure
  have scaled:=((ur.mul_left (2^(7+t))).trans fu)
  have fa:2^(7+t)*u ≡ 43+3^(34+m)*w0 [MOD 3^(34+m)*3^15]:=by
    rw [←pow_add,show 34+m+15=49+m by omega];exact scaled
  have big:43<2^(7+t)*u:=by
    calc
      _<2^7:=by decide
      _≤2^(7+t):=by gcongr;omega
      _≤_:=Nat.le_mul_of_pos_right _ hu
  obtain ⟨w,pw,adr,wr⟩:=takeDigits (by positivity) big fa
  have address:3^(34+m)*w+43=2^(7+t)*u:=by omega
  have n3:¬3∣u:=by
    rintro ⟨v,hv⟩
    have dc:3∣3^(34+m)*w:=dvd_mul_of_dvd_left (dvd_pow_self _ (by omega:34+m≠0)) _
    have total:3∣2^(7+t)*u:=dvd_mul_of_dvd_right ⟨v,hv⟩ _
    rw [←address] at total
    have bad:3∣43:=(Nat.dvd_add_right dc).mp total
    exact (by decide:¬3∣43) bad
  exact ⟨w,u,pw,n3,ure,address,member pw ((wr.mul_left (2^(76+m))).trans fw)⟩
#print axioms progression
end CollatzConjecture.WalletEveryShellClass

namespace CollatzConjecture.WalletEveryShellOriginal
open WalletGlobalFloorFamily (B U)
open WalletEveryShellCore (D)
open WalletEveryShellClass (a S)
open Row314CommonRank (parent)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Row314PaidCrossed (PaidCrossed)
open Row314ResidualBuyerRank (Source)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option exponentiation.threshold 2048
set_option maxRecDepth 50000
theorem ready:RayPackedStock.Ready a S:=
  RayPackedStock.interior .b41472_34660Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
theorem ticket {d:ℕ} (mem:∃n,d=a+S*n):old d=K*d ∧ d%9=1:=by
  classical
  obtain ⟨n,rfl⟩:=mem
  obtain ⟨fl,re,nr,_⟩:=ready n
  have h2:(a+S*n)%2304=2098:=by
    rw [Nat.add_mod,Nat.mul_mod]
    simp only [show a%2304=2098 by decide +kernel,show S%2304=0 by decide +kernel]
    simp
  have un:¬OriginalMarkedOwner.Mark Extra (a+S*n):=fun bad=>by
    have one:=bad.1.1;omega
  have stock:=WalletLastPivotRank.stock_floor re nr fl
  exact ⟨(Row314CostlyTerminalLift.at_retained un).trans (congrArg (K*·) stock),by omega⟩

theorem buy {t m h w u:ℕ} (pg:0<w) (reg:U h=3^t*u) (addr:3^(34+m)*w+43=2^(7+t)*u)
    (mem:∃n,D m w=a+S*n) (large : 616 ≤ m + t):PaidCrossed old h:=by
  obtain ⟨tar,res⟩:=ticket mem
  obtain ⟨lo,hi⟩:=WalletEveryShellCore.paths pg reg addr
  have cheap:=WalletEveryShellCore.cheaper pg reg addr large
  change K*D m w<parent h at cheap
  exact Or.inl (Or.inr (Or.inr (Or.inl ⟨D m w,(WalletEveryShellCore.physical _ _ pg).1,res,
    tar.trans_lt (cheap.trans_le (WalletCurrentGateBlocks.floor _)),⟨_,_,lo.symm⟩,⟨_,_,hi.symm⟩⟩)))

theorem every_shell (t m:ℕ) (large : 616 ≤ m + t):∃r<3^(49+m+t),∀ h,r≡h [MOD 3^(49+m+t)] →
    (∃u,¬3∣u ∧ U h=3^t*u) ∧ PaidCrossed old h ∧ ¬Source h:=by
  obtain ⟨r,rb,good⟩:=WalletEveryShellClass.progression t m
  refine ⟨r,rb,?_⟩
  intro h hr
  obtain ⟨w,u,pw,unit,reg,addr,mem⟩:=good h hr
  have paid:=buy pw reg addr mem large
  exact ⟨⟨u,unit,reg⟩,paid,fun src=>src.crossed paid⟩
theorem clock709 (t:ℕ) (cap:t≤616):∃r<3^665,∀h,r≡h [MOD 3^665] →
    (∃u,¬3∣u ∧ U h=3^t*u) ∧ PaidCrossed old h ∧ ¬Source h:=by
  have ans:=every_shell t (616-t) (by omega)
  rw [show 49+(616-t)+t=665 by omega] at ans
  exact ans
#print axioms ticket
#print axioms buy
#print axioms every_shell
#print axioms clock709
end CollatzConjecture.WalletEveryShellOriginal
