import Collatz.Community.Ledger.WalletLadderGlobal
import Collatz.Community.Ledger.WalletUniversalMedian
namespace CollatzConjecture.WalletLadderBridge
open WalletAffineWordEdges (Profile port raw budget)
open WalletLadderWords (C x base up)
open PairedWalk (fraction words)
noncomputable section
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000
set_option maxHeartbeats 160000
local notation "T" => shortcutStep
def pair (A e:ℕ):Profile:=⟨C 0,10,A,e⟩
private theorem arm_base (k a u:ℕ) (hu:Odd u):(PairedWalk.armAfter k a u hu).base=T^[k] a:=rfl
theorem port_base (A e:ℕ):(port A e).base=T^[20] A:=by rw [port,arm_base]
theorem after_bound (n A:ℕ): T^[n] A ≤ 2^n*A:=by
  induction n generalizing A with
  | zero=>simp
  | succ n ih=>
    rw [Function.iterate_succ_apply,pow_succ,Nat.mul_assoc]
    apply (ih (T A)).trans
    apply Nat.mul_le_mul_left;unfold shortcutStep;split <;> omega
theorem physical_ports {p q:WalletPairedWords.Arm} {k G:ℕ} (slope:q.slope=3^k*p.slope)
    (pb:p.base=3199029553) (cap:k≤222) (left:q.base<2^(520+2*G)) (d:ℕ):
    (d.sqrt:ℝ)*(1-fraction p q d)≤2^424*(4000+12*G:ℕ):=by
  let c:ℤ:=(q.base:ℤ)-(3:ℤ)^k*(p.base:ℤ)
  have rel:PairedWalk.Holds (k,c) p q:=by
    intro n;dsimp only [WalletPairedWords.val];rw [slope];dsimp only [c];push_cast;ring
  have right:3^k*p.base<2^520:=by rw [pb];exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<3) cap)).trans_lt (by decide)
  have large:(2:ℕ)^520≤2^(520+2*G):=Nat.pow_le_pow_right (by decide) (by omega)
  have small:c.natAbs<2^(520+2*G):=by
    have l:(q.base:ℤ)<(2:ℤ)^(520+2*G):=by exact_mod_cast left
    have u:(3:ℤ)^k*(p.base:ℤ)<(2:ℤ)^(520+2*G):=by exact_mod_cast right.trans_le large
    have z:0≤(3:ℤ)^k*(p.base:ℤ):=by positivity
    have abs:|c|<(2:ℤ)^(520+2*G):=by apply abs_lt.mpr;dsimp only [c];constructor <;> omega
    rw [←Int.natCast_natAbs] at abs
    exact_mod_cast abs
  have physical:(d.sqrt:ℝ)*(1-fraction p q d)≤2^424*(k+6*((520+2*G).sqrt+1)+32:ℕ):=by
    rw [PairedWalk.fraction,PairedWalk.exact_count rel,mul_div_cancel_left₀ _ (show (2:ℝ)^d≠0 by positivity),sub_sub_cancel]
    exact WalletUniformOffset.tail small d
  have sum:k+6*((520+2*G).sqrt+1)+32≤4000+12*G:=by have b:=Nat.sqrt_le_self (520+2*G);omega
  exact physical.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast sum) (by positivity))
#print axioms physical_ports
end
end CollatzConjecture.WalletLadderBridge
namespace CollatzConjecture.WalletLadderBridge
open WalletAffineWordEdges (Profile port raw budget)
open WalletLadderWords (C x base up)
open PairedWalk (fraction words)
noncomputable section
open scoped Classical
set_option exponentiation.threshold 2048
set_option maxHeartbeats 120000
local notation "T" => shortcutStep
theorem cover (G A e:ℕ) (lo:19≤e) (hi:e≤221) (size:A<2^(500+2*G)) (d:ℕ):
    (d.sqrt:ℝ)*((budget (pair A e) d).card:ℝ)≤2^424*(4000+12*G:ℕ)*2^d:=by
  let p:=port (C 0) 10
  let q:=port A e
  let k:=shortcutOddCount 20 A+e-19
  have count:=shortcutOddCount_le 20 A
  have close:k+19=shortcutOddCount 20 A+e:=by dsimp [k];omega
  have cap:k≤222:=by dsimp [k];omega
  have ps:p.slope=3^19:=by decide +kernel
  have qs:q.slope=3^k*p.slope:=by rw [ps];change 3^(shortcutOddCount 20 A)*3^e=3^k*3^19;rw [←pow_add,←pow_add,close]
  have left:q.base<2^(520+2*G):=by
    unfold q;rw [port_base]
    calc
      _≤_:=after_bound 20 A
      _<2^20*2^(500+2*G):=Nat.mul_lt_mul_of_pos_left size (by decide)
      _=2^(520+2*G):=by rw [←pow_add];congr 1;omega
  have pb:p.base=3199029553:=by decide +kernel
  have upper:=physical_ports qs pb cap left d
  have subset:words p q d⊆Finset.range (2^d):=Finset.filter_subset _ _
  have le:=Finset.card_le_card subset
  rw [Finset.card_range] at le
  have eq:((budget (pair A e) d).card:ℝ)=2^d*(1-fraction p q d):=by
    change (( (Finset.range (2^d) \ words p q d).card):ℝ)=_
    rw [Finset.card_sdiff_of_subset subset,Finset.card_range,Nat.cast_sub le,fraction,PairedWalk.count]
    push_cast;field_simp
  rw [eq]
  calc
    _=((d.sqrt:ℝ)*(1-fraction p q d))*2^d:=by ring
    _≤_:=mul_le_mul_of_nonneg_right upper (by positivity)
#print axioms cover
end
end CollatzConjecture.WalletLadderBridge
namespace CollatzConjecture.WalletLadderRemainder
open WalletLadderWords (C x base up fixed book)
open WalletLadderGlobal (stride)
open WalletAffineWordEdges (Edge Profile budget blocked misses raw)
open WalletLadderBridge (pair)
noncomputable section
open scoped Classical
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000
local notation "T" => shortcutStep
def B (i:ℕ):ℕ:=base (5049+i)
def low (i G:ℕ):Edge:=fixed (pair (B i) 219) 0 G
def high (i G:ℕ):Edge:=fixed (pair (up (B i)) 221) 0 G
def menu (i G:ℕ):List Edge:=low i G::high i G::book G 0
theorem owner (i G t:ℕ):x G t i=raw (B i) 219 (3^G*t):=by unfold x B base raw;rw [pow_add];ring
theorem upper (i G t:ℕ):up (x G t i)=raw (up (B i)) 221 (3^G*t):=by
  rw [owner];unfold up raw B base
  have sub (a b:ℕ) (h:0<a):a+b-1=(a-1)+b:=by omega
  rw [Nat.mul_add,sub _ _ (by positivity)]
  congr 1;ring
theorem sizes {i G:ℕ} (inside:i<stride G):B i<2^(500+2*G) ∧ up (B i)<2^(500+2*G):=by
  have pos:0<3^G:=by positivity
  have coarse:9*(82+288*(5049+2^15*3^217))<2^500:=by decide
  have iCap:i≤(2^15*3^217)*3^G:=by
    unfold stride at inside;rw [pow_add] at inside;simpa only [Nat.mul_assoc] using inside.le
  have a:9*B i≤(9*(82+288*(5049+2^15*3^217)))*3^G:=by
    unfold B base
    have p:=Nat.le_mul_of_pos_right (9*(82+288*5049)) pos
    nlinarith [Nat.mul_le_mul_left (9*288) iCap]
  have cg:3^G≤(2:ℕ)^(2*G):=by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  have finish:9*B i<2^(500+2*G):=by rw [pow_add];exact a.trans_lt ((Nat.mul_lt_mul_of_pos_right coarse pos).trans_le (Nat.mul_le_mul_left _ cg))
  unfold up;omega
theorem cap : ∃ K:ℝ,0<K ∧∀ i G d:ℕ,i<stride G→0<d→
    (d.sqrt:ℝ)*((blocked (menu i G) d).card:ℝ)≤K*(G+1:ℕ)*2^d:=by
  obtain ⟨L,Lp,old⟩:=WalletLadderWords.words
  refine ⟨2*L+8000*2^424,by positivity,?_⟩
  intro i G d inside dp
  let n:=(2:ℝ)^d;let j:ℝ:=d.sqrt;let B₀:=blocked (book G 0) d
  let m₀:=misses (low i G) d;let m₁:=misses (high i G) d
  have counts:(blocked (menu i G) d).card≤ m₀.card+(m₁.card+B₀.card):=by
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  have sc {e:Edge} (m:(d.sqrt:ℝ)*((budget e.profile d).card:ℝ)≤2^424*(4000+12*G:ℕ)*n):
      j*((misses e d).card:ℝ)≤2^424*(4000+12*G:ℕ)*n:=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast WalletAffineWordEdges.misses_le e d) (by dsimp [j];positivity)).trans m
  have lo:j*(m₀.card:ℝ)≤2^424*(4000+12*G:ℕ)*n:=sc (WalletLadderBridge.cover G (B i) 219 (by decide) (by decide) (sizes inside).1 d)
  have hi:j*(m₁.card:ℝ)≤2^424*(4000+12*G:ℕ)*n:=sc (WalletLadderBridge.cover G (up (B i)) 221 (by decide) (by decide) (sizes inside).2 d)
  have rest:=old G 0 d dp
  change j*(B₀.card:ℝ)≤(2*0+2*G+2:ℕ)*(L*n) at rest
  have both:=mul_le_mul_of_nonneg_left (show ((blocked (menu i G) d).card:ℝ)≤ m₀.card+(m₁.card+B₀.card) by exact_mod_cast counts) (show 0≤j by dsimp [j];positivity)
  change j*_≤_*(G+1:ℕ)*n
  push_cast at lo hi rest ⊢
  nlinarith only [both,lo,hi,rest,show 0≤(G:ℝ)*n by dsimp [n];positivity]
theorem join {G i d r:ℕ} (hr:r<2^d) (ok:r∉blocked (menu i G) d) (l:ℕ):
    let t:=r+2^d*l
    T^[20+d] (x G t i)=T^[20+d] (C t) ∧ T^[20+d] (up (x G t i))=T^[20+d] (C t) ∧
    ∀a≤G,T^[20+d] (C (3^a*t))=T^[20+d] (C t) ∧ T^[20+d] (up (C (3^a*t)))=T^[20+d] (C t):=by
  have clear:r∉blocked (book G 0) d:=fun h=>ok (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have donors:=(WalletLadderReplay.all hr clear l).2
  have lm:low i G∈menu i G:=List.mem_cons_self
  have hm:high i G∈menu i G:=List.mem_cons_of_mem _ List.mem_cons_self
  have lower:=WalletAffineWordEdges.step lm hr ok l
  have upper':=WalletAffineWordEdges.step hm hr ok l
  simp only [low,high,fixed,pair,zero_add,←WalletLadderGeometry.present,←owner,←upper] at lower upper'
  exact ⟨lower.symm.trans (donors G le_rfl).1,upper'.symm.trans (donors G le_rfl).1,donors⟩
#print axioms cap
#print axioms join
end
end CollatzConjecture.WalletLadderRemainder
namespace CollatzConjecture.WalletLadderIntervals
open WalletAffineWordEdges (blocked)
open WalletLadderRemainder (menu)
open WalletLadderGlobal (stride)
open PairedWalk (hits)
noncomputable section
open scoped Classical
def period (G d:ℕ):ℕ:=stride G*2^d
def guards (G d:ℕ):Finset ℕ:=(Finset.range (stride G)).biUnion fun i=>
    (blocked (menu i G) d).image fun r=>(5049+i+stride G*r)%period G d
theorem num : ∃ K:ℝ,0<K ∧∀G d:ℕ,0<d→
    (d.sqrt:ℝ)*((guards G d).card:ℝ)≤K*(G+1:ℕ)*(period G d:ℕ):=by
  obtain ⟨K,kp,cap⟩:=WalletLadderRemainder.cap
  refine ⟨K,kp,fun G d dp=>?_⟩
  have count:(guards G d).card≤∑ i∈Finset.range (stride G),(blocked (menu i G) d).card:=by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum fun _ _=>Finset.card_image_le
  have h:((guards G d).card:ℝ)≤∑ i∈Finset.range (stride G),((blocked (menu i G) d).card:ℝ):=by exact_mod_cast count
  calc
    _≤(d.sqrt:ℝ)*(∑ i∈Finset.range (stride G),((blocked (menu i G) d).card:ℝ)):=mul_le_mul_of_nonneg_left h (by positivity)
    _=∑ i∈Finset.range (stride G),(d.sqrt:ℝ)*((blocked (menu i G) d).card:ℝ):=by rw [Finset.mul_sum]
    _≤∑ _i∈Finset.range (stride G),K*(G+1:ℕ)*(2:ℝ)^d:=Finset.sum_le_sum fun i hi=>cap i G d (Finset.mem_range.mp hi) dp
    _=_:=by simp [period];ring
def Late (E:ℕ→Prop) (G n:ℕ):Prop:=5049+stride G≤n ∧ E n
theorem cover {E:ℕ→Prop} {G d:ℕ}
    (ok:∀i<stride G,∀r<2^d,r∉blocked (menu i G) d→∀l,0<r+2^d*l→¬E (5049+stride G*(r+2^d*l)+i))
    {n:ℕ} (bad:Late E G n):n%period G d∈guards G d:=by
  have sp:0<stride G:=by unfold stride;positivity
  let t:=(n-5049)/stride G
  let i:=(n-5049)%stride G
  have split:i+stride G*t=n-5049:=Nat.mod_add_div _ _
  have iw:i<stride G:=Nat.mod_lt _ sp
  have back:n=5049+stride G*t+i:=by obtain ⟨early,_⟩:=bad;omega
  have tp:0<t:=Nat.div_pos (by obtain ⟨early,_⟩:=bad;omega) sp
  let r:=t%2^d
  let l:=t/2^d
  have rw':r<2^d:=Nat.mod_lt _ (by positivity)
  have sum:r+2^d*l=t:=Nat.mod_add_div _ _
  have no:r∈blocked (menu i G) d:=by
    by_contra out
    have reject:=ok i iw r rw' out l (by rwa [sum])
    rw [sum,←back] at reject
    exact reject bad.2
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_range.mpr iw,Finset.mem_image.mpr ⟨r,no,?_⟩⟩
  have expressed:n=(5049+i+stride G*r)+period G d*l:=by
    conv => lhs;rw [back,←sum]
    unfold period;ring
  rw [expressed,Nat.add_mul_mod_self_left]
theorem uniform :∃ C:ℝ,0<C ∧∀G d M a:ℕ,0<d→period G d≤M→∀ E:ℕ→Prop,
    (∀ i<stride G,∀ r<2^d,r∉blocked (menu i G) d→∀l,0<r+2^d*l→¬E (5049+stride G*(r+2^d*l)+i))→
    (d.sqrt:ℝ)*(hits (Late E G) a M:ℝ)≤C*(G+1:ℕ)*M:=by
  obtain ⟨K,kp,num⟩:=num
  refine ⟨2*K,by positivity,fun G d M a dp big E ok=>?_⟩
  have per:0<period G d:=by unfold period stride;positivity
  have I:=PairedWalk.residue_cap per (guards G d) (fun _ h=>cover ok h) a M
  have account:period G d*(M/period G d+1)≤2*M:=by
    rw [Nat.mul_add,Nat.mul_one];have q:=Nat.mul_div_le M (period G d);omega
  have upper:=num G d dp
  have i':(hits (Late E G) a M:ℝ)≤((guards G d).card:ℝ)*(M/period G d+1:ℕ):=by exact_mod_cast I
  have cash:(period G d:ℝ)*(M/period G d+1:ℕ)≤2*(M:ℝ):=by exact_mod_cast account
  calc
    _≤(d.sqrt:ℝ)*(((guards G d).card:ℝ)*(M/period G d+1:ℕ)):=mul_le_mul_of_nonneg_left i' (by positivity)
    _≤(K*(G+1:ℕ))*(period G d*(M/period G d+1:ℕ):ℝ):=by rw [←mul_assoc,←mul_assoc];gcongr
    _≤(K*(G+1:ℕ))*(2*(M:ℝ)):=mul_le_mul_of_nonneg_left cash (by positivity)
    _=_:=by ring
theorem early (E:ℕ→Prop) (G a M:ℕ):hits E a M≤5049+stride G+hits (Late E G) a M:=by
  let b:=5049+stride G
  have sub:(Finset.range M).filter (fun i=>E (a+i))⊆Finset.range b ∪ (Finset.range M).filter (fun i=>Late E G (a+i)):=by
    intro i hi
    obtain ⟨inside,mem⟩:=Finset.mem_filter.mp hi
    by_cases h:a+i<b
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inside,le_of_not_gt h,mem⟩)
  have c:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at c;exact c
#print axioms uniform
end
end CollatzConjecture.WalletLadderIntervals
namespace CollatzConjecture.WalletLadderQuantile
open WalletAffineWordEdges (blocked)
open WalletLadderRemainder (menu)
open WalletLadderGlobal (stride)
open WalletLadderIntervals (Late period)
open PairedWalk (hits)
noncomputable section
def depth (G:ℕ):ℕ:=((G+1)^2)^2
theorem period_le (G d:ℕ):period G d≤2^(d+449+2*G):=by
  have p:(3:ℕ)^(217+G)≤(2^2)^(217+G):=Nat.pow_le_pow_left (by decide) _
  unfold period stride
  calc
    _≤(2^15*(2^2)^(217+G))*2^d:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p)
    _=_:=by rw [←pow_mul,←pow_add,←pow_add];congr 1;omega
theorem tradeoff : ∃ C:ℝ,0<C ∧∀G M a:ℕ,period G (depth G)≤M→∀ E:ℕ→Prop,
    (∀ i<stride G,∀ r<2^(depth G),r∉blocked (menu i G) (depth G)→∀l,0<r+2^(depth G)*l→¬E (5049+stride G*(r+2^(depth G)*l)+i))→
    (G+1:ℕ)*(hits E a M:ℝ)≤C*M:=by
  obtain ⟨K,kp,unif⟩:=WalletLadderIntervals.uniform
  refine ⟨K+2,by positivity,?_⟩
  intro G M a big E ok
  let d:=depth G
  have dp:0<d:=by dsimp [d,depth];positivity
  have bound:=unif G d M a dp big E ok
  have rt:d.sqrt=(G+1)^2:=by dsimp [d,depth];rw [pow_two ((G+1)^2),Nat.sqrt_eq]
  rw [rt] at bound
  have sp:5049≤ stride G:=by
    unfold stride
    exact (by decide:5049≤2^15).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have cost:G+1≤2^d:=by
    have e:G+1≤d:=(Nat.le_self_pow (by decide:2≠0) (G+1)).trans (Nat.le_self_pow (by decide:2≠0) ((G+1)^2))
    exact e.trans (Nat.le_of_lt (Nat.lt_two_pow_self))
  have cap:(G+1)*(5049+stride G)≤2*M:=by
    calc
      _≤(2^d)*(2*stride G):=Nat.mul_le_mul cost (by omega)
      _=2*period G d:=by unfold period;ring
      _≤_:=Nat.mul_le_mul_left _ big
  have initial:=WalletLadderIntervals.early E G a M
  have ic:(hits E a M:ℝ)≤(5049+stride G:ℕ)+(hits (Late E G) a M:ℝ):=by exact_mod_cast initial
  have fc:(G+1:ℕ)*(5049+stride G:ℕ)≤(2:ℝ)*M:=by exact_mod_cast cap
  have pc:0<((G+1:ℕ):ℝ):=by positivity
  have fin:((G+1:ℕ):ℝ)*(hits (Late E G) a M:ℝ)≤K*M:=by
    apply le_of_mul_le_mul_left (a:=((G+1:ℕ):ℝ)) _ pc
    calc
      _=(((G+1)^2:ℕ):ℝ)*(hits (Late E G) a M:ℝ):=by push_cast;ring
      _≤_:=bound
      _=_:=by ring
  have h:=mul_le_mul_of_nonneg_left ic pc.le
  nlinarith only [h,fc,fin]
#print axioms tradeoff
end
end CollatzConjecture.WalletLadderQuantile
namespace CollatzConjecture.WalletLadderRemainderLower
open WalletLadderWords (C x up)
open WalletAffineWordEdges (raw port)
open WalletLadderRemainder (B)
open PairedWalk (words fraction)
noncomputable section
open scoped Classical
local notation "T" => shortcutStep
private theorem holds {p q:WalletPairedWords.Arm} {k:ℕ} (scale:q.slope=3^k*p.slope):
    PairedWalk.Holds (k,(q.base:ℤ)-3^k*(p.base:ℤ)) p q:=by
  intro n;dsimp only [WalletPairedWords.val];rw [scale];push_cast;ring
private theorem raw_win (a e b f d r:ℕ):PairedWalk.Win (port a e) (port b f) d r ↔
    ∀ l, T^[20+d] (raw a e (r+2^d*l))=T^[20+d] (raw b f (r+2^d*l)):=by
  unfold PairedWalk.Win port raw
  simp only [show 20+d=d+20 by omega,Function.iterate_add_apply,PairedWalk.after_val]
def yes (i G d:ℕ):Finset ℕ:=(Finset.range (2^d)).filter fun r=>∀l,
  let t:=r+2^d*l
  T^[20+d] (x G t i)=T^[20+d] (C t)
theorem lower {i G d:ℕ} (half:2^d≤2*(yes i G d).card):(200+G)^2≤2*d:=by
  let p:=port (C 0) 10
  let q:=port (B i) (219+G)
  let k:=200+G+shortcutOddCount 20 (B i)
  have ps:p.slope=3^19:=by decide +kernel
  have qs:q.slope=3^k*p.slope:=by
    rw [ps];change 3^(shortcutOddCount 20 (B i))*3^(219+G)=3^k*3^19
    rw [←pow_add,←pow_add]
    have ar (z:ℕ):z+(219+G)=(200+G+z)+19:=by omega
    exact congrArg (fun e:ℕ=>(3:ℕ)^e) (ar _)
  have relation:=holds qs
  have owner' (t:ℕ):raw (B i) (219+G) t=x G t i:=by
    rw [WalletLadderRemainder.owner];unfold raw;rw [pow_add];ring
  have sub:yes i G d ⊆words p q d:=by
    intro r hr
    obtain ⟨hd,h⟩:=Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hd,?_⟩
    apply (raw_win _ _ _ _ _ _).mpr
    intro l;rw [owner',←WalletLadderGeometry.present]
    exact (h l).symm
  have nn:=Finset.card_le_card sub
  have h:2^d≤2*(words p q d).card:=by omega
  have f:1/2≤fraction p q d:=by
    unfold fraction PairedWalk.count;apply (le_div_iff₀ (by positivity)).mpr
    have real:(2:ℝ)^d≤2*((words p q d).card:ℝ):=by exact_mod_cast h
    linarith
  exact (Nat.pow_le_pow_left (by dsimp [k];omega) 2).trans (WalletPairMedian.half_time relation d f)
#print axioms lower
end
end CollatzConjecture.WalletLadderRemainderLower
